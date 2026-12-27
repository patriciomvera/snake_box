import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 85769021194268) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 1026940568519524436) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 118759605043220) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 102263910383674) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 134702523645972) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 1044936279626416164) (lf 1941725) (lf 1941725))) (node (node (lf 83418980840614172431630340) (lf 981879282806915096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 1117015860944044084) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 138000521838634) (lf 193520556703776) (lf 193520556703776)) (lf 3244321)) (node (node (lf 6375612447) (lf 1026940568519524376) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 981890278997311552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 972858892767887372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 1597579) (lf 5637341191) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1026906484061798428) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 119853881704534) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 5903651740395191353366) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 1026930672914726923) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 900825483422728244) (lf 3557187619) (lf 3557187619)) (node (lf 15034163400) (lf 1130534358420930582) (lf 15034163400) (lf 15034163400)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 136347495333912) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 900822187169611834) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 138003608895582) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 14966841503) (lf 8043555121041219354652) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250626) (lf 109956934828104) (lf 126457663250626) (lf 126457663250626)) (node (lf 860233) (lf 7453205258689818394636) (lf 860233) (lf 860233)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 85769020735499) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 8043618180232095678508) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 8486529214475047567450) (lf 16040714443) (lf 16040714443)) (node (lf 974935) (lf 1071957876451164182) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 123151745466379) (lf 14026940557) (lf 14026940557)) (node (lf 12013854871) (lf 1035937872303685684) (lf 12013854871) (lf 12013854871)) (node (lf 9224371956933029675162) (lf 1130531060154433562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 122060287639646) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 1026926274868150296) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933327044768) (lf 9150566947541339553850) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604255219359170596) (lf 936857581996605510) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3309887)) (node (node (lf 106113677893777) (lf 1116978477548339228) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564270279) (lf 1035937872572366920) (lf 14564270279) (lf 14564270279)) (node (lf 1630361895557480490) (lf 1044936278015803404) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408231))) (node (node (node (lf 106507) (lf 5771788299) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 137999716098084) (lf 123709085573325) (lf 123709085573325)) (node (lf 9187586568371679461560) (lf 891813892027105312) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403111059) (lf 837755296490422296) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 7114227764) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376054863) (lf 1130507971080994852) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 127557845844072) (lf 3490073) (lf 3490073))) (node (node (lf 88521223397517) (lf 1026932871938015256) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 105558888316992) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (lf 3260743)) (node (node (lf 12013838499) (lf 900805693018800156) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 9150566957436944203852) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902830) (lf 972865490374623252) (lf 16040902830) (lf 16040902830)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 1026906483659030556) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 1026943867054456916) (lf 114912724082885) (lf 114912724082885)) (node (lf 13651122103079349665842) (lf 972885281584218132) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552835717) (lf 918839882200645643) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 119860928987282) (lf 134704671129620) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986864191) (lf 8560181053094384680996) (lf 7986864191) (lf 7986864191))) (node (node (lf 10000416900) (lf 1116987273641295896) (lf 10000416900) (lf 10000416900)) (node (lf 4362592287) (lf 126450951569460) (lf 4362592287) (lf 4362592287)) (node (lf 123710025113761) (lf 1130514568553513002) (lf 123710025113761) (lf 123710025113761)) (lf 3260711)) (node (node (lf 4228112407) (lf 1026943867054456856) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 1008911876761583680) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 5903633720499123699724) (lf 7047274597) (lf 7047274597)) (lf 3490133))) (node (node (node (lf 873787397950750852) (lf 136347495104523) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831861283) (lf 1116978477548781596) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 123152416637014) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 828750302432985110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 112157300195339) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 981890277923356724) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1130496975293464602) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 107764488994884) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 102260353220632) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 1008908577555513402) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 138002669437008) (lf 6913024035) (lf 6913024035)) (lf 3473717)) (node (node (lf 53330676293663) (lf 9150359765465805717532) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874311) (lf 1035937872303784008) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 828753600296828940) (lf 136904835915977) (lf 136904835915977)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 837764092583575559) (lf 13221666949) (lf 13221666949)) (node (lf 164929764409380) (lf 864785692092792876) (lf 164929764409380) (lf 164929764409380)) (node (lf 8781650092566125297862) (lf 9150621008329054142554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 828753601236353050) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 1026940568519524363) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270038) (lf 112155958018100) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832853197) (lf 138000521756704) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 1071984266475061352) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 918844280247222296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 1116994970223198266) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1130534361642156102) (lf 125909316706469) (lf 125909316706469)) (lf 3440961)) (node (node (lf 1008894837821505680) (lf 8043618171436002656284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399365) (lf 1035940071327039564) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 7674755338759085572108) (lf 15906480301) (lf 15906480301)) (lf 3391851))) (node (node (node (lf 1155211) (lf 7113965575) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1026915279752036396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 1130491476795719692) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 7674701306558673305632) (lf 3113076) (lf 3113076))) (node (node (lf 14161240211) (lf 85767678558232) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 125351037157428) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 134704671260708) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 1071984267011932264) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 119852807913496) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1035933474257272896) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (lf 3424585)) (node (node (lf 15235080355) (lf 918820091528314908) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 8560027921910960783380) (lf 131407076245678) (lf 131407076245678)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 8412697168098940895260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 1035953265466703956) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 105558888153099) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 900822184887795764) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 1130534358286712852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640521278) (lf 855785095410728998) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47830836387863) (lf 112155286732824) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405471) (lf 864793388674187322) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441441) (lf 1130534359763107882) (lf 141302345441441) (lf 141302345441441)) (lf 3457321)) (node (node (lf 10805829783) (lf 125351439925272) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 9150620994035402981440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 7453160222693544607756) (lf 7047274569) (lf 7047274569)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 837755296490422283) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 918828887084269612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1117018059967332438) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 792727002972241942) (lf 958517) (lf 958517))) (node (node (lf 927837191354318986) (lf 5772050443) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387172460461703188) (lf 105560230330420) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 1130511268944838682) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 127555698294888) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 102261695397912) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 981886979388653626) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 130854232694894) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 53328528777233) (lf 918820090991247388) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477237857751474244) (lf 1035937872303800392) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 136355080093896) (lf 7453250294686092181516) (lf 136355080093896) (lf 136355080093896)) (lf 3539297))) (node (node (node (lf 581639) (lf 94563637493771) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8412580083304722071596) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 9150612004428334268512) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956300009) (lf 7674701303260138422298) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 1035940071326974004) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 936836691275677728) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 1044942878038360132) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236557) (lf 1026930672914726936) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1130525565817438282) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 1335331) (lf 864776895999770652) (lf 1335331) (lf 1335331)) (node (lf 128107668971721) (lf 1008918473160179788) (lf 128107668971721) (lf 128107668971721)) (node (lf 909419) (lf 8781559983183671934988) (lf 909419) (lf 909419)) (lf 3539307))) (node (node (node (lf 1155085) (lf 864793387331960843) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1026915279752052780) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 1130507969470382092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 101166882258980) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 1035913683047514136) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224218816401005428890) (lf 1008926169741606964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 138000521805862) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375389) (lf 1071975471858434118) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 7114227736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571876035) (lf 1008911876090413120) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (lf 3293515)) (node (node (lf 1351717) (lf 8486421093999130017820) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1117004865827848268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 24696963152) (lf 909823891684802580) (lf 24696963152) (lf 24696963152)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 9328558104) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 8412724189696705167388) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132620) (lf 1117019159478976596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 8560226080294565445652) (lf 2023635) (lf 2023635))) (node (node (lf 385031) (lf 105560230330379) (lf 385031) (lf 385031)) (node (lf 105564995960976) (lf 981886979388424244) (lf 105564995960976) (lf 105564995960976)) (node (lf 12618104422856248672326) (lf 1130512368188047382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 936849888703545382) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777031044682629126) (lf 123151745187864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325087) (lf 7527172404258653405242) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 138002266718282) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309867)) (node (node (lf 12819095707) (lf 136347495776280) (lf 12819095707) (lf 12819095707)) (node (lf 113263121064130) (lf 8043699260418551283784) (lf 113263121064130) (lf 113263121064130)) (node (lf 8121032805) (lf 7453178237092054122508) (lf 8121032805) (lf 8121032805)) (lf 3440987))) (node (node (node (lf 1155205) (lf 85767678558219) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1008900880973856812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 909828289865531414) (lf 991351) (lf 991351))) (node (node (lf 5436088337) (lf 126450682986507) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 109956934729780) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066907) (lf 936833392740794394) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 118760813232202) (lf 3244301) (lf 3244301))) (node (node (lf 120407194837147) (lf 105558753935384) (lf 120407194837147) (lf 120407194837147)) (node (lf 7121298999747529801888) (lf 8265123232001670463546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 1130517868430622782) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3522875)) (node (node (lf 53330676293649) (lf 1008892084880834588) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512069) (lf 981894677043822664) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 101166882062348) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 1638532) (lf 102258474123275) (lf 1638532) (lf 1638532)) (node (lf 130303739125901) (lf 900814489246040108) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 9150621013826612281444) (lf 6510223433) (lf 6510223433)) (node (lf 136904835801273) (lf 828753601639006240) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10134659219) (lf 136347495776263) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 119852807913524) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338139) (lf 1130534359092019232) (lf 6510338139) (lf 6510338139)) (node (lf 3277079) (lf 999913478834339920) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 112155823800344) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 8043699256020504772672) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 1071971068376105040) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 3422904355) (lf 8486367050803601473564) (lf 3422904355) (lf 3422904355)) (node (lf 8560262142083443769540) (lf 8265123241897275113548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909391) (lf 792721505279803412) (lf 909391) (lf 909391)) (lf 3441009))) (node (node (node (lf 80999653353768227677749252) (lf 981886979388424203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1130488178797658132) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 1044931881579905060) (lf 2105533) (lf 2105533))) (node (node (lf 46732801155093) (lf 864785690750451736) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 1117012562409111604) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 1130514568285077542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 8781650092559614853200) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 125351037157400) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1116998268757917760) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125)) (node (node (lf 3557138469) (lf 981870486714220572) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 126450683002964) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 882806691967041556) (lf 958563) (lf 958563)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 55528357404677) (lf 1116978477548601372) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495239061920104516) (lf 1035947767908483156) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 999900282278887444) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 1116994970222804999) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 8486511174787770613804) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 138001058529300) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 1071957877390688292) (lf 1941693) (lf 1941693))) (node (node (lf 85771907383428) (lf 1008900880973791256) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244511) (lf 1035953265466703924) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212121) (lf 1130507971483648042) (lf 123710025212121) (lf 123710025212121)) (lf 3277089)) (node (node (lf 2080595991) (lf 1035947767908483096) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 9150566950839874437184) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 1335443) (lf 5637341195) (lf 1335443) (lf 1335443)) (node (lf 25841543503907) (lf 9150611967044938924060) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465223) (lf 1117012562409111638) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 792718206879088662) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 112155958018059) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 918839882200645684) (lf 3557187603) (lf 3557187603)) (node (lf 16644833497) (lf 1130491477735243802) (lf 16644833497) (lf 16644833497)) (node (lf 3219847) (lf 101166882308138) (lf 3219847) (lf 3219847))) (node (node (lf 153933305790484) (lf 900822184887795736) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028256) (lf 8043699252721969889338) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 127555160940648) (lf 6778806339) (lf 6778806339)) (lf 3375413)) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 981894675970031688) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 972865489837752332) (lf 8121032777) (lf 8121032777)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 1116978477548142599) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1026940568922259546) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 972881983183503382) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319057) (lf 7114244107) (lf 1319057) (lf 1319057)) (node (lf 12819161239) (lf 109958276907060) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956933029609626) (lf 1130534358689366042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 127557845778536) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 1035933474257109016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602263833815416992) (lf 1026922976736215098) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13134604253569890156580) (lf 1130517868967493702) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3350935)) (node (node (lf 123705863938193) (lf 7379535384781250838556) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638012103) (lf 1117002666804592712) (lf 15638012103) (lf 15638012103)) (node (lf 13355938164155175485482) (lf 7453340366678639755276) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424615))) (node (node (node (lf 221195) (lf 119852807651339) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 94563772039212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 138002266234954) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854496202495295672) (lf 936849888300892192) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013723795) (lf 864776894657298456) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 136347495596084) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376054815) (lf 1103489671851704356) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 130856380727406) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638235) (lf 1035940071326973976) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734412161093) (lf 981890277923520576) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 1103512766159634536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293511)) (node (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 8486511192379956658252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 8560009907512451268628) (lf 131407076245678) (lf 131407076245678)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 1035913683047989276) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1035951066443415636) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 8560172037099036901396) (lf 2023669) (lf 2023669))) (node (node (lf 112711552966797) (lf 105558753935371) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1130525562193559572) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449862207) (lf 8560226089090658467876) (lf 7449862207) (lf 7449862207))) (node (node (lf 10470203524) (lf 102258474123288) (lf 10470203524) (lf 10470203524)) (node (lf 11732417495893935505438) (lf 1117019159478976564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345490593) (lf 1130517867088445482) (lf 141302345490593) (lf 141302345490593)) (lf 3309863)) (node (node (lf 6375596055) (lf 1035951066443415576) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 8486529200181396406336) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032807) (lf 6272568601973985820684) (lf 8121032807) (lf 8121032807)) (lf 3539285))) (node (node (node (lf 1089541) (lf 136348770959384) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 837764092583641132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1117015860944044118) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 7305631311597431685142) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1117004865827602439) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1008911876090232884) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 138000521707546) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 114361558761552) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1008908577555300376) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 1026922976333430842) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459523) (lf 16443441336) (lf 7181459523) (lf 7181459523)) (lf 3506485)) (node (node (lf 35736342732825) (lf 837755296490618908) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 109958277005384) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 828755799320117260) (lf 136904835899593) (lf 136904835899593)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 164929764409356) (lf 864785692227010604) (lf 164929764409356) (lf 164929764409356)) (node (lf 1712209) (lf 1117012562409242714) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 7674611231267590848538) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14027071633) (lf 119853881704459) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675349635222) (lf 981896874993221684) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832853149) (lf 1130507970812559392) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 936853188446388286) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539877081226) (lf 109956800512024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 7527172407557188288576) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 936859781019861066) (lf 130307766132901) (lf 130307766132901)) (lf 3473729)) (node (node (lf 1008911880453079196) (lf 8486340029205837201436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107668906181) (lf 112157300260940) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307430383788) (lf 972888579582279692) (lf 130307430383788) (lf 130307430383788)) (lf 3441003))) (node (node (node (lf 1269899) (lf 7113965579) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 94565114216492) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 1103472078054785036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 972891879459389472) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 981870486713761816) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 126450683002932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269373646) (lf 1103509463061299236) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 8560172060188781084734) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682637) (lf 123151745450008) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 105560230494272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 5903624713299868942348) (lf 135805324288167) (lf 135805324288167)) (lf 3457353)) (node (node (lf 12013887651) (lf 918820091662532636) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 1026932872340865100) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449944145) (lf 828753600833699860) (lf 7449944145) (lf 7449944145)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 8486484144393913319452) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 125351439925332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 8781559987581718446100) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 981890277923356683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 918836583665713204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685190164) (lf 1130488178931875862) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 210014103650366) (lf 882806693175001126) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256524826167014998022) (lf 5637570584) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575599) (lf 864793388808405050) (lf 12953575599) (lf 12953575599)) (node (lf 141302345375905) (lf 16845832368) (lf 141302345375905) (lf 141302345375905)) (lf 3522857)) (node (node (lf 12819112095) (lf 1117018059967332376) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1116998268758081600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 6125012663782550487052) (lf 8121032805) (lf 8121032805)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 94563637559340) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 126450951569494) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 891809493309505558) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 119852807913483) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 1116998268757737524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765570287405265141786) (lf 1130512368456482842) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 130854233178222) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 1116994970222805016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 1008908577555529786) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 138004682702958) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 53330676293661) (lf 85767544537116) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 109958277021768) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080077512) (lf 972870987395973132) (lf 136355080077512) (lf 136355080077512)) (lf 3375461))) (node (node (node (lf 1179780) (lf 94565113888779) (lf 1179780) (lf 1179780)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 1035951066711900256) (lf 5436448841) (lf 5436448841)) (node (lf 141303956185305) (lf 7674755346455666966554) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1812111379) (lf 125351439925259) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 112157300195380) (lf 16644571321) (lf 16644571321)) (node (lf 1008927827197264028) (lf 999887086058979360) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162391) (lf 1071965575314260038) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 1035937872303685656) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 900825485704495168) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1130534361910591562) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178821)) (node (node (lf 2617548835) (lf 864776896133988380) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1035940071327055948) (lf 14564335817) (lf 14564335817)) (node (lf 7449960495) (lf 5903633724897170210836) (lf 7449960495) (lf 7449960495)) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 918836583665713163) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 1035922479141011500) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 1130514566540247052) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105589) (lf 882802294994272292) (lf 2105589) (lf 2105589))) (node (node (lf 15944596496389) (lf 85769020735512) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 1026940568519524404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269275294) (lf 101166210785318) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391773) (lf 8781695123058330501190) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 136347495596056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311491) (lf 1026926274868330560) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 792714907673067532) (lf 135805726941351) (lf 135805726941351)) (lf 3342667)) (node (node (lf 29140078338083) (lf 918820093004709916) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300426) (lf 119852807929940) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317522337872) (lf 936845489449074708) (lf 202317522337872) (lf 202317522337872)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 102258473893899) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 8486511165991677591580) (lf 7046750245) (lf 7046750245)) (node (lf 8707854107422429315212) (lf 136347495776340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 999917874464931860) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 1008908577555300404) (lf 105564995944592) (lf 105564995944592)) (node (lf 12618104422856248672278) (lf 936831193717538838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303889002688) (lf 118759605190694) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10671546515) (lf 125351036878872) (lf 10671546515) (lf 10671546515)) (node (lf 864796144299262110) (lf 900822185693216826) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746396616225063072) (lf 138002669371472) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375405)) (node (node (lf 14966579355) (lf 774704901304713244) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278210) (lf 8486421118188385828936) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7047258185) (lf 972862191302819852) (lf 7047258185) (lf 7047258185)) (lf 3473755))) (node (node (node (lf 1220741) (lf 981870486713761803) (lf 1220741) (lf 1220741)) (node (lf 783720904639398026) (lf 94565113954348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 8486511200076538052698) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 7114227723) (lf 1187981) (lf 1187981)) (node (lf 12819308695) (lf 981894675969933364) (lf 12819308695) (lf 12819308695)) (node (lf 122610245001371) (lf 1130517866014703642) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 118761215885392) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 105558888153112) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 8412697184591615311930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (lf 3211583)) (node (node (lf 87046200935750735069642768) (lf 1026906483658752028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 119311039013063) (lf 8486511190180933402696) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545429098570) (lf 909823891147931660) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533))) (node (node (node (lf 1638544) (lf 105557411659787) (lf 1638544) (lf 1638544)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 1117018059967381604) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302812360920) (lf 101166882226208) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 136347495776267) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 123151745450036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338135) (lf 138000521789476) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 1044949475108126800) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635340) (lf 112155958018072) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 8412634137495366893632) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 6644129827) (lf 864776897476165660) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 8412697194487219961932) (lf 1663051) (lf 1663051)) (node (lf 909359) (lf 828750302298767380) (lf 909359) (lf 909359)) (lf 3457393))) (node (node (node (lf 81000833945388945089052676) (lf 1026922976333217799) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130491477332590612) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 855785095276511268) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 900814488306286616) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1026943867054456884) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 1130517866820010022) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 8781695128555888640080) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 126450683002904) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 8265123235300205346880) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833)) (node (node (lf 6778363941) (lf 1008892084881096732) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 7114244180) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 891813891221798932) (lf 958547) (lf 958547)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 981870486714236956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 119853881704532) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 1044936278552674324) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 1116994970222805003) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1008900881645305900) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103489670777962516) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 7674728330355460833316) (lf 1810621) (lf 1810621))) (node (node (lf 85771907383428) (lf 1026915279751708696) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592315) (lf 125351439925300) (lf 4362592315) (lf 4362592315)) (node (lf 123710025179345) (lf 1130511270018580522) (lf 123710025179345) (lf 123710025179345)) (lf 3211559)) (node (node (lf 4228112411) (lf 119853881704472) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649892996) (lf 8412724209487914467392) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 1597587) (lf 119852807421963) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1035913683316555804) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1026943867054456918) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 828747003898052630) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 981896874993221643) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 105558753935412) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 1130493676758532122) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 936849888971980842) (lf 3227907) (lf 3227907))) (node (node (lf 153933775577110) (lf 918836583665713176) (lf 153933775577110) (lf 153933775577110)) (node (lf 21475368992) (lf 9150503897146556252218) (lf 21475368992) (lf 21475368992)) (node (lf 7181492323) (lf 130853695823982) (lf 7181492323) (lf 7181492323)) (lf 3391797)) (node (node (lf 53328528793629) (lf 8412490002516081475612) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120453701) (lf 1008916274136907848) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 7231862344203410636812) (lf 136904835916005) (lf 136904835916005)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791))) (node (node (lf 1450129) (lf 136347495612427) (lf 1450129) (lf 1450129)) (node (lf 855785096216887446) (lf 1117002666804314164) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224362949183415074970) (lf 1130494776672829472) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 130856380661870) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 105560230330392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 1035930175990972474) (lf 1597507) (lf 1597507)) (node (lf 13134604255219358924836) (lf 999907976779907142) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3375425)) (node (node (lf 123708011454621) (lf 7527109337371195686940) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 1008918473160163404) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676941) (lf 7453367388276404027404) (lf 15906676941) (lf 15906676941)) (lf 3457383))) (node (node (node (lf 352267) (lf 123154631229492) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 981879282807242796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 1130484879725854732) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 1044936279357980704) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 900805692213133336) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 119852807929908) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 1130512369127571492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 1044957171689521246) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682651) (lf 1117004865827602456) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1008911876090396736) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 1130534363923857512) (lf 128108608643239) (lf 128108608643239)) (lf 3342663)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1008918473831350348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040706222) (lf 792723704303091732) (lf 16040706222) (lf 16040706222)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 85769021210652) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 123152416637012) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 7674737328758622568468) (lf 2056437) (lf 2056437))) (node (node (lf 6346382602072256233604) (lf 105562445086784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 9150620983040286703660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287650685304900) (lf 1103509461987557396) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 210014640652382) (lf 828755801064947750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 105557411659800) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 136347495776308) (lf 12953575611) (lf 12953575611)) (node (lf 123709890896033) (lf 138003206193194) (lf 123709890896033) (lf 123709890896033)) (lf 3408169)) (node (node (lf 6375858207) (lf 1117015860944044056) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1026926275271098432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 792716007184711692) (lf 7047274569) (lf 7047274569)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 864785690750517292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1035953265466703958) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 828752501456273430) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 1117004865827602443) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1026926274868150324) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 138001058578458) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3449251) (lf 14497022128) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1026922976333217816) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744801) (lf 1035930175722389562) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459491) (lf 134705745166440) (lf 7181459491) (lf 7181459491)) (lf 3522869)) (node (node (lf 53328528777241) (lf 864776894657495068) (lf 53328528777241) (lf 53328528777241)) (node (lf 1477237857281687620) (lf 1117002666804412488) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136355080093924) (lf 7010528436916257636364) (lf 136355080093924) (lf 136355080093924)) (lf 3490145))) (node (node (node (lf 188423) (lf 864785690750451723) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 8043645201829859950636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465229) (lf 8486529217773582450784) (lf 5436465229) (lf 5436465229)) (node (lf 1693419988264583272) (lf 936845489851727898) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14027202705) (lf 1117012562409111563) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287171734) (lf 1008918473160097844) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101305037) (lf 1130512368859136032) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 118760007991358) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 981894675969933336) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 900825484228100160) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 1130517869235929162) (lf 128108474179749) (lf 128108474179749)) (lf 3506497)) (node (node (lf 1008911880453079184) (lf 837755299711893532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564270277) (lf 1117004865827668044) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 8191264172823892541452) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 1400971) (lf 136347495333899) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1116987273641623596) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 1130496974353940492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056429) (lf 8191291205416773091360) (lf 2056429) (lf 2056429))) (node (node (lf 46730922074131) (lf 1008892084880637976) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 7114244148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1130534359360454692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 972891881472655422) (lf 3293467) (lf 3293467))) (node (node (lf 6936696433977169445004) (lf 125351037141016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 1116998268757901376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 6051198665889813790732) (lf 128108608413863) (lf 128108608413863)) (lf 3490121)) (node (node (lf 15235113123) (lf 8043699236229295472668) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 9150611993433217990732) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522337872) (lf 792727002838024212) (lf 202317522337872) (lf 202317522337872)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 85763786211339) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 981870487788011548) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 1117018059967332436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 972891878654083092) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980775231620) (lf 1008911876090232843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 102260219002932) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641470535) (lf 1130496975025029142) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 5771788312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575583) (lf 8043645209526441345082) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 138001461411902) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195179)) (node (node (lf 14966595743) (lf 126450951569432) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 918844280784126024) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047258185) (lf 6272586616372495335436) (lf 7047258185) (lf 7047258185)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 918820090991050763) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 94563771777068) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 1117019159478976598) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 882806692101259286) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 123154631229524) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 918844280247222324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350171) (lf 909811794976522266) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 1044939578966605886) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 900825483422728216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 1035930175722405946) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1130512370872401982) (lf 15504007363) (lf 15504007363)) (lf 3473723)) (node (node (lf 53328528744465) (lf 85767678754844) (lf 53328528744465) (lf 53328528744465)) (node (lf 119310502125765) (lf 1117002666804428872) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801099) (lf 8191120057635816423436) (lf 61030076801099) (lf 61030076801099)) (lf 3391845))) (node (node (node (lf 13422952580) (lf 1116987273641295879) (lf 13422952580) (lf 13422952580)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 9150621011627589025888) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185273) (lf 8191291202118238208026) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1117004865827602484) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 936859785516154954) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 109958276907032) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 918839882737614912) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 999913474338046032) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195205)) (node (node (lf 2885984291) (lf 8043645193033766928412) (lf 2885984291) (lf 2885984291)) (node (lf 15638077641) (lf 112157300277324) (lf 15638077641) (lf 15638077641)) (node (lf 909415) (lf 792716007721582612) (lf 909415) (lf 909415)) (lf 3375473))) (node (node (node (lf 42333143932933) (lf 102260219002891) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 94565114232876) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 1130525561656688652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 936845490522816548) (lf 2105581) (lf 2105581))) (node (node (lf 29139004497941) (lf 1116978477548142616) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559227) (lf 1035947767908483124) (lf 12953559227) (lf 12953559227)) (node (lf 122610177917086) (lf 1130507971215212582) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440925) (lf 8560289160376162697290) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 119852807929880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 1035933474257289280) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (lf 3375437)) (node (node (lf 55528357404707) (lf 9150503880653881835548) (lf 55528357404707) (lf 55528357404707)) (node (lf 981896882577490058) (lf 123151745466452) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 24696914000) (lf 118759068172308) (lf 24696914000) (lf 24696914000)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 109960491499544) (lf 1204363) (lf 1204363)) (node (lf 19865075750) (lf 1008892085552283676) (lf 19865075750) (lf 19865075750)) (node (lf 8707854109071898083468) (lf 1008926169741606998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 1071975468502990868) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 918844284475113544) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 102261695397940) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 1130525562327777302) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 10604437650) (lf 126450682724376) (lf 10604437650) (lf 10604437650)) (node (lf 1581121) (lf 900822185827434554) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 16846094512) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 12819095703) (lf 7084324429206577840156) (lf 12819095703) (lf 12819095703)) (node (lf 126457260597442) (lf 918844282260521032) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121032777) (lf 8191048000041778364428) (lf 8121032777) (lf 8121032777)) (lf 3490139))) (node (node (node (lf 1351813) (lf 1008892084880637963) (lf 1351813) (lf 1351813)) (node (lf 837765199746654346) (lf 1116987273641361452) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 1008926170412744794) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 136347495596043) (lf 10805715085) (lf 10805715085)) (node (lf 12416508055) (lf 1008916274136809524) (lf 12416508055) (lf 12416508055)) (node (lf 120410684874907) (lf 138003206062106) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 999913478297469008) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 981890277923356696) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 8486484160886587736122) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139018789) (lf 1130534361105285182) (lf 57731139018789) (lf 57731139018789)) (lf 3244351)) (node (node (lf 106113677910173) (lf 1035913683047710748) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399367) (lf 1008916274808094792) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545429098538) (lf 882806691430170636) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539301))) (node (node (node (lf 13422952580) (lf 109960491499572) (lf 13422952580) (lf 13422952580)) (node (lf 130304007577741) (lf 900814490588217388) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 1117019159479009382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360888) (lf 936845490254381088) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 774704900767711256) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 125351037141044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087639) (lf 134702523777060) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 1071971072872398928) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 981896874993221656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 918839884214009920) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 138004682965102) (lf 61029942616135) (lf 61029942616135)) (lf 3211591)) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 8486484170782192386124) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960551) (lf 7305631310497920057364) (lf 7449960551) (lf 7449960551)) (lf 3482023))) (node (node (node (lf 81000834017446539126980612) (lf 102261695397895) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 981879283881033772) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 936849888569327652) (lf 2007261) (lf 2007261))) (node (node (lf 83417800140907063963435012) (lf 94563637493784) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953559197) (lf 1035951066443415604) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 1130525563401519142) (lf 193520556818464) (lf 193520556818464)) (lf 3178785)) (node (node (lf 2214846487) (lf 136347495612440) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649893058) (lf 8412697187890150195264) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244369)) (node (node (lf 3557072901) (lf 1026906483659014172) (lf 3557072901) (lf 3557072901)) (node (lf 44535388921869) (lf 136347495612500) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 909828289731313684) (lf 974947) (lf 974947)) (lf 3416479))))) (node (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1008892084881113116) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 1117012562409111636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 1071957876316946452) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 900825487919087680) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103496267847827476) (lf 14698569875) (lf 14698569875)) (node (lf 9445858999802391134396) (lf 8560172045895129923620) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10470203538) (lf 1035922479140667416) (lf 10470203538) (lf 10470203538)) (node (lf 4362592303) (lf 1117018059967332404) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179297) (lf 1130512369530224682) (lf 123710025179297) (lf 123710025179297)) (lf 3227943)) (node (node (lf 6375596059) (lf 1117012562409111576) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8486511185782886891584) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 8781316788803793485836) (lf 7047274597) (lf 7047274597)) (lf 3473749))) (node (node (node (lf 1597603) (lf 136347495104519) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 9150620974244193681436) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 1035951066443415638) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6272613643467817746454) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1008918473160097803) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 105558888153140) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1130494776270176282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 1044936280029069354) (lf 3260675) (lf 3260675))) (node (node (lf 153933775577108) (lf 102260219002904) (lf 153933775577108) (lf 153933775577108)) (node (lf 106115691389105) (lf 102260353433658) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 138004682637422) (lf 6913024067) (lf 6913024067)) (lf 3424565)) (node (node (lf 53328528793625) (lf 774704904928591900) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 1026930672914825288) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7453223273088327909388) (lf 128108608659657) (lf 128108608659657)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 7379562415175108132908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 1035947768177016922) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 972865490777276442) (lf 2040055) (lf 2040055))) (node (node (lf 1712273) (lf 1008926169741606923) (lf 1712273) (lf 1712273)) (node (lf 1107989974287270054) (lf 112155823800372) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305051) (lf 1130496975696117792) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 1044957171152650334) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 1116998268757737496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 130307497681061) (lf 1130525565549002822) (lf 130307497681061) (lf 130307497681061)) (lf 3408193)) (node (node (lf 864779649745649808) (lf 837755298235498524) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107132035269) (lf 1026932871938080844) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 7453376395475658784780) (lf 15906676909) (lf 15906676909)) (lf 3359083))) (node (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1008900880974118956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724066449) (lf 1130488178260787212) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 1071957877122252832) (lf 2056379) (lf 2056379))) (node (node (lf 12013756563) (lf 85767544340504) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 123151745466420) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1103496268921569316) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 1071978769453793374) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 5772050456) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 1026926274868314176) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095)) (lf 3408201)) (node (node (lf 12013854883) (lf 9150485866255372320796) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 828752501322055700) (lf 131407076245678) (lf 131407076245678)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 1116978477548617756) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1117015860944044116) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 8560181044298291658772) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 105558888153095) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1116987273641803820) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287650685304852) (lf 1130531059751780372) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 210014640652350) (lf 101166882275366) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47830433718291) (lf 109955995041816) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691405487) (lf 7379562422871689527354) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622460577) (lf 1130525563669954602) (lf 123709622460577) (lf 123709622460577)) (lf 3424553)) (node (node (lf 10805829787) (lf 1035953265466703896) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1035933474525855808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 860263) (lf 828744804203675660) (lf 860263) (lf 860263)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 85765396856843) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 900814488306352172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 125351439925334) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 828753600967917590) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 1035933474257109044) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 1130507970409906202) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 122058140155998) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 1116994970223018042) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 138004280049768) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 35736342732817) (lf 900805692213329948) (lf 35736342732817) (lf 35736342732817)) (node (lf 1477237857751474246) (lf 1026930672914841672) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 128108541542600) (lf 7305676342096147333132) (lf 128108541542600) (lf 128108541542600)) (lf 3514795))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 319495) (lf 319495)) (node (lf 164929764360204) (lf 8265006130714777223212) (lf 164929764360204) (lf 164929764360204)) (node (lf 5436465225) (lf 1026943867457142880) (lf 5436465225) (lf 5436465225)) (node (lf 206716307161204) (lf 936849887898239002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 123152416636939) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 1026932871938015284) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101304989) (lf 1130514567882424352) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 936856486981271620) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1008916274136809496) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 900825484362317888) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 999910175803162698) (lf 130307497435301) (lf 130307497435301)) (lf 3522881)) (node (node (lf 1008911880453062800) (lf 9150422815860589019164) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638012101) (lf 981896874993303628) (lf 15638012101) (lf 15638012101)) (node (lf 7449960551) (lf 8560199054298754662412) (lf 7449960551) (lf 7449960551)) (lf 3506539))) (node (node (node (lf 1663115) (lf 136348770959412) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 138000521592844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056413) (lf 828753601907441700) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465171) (lf 1026906483658555416) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 136347495612468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269373598) (lf 1130496976098770982) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326235) (lf 972891881875308612) (lf 3326235) (lf 3326235))) (node (node (lf 8117288054694580748428) (lf 126450682986520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 981890277923536960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 8412634117704157593628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 9150621000632472748108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963176) (lf 101166882127892) (lf 24696963176) (lf 24696963176)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9150566931048665137180) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 126450951569492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 8191291198819703324692) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 1026926274868150283) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 102260353220660) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 1130507970141470742) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777027746147745798) (lf 119852807651352) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819325103) (lf 9150449853951027707962) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397716005191840) (lf 138001998282822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260715)) (node (node (lf 10671579287) (lf 1117019159478976536) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 918844280918343752) (lf 127007486189767) (lf 127007486189767)) (node (lf 860261) (lf 7010456379322219577356) (lf 860261) (lf 860261)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 85767544340491) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 981879282806980652) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 136347495776342) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 891813891356016662) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 125351037141003) (lf 5435957261) (lf 5435957261)) (node (lf 12416606375) (lf 109956800512052) (lf 12416606375) (lf 12416606375)) (node (lf 122610245066955) (lf 1130514567479771162) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 118760544796742) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 918839882200645656) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197630113) (lf 1116994970223034426) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (lf 3506491)) (node (node (lf 53330676293657) (lf 981870486713958428) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147973) (lf 8486484168583169130568) (lf 128106595147973) (lf 128106595147973)) (node (lf 61030076801067) (lf 8781415867995595816972) (lf 61030076801067) (lf 61030076801067)) (lf 3424613))) (node (node (node (lf 13422952580) (lf 1116987273641295883) (lf 13422952580) (lf 13422952580)) (node (lf 95119232770189) (lf 7527172396562072010796) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 1117015860944126048) (lf 5436448785) (lf 5436448785)) (node (lf 141303956054201) (lf 828752502127362080) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812127763) (lf 126450951569419) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 5772050484) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1103509462792863776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 118761215950928) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 1117002666804314136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624729795) (lf 918839882871832640) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1130525566220091472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)) (node (node (lf 2886000675) (lf 8412580074508629049372) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 1117004865827684428) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 972862191839690772) (lf 7449927727) (lf 7449927727)) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 102260353220619) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1116987273641639980) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 118759068303396) (lf 2105565) (lf 2105565))) (node (node (lf 46731190542357) (lf 94561490010136) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 119853881704500) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 999917878491463760) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 123151745466392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713432342661) (lf 105560230510656) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 55528894275619) (lf 85767679016988) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982089117834) (lf 125351037157460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974965) (lf 1044931880506163220) (lf 974965) (lf 974965)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 112155286503435) (lf 1335435) (lf 1335435)) (node (lf 19865075748) (lf 9150593952646429409308) (lf 19865075748) (lf 19865075748)) (node (lf 1695823) (lf 1026940568519524438) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 8781695095570539806740) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 109956800512011) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 1103509462121775126) (lf 136354476007624) (lf 136354476007624)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 7113965592) (lf 18143619768341) (lf 18143619768341)) (node (lf 21475369022) (lf 8486403096093294919738) (lf 21475369022) (lf 21475369022)) (node (lf 6913040483) (lf 122057602801758) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 14966579351) (lf 774704903452196892) (lf 14966579351) (lf 14966579351)) (node (lf 126457663258823) (lf 9150503904843137646664) (lf 126457663258823) (lf 126457663258823)) (node (lf 991337) (lf 8781343810401557757964) (lf 991337) (lf 991337)) (lf 3539291))) (node (node (node (lf 1613957) (lf 1026906483658555403) (lf 1613957) (lf 1613957)) (node (lf 837764100167843978) (lf 7379535393577343860780) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 1044936278686892054) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 119852807929867) (lf 11879456909) (lf 11879456909)) (node (lf 16577405095) (lf 1026930672914726964) (lf 16577405095) (lf 16577405095)) (node (lf 9224371956933029675210) (lf 1130525562596212762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 1044949474571255888) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 1008911876090232856) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595480224) (lf 981886980462428218) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134604255219359170628) (lf 1130514570432561222) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277119)) (node (node (lf 123705863954589) (lf 85769020932124) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 9150593976835685220424) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630363545428901930) (lf 936849886958714892) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359079))) (node (node (node (lf 1138699) (lf 5637570571) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 8043699245025388494892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858317001) (lf 137998105485324) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445854497302812229816) (lf 882806692772347936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 85765396856856) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 126450682986548) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 138001058660388) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 122060287705182) (lf 3424537) (lf 3424537))) (node (node (lf 1279039888305586188) (lf 1008918473160097816) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 9150503900445091135552) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1071978764957499486) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 7674566191972782178324) (lf 16040902862) (lf 16040902862)) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 102261695397899) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1130496974890811412) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 999900283352629284) (lf 2007229) (lf 2007229))) (node (node (lf 83418980732527781374738436) (lf 94563771711512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992669) (lf 123152416636980) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 1130534359494672422) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211553)) (node (node (lf 4228128799) (lf 1008926169741606936) (lf 4228128799) (lf 4228128799)) (node (lf 918844288368394372) (lf 8486484164185122619456) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342673)) (node (node (lf 6778429477) (lf 1035913683047972892) (lf 6778429477) (lf 6778429477)) (node (lf 42336231399437) (lf 1008926169741606996) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 936849887495585812) (lf 974931) (lf 974931)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p29201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca43ee8710a05f005c01c8177029140b604f8fc0a05709fc80e50298c7219327eec80b0f2f1ff43cb4c938b9a15ea2ccc60d0c3a19b42c285990aa62c1215dcc790652328c08f82bb19251fb63f787ec8d8f1b1c04d4fcf9f9e3f72813c7930f5e20423c1c7fd0f054096318829f05613e2e1208d028e5f0c7c7c5872ea047190426d8690a0430a7c157501f80d6199c11f823d004602ac7d246a3831e1a8a7dec1971f79407621d85e4a03732a42dc8cb6a033111c2f25017887602c27fcc0bb1ff131ee14585e498d3036c3844c6598d231ec632814f18cd31ee0aa815118f131a663d8ca302a631a2805c6312015405602980a30bc9402e14f900a9ec300f47b050138cca34247af8d06a023075c2b08210a01f1fa4383500d809a044a699c04d013634cc08c500b855e3e0416d500990121cba35bc7f70d6d3c6630486691e321f8a803c6b30d213e6631586b31f31401678287b2a007350c7f38d569f9b15043048fcd0f6540063fb87149fff07141a14fe788863f9a7fec17b02a2026c03d8ffb8d7e1fd435a4ff980d200e40464ff78cce17445a24ff580aa3fce338866f007200ec0ba470b886a1c2a7f8c42d086234fa7f7c6c301353fb604d838f0d863fae3f4875e99ef013c0288cf68e1701a4332870a9fd30d2c24b83929fcf199427a4fe5804609027f1c665085a10c468c8f5f1a2d3ef60358fbc9fb73d7c6a34fcb81ae344a79dc03d1e753f0601d80529f4310d40584d139a26026a36bc7e90dad34ce36b87e90d85344e3628f55022533b6031806519511b4e3fa86d28dd71f4c37546e58572344a34fcfa10dca33b434f8fdb19fe086c6b2803900ae0f5c6ae46e58d3e34cc12d8d268d4705847e9469f8d3e02947e5469f98ee34cc7ee8fcf19b202d403086710cda1b941338fcb034206740cc8d611942330c0a8869f023e3f8a34fc0d7009a3f0408986d30daa1a7c35186fd0dce06ec26c81309f9734cc7ee827d0cce3f2a7f1cc91008e3d8a7e5cfcb06353f863fb86e68dcb31dc6998fdd1f9e336405a8fc104fa018412186670cca09441208ced0046009c01787091986054403c86b50d3e1b947f0831b015a06840ce83f71ac232846a980d7094e04c27f0cd331f963f76338866d0cce0994134806d05063f727efc2691fbb077c1204fdb9a66199c04f80a106360a44693475b8fea1d6a7ecc6e71faf1fdc3604fcf8326199c13e832b063534ce7e78d329fab1bf40dd4fd38cce19940a3c06b028d3eee7dd815100d231da7e7c6671f9e349c193831b013e0a4a7e8c0bb00a51c260cc8fa48db31b643e987088d9b1fdc3664fcf84fa349a7e6c8090fc53f2e1938d32841f199c036820e8e17102c1f946ab8d561c2a7e4c03900a53f1e40587c98ffa1f227e2c0bf052d3ef633386651f79083e141823c8417082c00c820e9f870f3402c4fc182f2199c332817b02fa330c6508fbf80d63ef6070814a9f7705340a78151192231dc020808c9f7335247af8d529f6f0a1c7dac1dd04313ece40787db8bde1abe35787da9f6319b430e860d007a00fc2ab46ad8fda1ab43ec85ee9f5f0d3c1ce4fad80363eae01382089f5300fc7944fa78c7e201e34786b3900e1acc3fcc7f90cd13e9633386651f4701ac0a54fa1857234ca23ac4590b3a11d27c0cf810e5d07a60f381e90c513dd617e84d11ee93e7e0d684fc9f3b020420e4f9b825605627ccc6390d211c963fe87249f2f18bc23c848e9f2b190c1c484989f2702bc2794f918c8e18cc34b82d10cbd1ac63d686b10e9a0c827c7c1e300513e360db84fc9f171acc3a24f8989fa18bc23c87ab0f0a123a7c3c1b706413e1627d8f838f061ff43d44f8190121c8a7a6c2b10e4f19a47a687268c9f18ac32747858fde1e12370c6b10dc13dfe3c0879590121e523c6c8090f193df633382ed05de0aac11d4f7b8dea3de63f787269eef134404081c302e53dd60e0808102e53c8e30e860f1e453dce17e86869ee30a0c11c4f6f850208ea7b6c68d0bda201c40487d488eb192c27d87ed0fde1eaa235c46b014611d27b5c62f08f212327b4c017004a0dfa7b3c1e103be3d727b2c2ed1eba01b40ef828304753d8e06280529ec30f5c02c451386ae144a7afc06f087a0d5c1fb42f18cce0bdc1784f5d8cce0bc27adc2fb0d0d3d6605180ad03913d5e3b08f558fa61b627a9c0a900513d4631685451e9f19a43db8f4d8fde1ffa0f1c1e103c618a27a5c43d07313d2606583d300a93d1e0618191038d3d1622380b09e8706542764f418c8a198279fc0c300a53cf606183cd00a9073e266841c8397073c04f81ca9e770f5402b4663893a198a79cc6330cc53cde21c84729e6b031402b4f33879e015a798c0c91e5f0ccc14c4f2d84fe179a289c06f087a0fba286c5130a1a1a1a277c43908e6027c27844eb89de02b42754509832a142421c84f09e5710dc1de839a9e53031c1e480549e4f19a418f87fb0ffa1d1a792c4d105fe1a1a791c2fd1e4313443434f1f87be3c762558f1b8cd21e5478cc8090ff13c5e142823c9e2b079411c4f1387be16fa788c62b0c9a15043f587b58ffa1ed2787c2491e1b19a438f87dd10013c2e30f86110b923c26266868689bf137c259842d0d193c1e1ef84b09e0b20244034f038c5618f43274f0181d2051277fc4d708fa12aa325c62b0c953bf6229845917cd) (ReplayFast.packedGroup 6 0x16e469e4d0b8cca199c16b868b167a33fc2af8d6496630f542d78fb100ad1c1e598870699df3fcc79f4ccf823a331e00b8f3e9663032413f86210c2a3cbc1634707a0563f945988cbb194602e438390589663416481580551fca111c383876f18fe2cc466a80b920f931fe6a680b9199d2cc616b866b0cde14642538b308edf34e405c8cca80ab33b43b78c7f198e3424688842d19de013c7f2866500aa026c8468509212e342a02acd11085a33bc02780c51a061b0c3f4875f0d1642d41a590b9071e0e8c02a8017023931fe3b78ca919da31fc6634d0580723cd2663c66509ea423263fccc71a1234442168cef009e3f9463f809b0172342c21c907f1a1d31fe688842d19de013c06286c30fd21d7c63f8d0f216a10e41a590b91a160e3c1d183a51a0a017601f805c98ff1b043fb86e718fe340a3b7c0c504fe1dbc058801d02391dbe684902b1a161084677804f1fca33b422384450ede026c84bc0b718da341e01c8fd08edf3424683834b1952343c253842119da1b043fb876f07c60fec1fe8d0518da00fc7e84fe59fca09bc1368cf49fcb3f946814707888a33dc223841f19da026c36186c50fd21f4c383873f217e425c051827f0531425e18e844519ee430483a9097194d43062228cf719ea425e13f81d7212e084285fc6c10fee1b9c6818d091952343c63fc4a718fd42f622090a69aa313d46a850bb9a3234042dc8d26a0e341c468050b99a2215846774fe584e633ba65fc06b1fca052a64ec189031a32747de8cbea16f33d469e86650c3a18542c18d350ac2311a842c7e10ea21d3c1924fdb8cca3f6a7f1cfe31a4d350e8428d2698c331846a190b721721a2c6a350b99a7210dc69a50b79a86356c21b8d489a8710ec2228d42a0fb111c21d8d569a8f19943338d471a1e35847af82d720fa3542610c4db18412cc633286671672136c59850b59a1e110c683410580920412859c185030e34ea855cd3d19ea199430e8615070e42aa858c75d215f1fdc3b750ad80da09e405843f380de0fca855c5830ac21744623509b98e2416c681506f86660b1a63fc11d030a02bc05480630cce008c06780d9048204d409882d718fd3fde33283f780de0fda67dc5d51fed318621c84431a85317e13d80b08d1335346ad85b90d11076637387150ede0762344c3870c3a1854333909b19f50d36144906e845f0d3478e41db814602bc14b41d985ae09bc0c280630cce12a400885b907ca08c4440822f07f200340ea81db03b2090c344812f029a01dc78c8c5f18c2010c04a50a9888e429e14485e4a14b111c82c50a3815e13d2850c27319e1427e332844709e9427667e8d610c3a18543338d472137160c2b08b44a0b709e482d4d3d8d3e34f284cc0a30531425e2ad85e0a12b199c03682850482009c332844107ed424e14285e4a123422c6a94ca19942424469e4c999932341c69a909181ae0b5c09a508f99b234f47dd82d7048604d4006822aa11b340c687868b1a211b26364809aa1171a2c6a84fb99ac2129c3328fb8a113199469a8d3b1ebe129c69b4c7f998e053c63f5087813e02ac14b4c8b993a322c63a80d702a604ba80dd01b198541e62dc83e687c341e469d819319a9004613782d7001e004409a83e1046142163458d209fe33fc46a484291aa5420e69d819f192d1afe35f809aa103420413a827719e9420667f82731a793f6e7ed8d50a0ff1a2c681507d8b722cfa83dc19f059d41e60ca81a119951f963fe87e50c1141de1a7837e8207011c081507585ae0c2a839c0ad015617927c5c0ab014a199c0e881d71f15404e337866b00ca01840338cc718da3424809870b092e146468584f9118141c61378d14a0df15d42f4506d8dae1ba2835c27d058d3f5e009809b1fae1a8238cc7a50e3141a608e819d058d419e06c9064a0a3077c8285065833e0472831c0f701ea2a52830c0d920b91d5e3f48756a0bf077c132505d832204723b2c7430ec9416e034866704a608f282cc27f0bc93fee7fd809aa0af1fdc82ac6c101353f6616b809b1fb204ba829cd0105ae345281cc06d207123ce4798324a0a3199c0368251047d413e16b822aa09b11f426b84aca0970664824c27d0635402e055900aa08f019411550298c5640a2822c27d04c1410e7d280db02ed4106182831ea07f19c4336866704d2099c81ec279048140e633390388e631ff439845a38b4640de81890288ff71ff43fd8668a017027c14c42bb857632aa63cc03b1e7d0aee15d8c79198300ec7b14cbd81920a623bfc77f0e861af2656c0470211166613d829888eb18e426c84748577166465282bb01d6199c656803d1fa2014c79f8c650142027c4ed89cd06360c1465748f38fda1d222ccc59901d623cc656c6710cde05d47f98fd08b330aec3338a9d156232b418282d3195e0ae4653821b1982196465e42bb995a0b44805891f161a0aec2cc8cc11956031481e500b995a03ac80580f5057632940ff9037195540f665e903b87ae016a81bc6710cde0ccc062817100a63ec451042bb995a03ac15d9036a017199c498903b194a402c1809036a07707fc4c88cab1f623d8a81cc1e50502090281bc6710cd640dc79f8f63067d40de07586710cde010c0ba903591e6247c57080f7137d23ce47980f501f22802479c97101f623ca819c25b052d193632690318cd21fac3fe87fa8e23)) (q (ReplayFast.packedGroup 6 0x7660ec8d268d830b5c0c28c8b094e1a2c650434d800608bc061866b057619c419d80531f6200e401d801900b60e8c336903900aa098418e83e105ae41c40c28ced05120d3410c86c10ab60af480c90750e7a1d0439f87e90f4a1f4c3af86ed0e2e322c68c8185002210ac253838f19310f8600190391a020aee1178003051b40e4338866d0192015414680c904f60a5a118c191016108be2f48d150bd234642f48003045e031c38282d707c20aec00185e9046208bc38282d707c21c523b7c1dd04191c5616b80c70c3a185402b83d50af233ec6934705a0723402362c421085a356a117c0030bd240e41188d0105ae0f8411780530cca1b0e04f80a309e908be680822f1a410f8633786650cda199c01d80391fe600fc632841b139227341ef89c48463000c14485e90cd619c419f9039214e02a4056844707c208c2360c66700a221ec42481fb19c91a8601f80528bd317a4001434d888a0d322f4c671005e031413d90390cda0a5c146cfc904cd00be01e8f62800700bc0018caa847f01b478b402f805e000c68a422b850a17a2017c003045600bc350823f051912a62548f18851b349c14681950c3a185433390bb20a6030c44080b119f6110c2c1423f80da199c061805500a6006401c903f047d00be01786210c2a41ec350c0030456350a017c0031a32000c11586a121420614031866519e23f8c693868b1a421b0401c80bb09ea013c21c84431a36345c017834b0ac21b0c3f4875f00ae0e8c1c746c18cca428c11ec06d0ce219b43338fdf04791a86001822b2142199433390bb19e234048298fe31a4e21f459f868b03b234843fb87051fce404468b422b8cda19c4001822b00da0a14333823d0482077c13480191fa10f8633786650cd6199c6648d210176129c058843b0a32346c27c8b7b060a2ce2115d07304550aee1de80568457000c68c800304560aec1f082d70cca1424338866d0cce3484253805504c2336c520824518de00e47a48d1c87c3032c67781c90a1e343215dc22b0876199427a82ba81371b1404d42bb8006341c118c6710cde05cc68082d70cca199c6648c6f1a42054425389c88457000c84f8d070cde19b420c8d0105ae31bc68d86650cce0ff459184a71a41015601e8f3e805f108404d80b91991000e31086150cce000c05280ab02f208c46578cb7194e019c027827320e608ac661905120b608f4120842d194a319c1218019005e0aec02a80b51946064416742bb87fe0ff46588f29197508c600182bb07c208c2117c4a70d1608ba1f0c0ad013e187430a805300b6006c1e1857b07410aee83980028463018c0018179015a33dc82c8ff1210208c469b8cf51a7a34d47c5834b0ac20aec64b80d70e2a16e4681909b20a2338401780130d421fdc360875d01363fa405a83e08e2b185467a80ad20b234f469a85610c3a160c338866f0cce42dc5a284a7025634ec5128195205a05c215dccf5015a416469e8d350ac2185430e85830ce219bc332810d0322420c66584a7216e16e4681909b20b605440b98a1284631854001862104620b3c05690591aa6067c84542318c2a18841678003015a416405580a50cce06440cf823105764232383c0cd086e02c2373c47d1e3d107e21c80b08007199c001806d04f20aee12080c5025b006402940559ff601f2001c61d0c2a199c0018055045606148598d3719ea340c69e8fe70b72160c69a90b70ac204b45a2405580aa32bc8528c9c80ab429485940038c4218541678ccf00aa1c1c115800305763f9c1c380c51fca199420f8d371996422469e85b90dce0ef47fa8d05142a054463846e79a76332c33786650cd6146469c84f91879107e7f38387045633b420f86e70d163f6a373c2d71fce0e1c3328667085a16e443e8b3f094e076466a87f70d82026c05a80b918ea400c1de8d04883f0b5c7f38387018a19943338cd91f7208bc1de8ff51a0a27240a88c76845f3584337866b045d0aee15d841f0d1333bc7a3441f8c42185483742bb8c2a18742c180c50cce0aec69b8cf51a6a34f485585610b722d140958a251fe6014a15dc6650576354c3458d508577199427a823185ae08c42dc868b213908c630a861d0b060314337866b1a9235842538d0b166208be28c8d651ab508ae80d82ba8007333c02a8707083e028c7f28ced0cca187430a866718c213547f3843919ee160c0018d3718c633e469f8c7f1aa60b5c2b0809b167a1b0c3f4822f0ebe0e3c099c3a300b5000e30a87070c3a33b402a8c611fce160c67b843909aa107c0518fe50cce000c67a8d350ede34f41a58561013616e436190b7168a1fa4095875f144a0e3c1d18ff4800733dc20f80a30cca199c16b822b00062cfc2dc8cd90172026c36087f70dce1c54847813284571a24801400385ae185430e858319ee107c33380030b7207645a287f70d82026c05c8cc50ac23332001c41f014633fc66c81d70172026c36087f70dce1c54115823104860f7c7dd812f0006034c7fe8c9118ee01047e84c619a220e1c21b8d4d0cd619bc28c841f1fca318469d8cfd1ac233546ab8d47009e02e482b81d898c319942538c611aca332c69e84f90b7230f26b2c6650cce0b5c3458b3909f23362688c0a30c3a18542c1844908962cc46888d4da12234da688cd111a76358416b85b92139344630a861d0b06129c6308d0b216e) (ReplayFast.packedGroup 6 0x41e0858017020d3cd62e8868e9e67191c32d48d78f7234ea45cc06700ca235c69d87b911723cbe3178740818303042384f298df60572791c53f0ea21f2a1c2c6310e810df61be801b07093c5e3a086af0be93c563e8872104913c06022840f1acb0d441bf4d618f121d7a6adc777080d355e26c84fc9aa71e0c3da853f0c0612326a8c4dd0965353623c878309190b7618282dc9a8f04fc0ba4d438ff21dcc2df4d279a4e34ea69fc7410f72170269ec6230aa61544025835306fd1cce3998f79204934ee2e885be9a73071419e4d3786020bb268dc4cb1a3534d637c875e9a4f1dcc3ba4d218f06136c68ec7a909f5346e09f84c09a3314cc0144d178bd61a3268ac4d9095d34460318067197611ec3cc8d0d8f0a123a685c6390c9d3416141831a8fdb1fb424785ff0c9d340e0db85009a0314cc298802899ff123c24680eb06c205dc20e81a30896140267ec06100ca092a67dc2f70d0d33e60e181bf016133de22581a30a3133d607d815c99e31ee43a04cef8ff20a7c80482de99db0a7c16f4ce580ce01846664ce180ce01946624cdb8c5a1d022f1c4470bc533663f687ca99ab40c43274ccd88aa1012665c06300c206cc0ad4cc7998e1e62664c1a30679331e3f6864e998b14842e04cbb88f612c2658c7770ded10b6033842d0d7d32be00b8208995713242624ca5869e0ed41cc4ca3808a023a650c6b70eb9107e0ca80cb083d1f1602684970f8a3d5c08c4c9d805a013405a807902261b4c35a407982aa01e264cc6350419325e2678176992300e404747058b92106a25cc4b90e09322e05180a10bc931fe13e829698ef031401f8f3280fb02dc018840100f931d614b80af08dd31c6020810898df1a2c2f84c6787a6016a632c0cd052d13b625284ec98c710e4279435b86b60d643144c6180ca09bc7ec4b458a1e11aa198c33706621a1a149c27d01920cac1494b3f819a0a62197c32f0d0d2ce600b805296631b4c7ea4b238636271617c89c4948309fc14b49cd865609f465e49c5854a3d72145c1a1051522061a3838c8c1b067430646ff837601ec35b86fe85170a2c7a2487d88860e7a43dc40100f5212621b839890131e7425548058d7e3f52401cf670411200601e80528fff157c131c347071d097e131868304bd1ff6145831a8fef3d3c2a147f586ea171479185508fdf19a43f4c74f06410d561aa83530c511f9e359868c8fc71d7c3eec7ad09f51f4e816811c859b1de43af42c5858a186c16647cd80ca413a3e3c4d520251f162158fe88f87199c7b2411382fa044a3dfc0c51f91198e31986628a8718b42a1412f80c604ba03ec06100f908b6032822c8263018c098413580c604d21c7c051071d01e6030807887cb019c1f2438d80a20e321c9c05107250e4602883908423013c1084119809a046208ac04d0229045e026811687c7019c1f1407b80c201ea3dbc45508050ace31882b2856318c415842b58c620ad2249c62f092512463178490891f18bc24742af8c620aba1f3c06707cd1236317848c8a8b18b42a2453f8c5a14fa2a0c62d0a811ebe3f787c28f231fbc3c847698fde1da2387c7ef0e1d1b7e3f786de8ea31fbc3db471d8ffa1c72379c7fd0de51a963f486a48d9f1fa436746bf8fea1afa34ec7f50d391d3e3a8874e8e731d4439c472d8ea21cb2390c7510e411c4e3a887128df71d4437d46e38ea21b8a3d6c7af0f591e763d7879c8f271ebc3c947898f5e1e223bcc7af0ef11db63d7876c8df31ebc37c47b98fba1f323d2c7dd0f891dde3ee87768ed71f743b547a38fba1ee2354c8090d511dce40487c68eb320243df47438e861d623b8c7d30f451c0e3e987028eab1fdc3aa4669900a19a23afc8030cd11d0640086688e7f1ffc33446098fce1822354c7e30c11004e35480128d4f1a9c00946a58d4a004a34ec69d00251cf631890208e7701b47b7471f80da3dc238bc6331e810fbe03783ee812b01a404a409180d202422a9c6350aa50fc603783f087eb01bc1fa424180da090211cc06d047108ee036823a8e2b01b478a42ed8cce0bb232dc6330cb5130633284c08987199426144c58cca131225fc665097d023e034808e811b01a4046409380d2024a2a8c6350aa1156631a85588aab18d42aa45578c6a155a32ec6330cb9198631986608cbf18cc32f42f38cce0bca177c66705dd0bae33382ea8e0b01ac780414580d605120a1c06b028505260358148845f01b411746ed86ae3d2a362c03d1e691b060638f3a8d1300fc79e460d8516405a2f4c5c50d0d1426394816f8fba1c7a0b6c16f0d0a05b21f0c5c904c10d3628781ca8393065428381c88683141c19cc19509e50aee7ac84f283b31e943a0414b868219e419c40118e861dca001c00300d619943338011031e331c0a5401180060aec0ec86710cde014c7e8809f00210aee06d902d1f49044e068811f02250a3613380bf053108be333903c83b300ec03586710cde1994333902e802305dc7e94003800617a465540038022000c117828d1a29004611786210c2a00440ec868905910766061866f0c1a1854335805b00a63fcc0e581c705a612740ca865b07aa1452008c22f01860f840019039057641c40c28ced0ce219ac18e833b00a600ec01c834d057a41d43a0873f0e761e943e987f70dda1dc438b8d19030a199436080110a121b140ec90791941))) (q (q (ReplayFast.packedGroup 6 0x51e3328667029200940a380ad07ee066400144b9833612e238ac2810e29464e8c980912367006400d91b1847602bc1f851af8c0612c28d6c13f098546ae09f91a98982189c7ae51a780c6019467651938142028c11d802707e115862b08583117133962218ca490a7214c8c448d382ba03ec45d48a185ce0cfa429c8a1232618c4033806110a6234c3a08777080e0da445d4853914218c48d08852996333946588ccaa34b019c4618eff1195234e2e388d299e3071487b48a180ce019469d863119e1227e24e88a106d2227a8d1c63123430184032919aa33f1d043bb8404a32718c4033806523261714454919d99e234ea8cdcf0d0495464e8c9863111a64666678919580ce019469d5193a33246542e491931151466603280610402093439091978c6219a28cac8532327338429087cb23231d44850518d854a0b1a850c1ff2141462643585d123124634423518f8fa21c84125518d80ce0184032824b0e36462e3b98d3aa313171c433886b19c2165c8c3c7c9230b1f5c2f751838b1207ec7a351818f6a1c32885c023002e083266cccd90c9d391e0eb910a9b470da42a14d9b9b36368c72346e789ba1b9a8bfc7990f3a1d4440885410bfa1a425e0c5d50ba22f028bec6490a5e15e28bdc0c5053145e67ae82510f8545de86f85eea2eb0f4c8834c91817632428b9c53700511cee0f2873aa2e3030c81d516f806e0eac29e836c934b10fc25d84f08bc317844cd81ff134917860fc81fb1375177e2ef80af0bc104d68368134a2db031481d516b80b60164051916980360e628b3c4d102ed459623b848ca2c711ec24646ff805a1bfa197c32f05a53fc67f88500a2c308242ab4d9b82aa053c6cd515f864a14048aec7ad0e99456e0c58497022945660aa80b500f51bfe0aa86fe8fe31fc42f643358a5e1542197c335065d455e2ea8562a2ab1cb415a51538fe240a28a8c201056a453e85a8544a29b04fc8a5c2a505d9452629785528b031c9415a457d8b02185c2be51478c721a328a2c5c9011610728a1c7eb22831c94157512b85f244aa89fc4791f2944f632382d121b544ee2e38686a2731d1c19251379e8e44d685a82ae8db3084436c81189e933d243d351338fba1a42898c5d50d191f763ee8810a25f0c7c896c74f10253e2e17f8f8aa257132c09f8170a2530bd419f512789961a1a892c0f9223a448e8489024a243171c2ac511f8a5e15fa88ec0f91f2d420e33f9082a237090411d9119854a445e17b82eca22b065c08e51078072441a7e1c03f1f85444e05680a303993c8617c8f20a223129c09a510f8306035c08c510d86be18a2885c26d04210e0e0248382a213062408c51078176015a882c7850e91440e06d8fa2a2031d043dc85baa1ff1ee43cd4fb185ea3ec287ed0fd21fe23bc07c89fca1ff03d407d896ca1fb246c4dd80f715b93d6e34c8f5aa1f700ec02c50f98a4214fa84dc5ff0c02426a87bc4cf0a3143d60c98fe8a1df136487786030bfe43ce2dd90f19f8e1a32877c4d91f921eda876c7d70be943ae341868102e605c40208090a1a714bc8694d658aa615440258d649e4717442908f230b751ede26c84aa859b0b343db50e98b9e14942dd50e785fe17240458264a1cb0dc41bc8028a1c707c4858c631216143862e78ea0a1bf1d443ec50d98c62436286ec64521b71a5c32e50d98e7e3de415750d78f021e3424d50d581ee3e5a869c5a70aa143460fd8544a19f114c2f650cd80de01ac26584c2a1973fc427e50c988ca146a863cf050d1d431607584908c131824861c789091943060848174a17f1e2430450bb87be3bfa85cc4d1083142de39290248fdb03ac3f650b58f461ca2852c2fd00d201ac85250b381d605d2794cf290cd142c6393873ca15718ac66a50a78a421502852c4cf038a05ca3f6c62b0ebe1cfc3c487eca1470f7c2dd50a18b2e150284fc3df0955427623d848ea137123c84bc2b121231cb43c5508f80d2007400a806b021205b2846c47d1e0d422e3a090898d5e17b2841cc9904cd42063dc8734a0ff1f6c3a0507d8e821e8c29f507b8f7216f283cc015003e083283accf10b7941c63a086af0be141be2398418a0b70a7c7a6505989b212b282bc0a7013a0a5a829c6af0e813436686873ea0a33584246464d8c5619326d1c1531b45413e14081e50431411e13d8fb4a07f01140484fa78bba3e9a0f5c1eb03da18a281ec62903da3d72817c7970f5213f2816c4f32057027c2385021a1620f9a80dc0cd08e1406631f868ea02703240c980b0a0230654058500384f20a5a11cc27904a2077c11c4ffd88f612b22a1c5210a853fee7f480b100d63d727fac3fd07f635e23f8c6af0fe13f767ee84ac825f060c06b812e9fe31eb43af4fe980da0a0c0584fe781ce3e8a7f2c04b00513f8e0ea8245208d3f7e06180569fb719243144fd98aae17142e380949fab10c42ae838e9fa702bc05182190032015a7e8c5bd1f9b0c0411082ea9f931e74408879b0f7217442dd8fbb8bfa1a3214dc31b05ca2c8a14ac29b01420a527dccf790e913ec618682a505d53e2e268808b02ed3dc62cf8597160d3dbe2ea8f658b1e17ba7abc3fb09f53d2e3c08f499e0a1a32664c30119913d1e28f85408eb31d643d94f3b88f23cea7a2c51f1f993d0626d8f3fa04613f479ec7ad10213cee811848f0f0a2032085c6970d0d) (ReplayFast.packedGroup 6 0x331e9748cd5198e0fcc2208c20a5df18c435992ee98433d7c1ed86310ff23c14977921324223082977cc1b24224502663d2e905f218d433385c509a2331c34352ed85da0bac09b813b0e764b22663c3db25da1a5c60d8cc718954bb61ed869b25d70cd4610c6310ff23c143ca914123e6311c6109130a28330148a08c16a5d318c41ed8809901230f2166c2cd13e54b9e26d8a0c9f3f136c7cf4f11950a313c10085930c723c42404c80918514b960d690caa2831364898480988fa1d7c26e88089e2340a478887eb0c0a4502971c1ad02b14b863188d34a497136492552df8c9214dc31452dd88fa30d296dc4dd09b230aa96cc73b05d54b5e0948f7ca5a7188c30c92d2a5ab3d74176828304754b4e10a8582a5a30c0417751438c02450a967c2a5062e0baa69bc1291a6d4b362ee90e91f8e4062965c6330cce0a943238628a3b7476c11d52c9823a0b3a963c6310ff54b1677f8bfca5870a9417952c188fa2ff295fd0e91f8e4aba861d0f921861eea7cec4d11f394af631787faa4133d3c87c4a7d8c5e29f49048a84a57718bc5f2920917bd4ae63178c432412313a50ac62f143a482450a52b781f2123a8edc53323b54ad631790ef18954ace31c864c998f18bc6639212a5630da48284f218cce3c82957c5dd0c7e1a32956c47b20a14aae26e8c24a55304a417752a78402496a952c68b1e4d4a8e305860f0af14a861108cc4a13703ec84d8542a53f08847d852758e7e3de493a529d854a3ec4186864705a21cec163529b89b61a32848c47921214a6626d8bfaa52f1d3c390872d064a4a5c1274d198ab2154c1bd8d18a52f055415a529588963fc285ad0b5056947c63d687930f12190423c84db23e14a4e17c84c924d60fa409f91ab0982188c31387c305da155c207837b02e6430487a52918c4a1f0a947c4a10cb541463179050a50718bc941875ea51b2c048118aee91cb03e447250c181024302945c62f0e7e1e14944cf97186d4a1e7cb8a74a50b485c15952838f12447284bd09722394a067e6868ea4ff06cc0d58918a4fb177457e4cd58c723352888c3690c5e1d7c39f91110ef21d4420382451b4546ae26582f9235544361ae910ca4f7455433452798e821ee4874527785ea042a93ac201056946c68d891b323260be409f90c0a4e70bd4152830d05d949c623b848ea363008c01291b0a4db01dc3af8779080d426e3dd87bd0e5a1e2493682b28c9f426c327526f81f61c9e3af872705621e24936c607092149ae2438141098149a67cb8c2ea4cf10d41f84cd58c6233527c4c4db1f1149966b08492a4c7136c865526186ae10f41f8525f807e0f623f4c7e9102549763209006a4b714847a78540a2031484880525986ba03a47a983f699f7199c67d5257886a11ca92ac1b303562622929c4dd0955494632084dd200d493e1fb8435083946d68da89d6a49b00941fb524b89b6307a924c2fb0215491e3e5875121f14916315862d160d490e13c8240a483008c0128241015e0fda90ec0ab015a487291fc199063545768ae8324a47b1e5c68e523b825233b291cc0250036042266cccd91a7548de22c85a10bd948d61ba8ca8a467119c05852318c661a54343522f997648b6075812902e948ae09b8172a4530d7c1fb4cff88f613448f987990f2e1e143d48cfea44f18c482d52258f121eea142c441050a48728d7d1af0bf217ec2e090ff096146be3fc8d3f0f2a46ba911cf1b197548861af83510aa1487e0f681df0aa54876120802707ed480656c920115c1331e31c8cc723e547263dc83012391486e1ba90d2a433065c07081448c9f193c3f587250f06451290bc607091d4246848848ea42b032c2395143a28640a2909d209189548462d2852f23f9483e26e8c28a41b147c2c3907ca417456424743358b4a0cd2904cf1b23e5481e3e492058fae17b2901c4590bd944c631f9130a403404c56d51ff8a4242828fec6450af12e3e2ea8b8ea3f7175460b51f99ef20ad28fbceab1cb613e47574bf389b2136c5f951f59dfe2fea77cc4d908b23be28f9c47b0f6d47c62468499074a13ea8f7c47b19763dfc24651ed81f603e447151e9a3d2315a8f5cfb9064947a626c8c4aa3cf1e543d351e5803608328f1c60b0d0d47861488268821718cc08551df815607327c0cced1f021cf28eec3890ac5170e29285dd0b85476e0ef85569e7f136c18281b31e7d476607d8f96a3af160c2bd85a907314756232849d0a29474e78291c0a3a3012c20e51cf86ee10728e6cd3b0ba2472e3dc91c9901e1a3a8e3c37b040e155a8e2c0fb08f228328e1c62b0c5e2b8a8e0c5d5203146fe0c780b0a37b0dec20e51bb8b2e3d428dcc593206d23b607c80fb11d942ae31c90aaa36f09e414c51b5835a25028d6c49322b3424415a51578c5a444246fc1b711bd0a060f282810481451624791378c0e0ac2888c5211a7d3ca631780fb1e5143be31c8cd4a12b18f466a50838b0e44da630c18518c11bfe05a86fea07319ec841502d8c7e455a3e2c4392059062e0c587c4a02717448774f47830e444243dc0b710f5354613e901280f300b403c4cc388fa35423e6c26f0f9932de26591ac934b066c4d24cb3805a4562654c4d12289329e07091148cc7161c7a34113809a044a2b0c6950cc50526031866500ce32dc7af8cb300ca32a481c8ca7212a330c30e86150ac1)) (q (ReplayFast.packedGroup 6 0x18e2949c43907d2104a948c5c5252632da837c06900de0274054906ea51711e4828528980d647d2943d1f32167008c24490b2a50b0aac175516183de08dc0584c058b8a4a148b0837506f60dcc17c82a524e63ec493b813702761cec602864923e616c490f52858d3629aa93bc06b003e4b528edc0cb1f3945862e2916114d61a6c26885c5237201a40438fb123b608dc8f95161804e006c2989160a4eb21948f9526f88aa116455a526d89b22bda934c3df24c148f682684d72479499629285cf0b79498627d91e7095d494e26b8aeea49f10fc279522f89b613645724a0d87be28328ddc2f923760bb40c98170a4370bac19f82791f8947d617682ef00da0aaa8f9c2f9055600a48ebc13b25a90aae15582ad0051471629981ee9e9b18c47a651bb82e205d405e81cca373493c20d519f9e4e2e228a5c7f90f2a3c1a8a1c35107e144de1ef87b6a16718d433382ab0a6618a281bc3df20253f2e0268fcaa053136c7fdc6411e2317443464ef9a26e12b267fc5250bba3f4480c4cd984424aa2663c4db16dd31be09482ec985344bc3474c05861a0a949644ba383f20aba5c6c5d107be3c4c16685bb04420c0430182ef02523c1a512c55125221562356c6ad205127ce78292ae8fe315fc2bd8445073118e605581a11ef9057e978815f0c721fc417c863107b61edc7af83db0c8e27cc6018bf3257d1fc60af863905f218c41ed87b7180e17445c6852f0fe22e8c2d38bcb144a009c00d8351041215525e5c5c524351fc622c859d0fe240a25c6cc030b1640da535c6350b8a3c8231cc2f90c620f6c53586391ebe191c5c68c0b13e714bc2d289f2971b0f6c9668a7d8602269a535c5d117fe01bc1ed83f3178a02bc3a087f90f723c143ca85bb059a180c18092d71e0d18e660782f90c6a199c2e284d10d0e1a6c31c8fb104423362510c5850bdd1ede3fc87950e821ee426c8d150f6e04a430185ff0b82401c50ac22125a1283623e84dd1f9212aa0f1c1e3041127ce90890bd0afd276e23e9252934f191c15282f925d911d62e28334859b17442dd85fd0d1d057e166815f08ea276c31889a701f61cfc3c2928693b7057c16684750c62276c4f982010e7e1e147bc929d141a03ec9424a0d945228062c992b293e718c451080fb0e7e1e1493449db82be0b3423a8a01141a080450a86310e7e1e1453589db01f627ca535c2010c621d040b78249044229ac31882a525e60bca535c6310e7e33543a884bd25164b2c28e90a0942b18c41ed8a15143b03ec93d4a0d94422e3407d81b31f1230ba500c631150a287462780fb24e911d63188a6b1402304c1008475253a46e460d44758c6219a494b8b6a856718c439f87411ef205bc15984750499202612485a382de1d2c18f447580e242ca206d1430c990b360af82cd081a168c512835d1a36057c1ed847525720da495d45a389a20be42d1813f235649ac1f484c10c4e0bb496a82830032430418c8ffa8b470f6c0af82cd081a18c43fc879523e64ad42d1929d1701168e31887f90f2a47cc61081b7130911d60af83db14fa0f6c95c8201237510363188a6b1826080423a84cb235610348d8447587b647d4602440d89a229ac17c813f235613045fd82210c4e0bb4180902310161c7412442cd82be313c7888c57059a28941ae835f25950b3654282010c620f6c40484d105f204fc16684c11852314c31386410baa198c17687b30602431a166c64509a204fc8d583eb07d2130439d90930c46475a0afc47502be0d8431883db081a168c5e583db0c6249bc16645a3950a28749368be4881b11d40af83610b8a10341ba8a0d0b4618c439f878506c241448e284928b4718c43338a01175611643af87fb0f5a1f5c2d18c1b24ee18c40d987ef18de13fa506c631181a49bc50e447582be0d4451285c5252628341a883f708823d7c31a85c51e42103c1ba82f90c620f6c23a8cc70d2e484c67f90370b3a2ee2663c35107ee11047af86350b8a3c8420483750d3648446638b8116a62e3c77c4cc7881e0d843188cc701d64992663c2f922ce068c610c63114a71fec89c447597564bbc23a8c04941b057c1a88a250c622832512c3f5099646c48d54a0d981a0be41b083db0b8a10342079293187a11ec39f87f90f0a1e54917849093e73e5c5bb415f998e18c41ed92e918422f2c66a863107b61d7c3bc815f13e64a7494449f38ebe1eb44f98455141a136c27d415f8c621fec3eb875f0ef21be439f878524c20f6c51280fb1f2e057c5294bd58602452a529ca53233e2d720afc1b302be29d403b8bd4a5132a3c5f8919f88aa01dc2024a25945227cc22a85f10b9a17549088a24979729ac5e58a0108aa01dc8cf4c21998e308497484c90b8a335494c86310cce1cfc3c292e705ea042c51480fb25114b9e9748cc71842132466a92990c621fec3eb875f0df21fe4782873f0f0a1714945833525ce3e5c5068b770366057c038841d1866112c975c5d50be14b9e07d8a2525ce44c2945ca2901f64a2a94cc5c50c62306c19a87f9182e3c1494c9130a4ef49dc5b552e9998e18c46068a1d01f61cfc3c2848f08f230a2610ccc725d20fcc22092eb19aa3082975c631181a30f450e847b01f63432974c5c525d20f6c66a863125ea4bac90952f5a5d6306a979c3011e4d47d63fc879523e9331e66392f1899646ac8d885c52525) (ReplayFast.packedGroup 6 0x483c1b9815f15ee2b8455b8ad908b2174426c82ab180a17c257bcb8d0b8a1344837920f06c2057c31792ad15ee2aec22c930c971b2e340af8acd171a057c5638b8d02be2b2c31787f90ebe1e543c482a525d134860db90ca971b057c17c8b8c9a3b34847b54b8d9a3a2bfc56d8af10c5e2e3268ed1f1240234749738ac2a3e32b6455d862f0ebe47c457252e787be18bc3db52c982124b42957c7990f0a458a954c45917294a4626d913082bf1fb494e815ea46f1eb43ef4fd1827e132c17c8fd09f4f01140ba4be588aa3c5a0afc15f0ca704fc17c87ed09964a4415286532595057e91b8bdf02bd2ee61b1905082bf2ee40af86310fda3e9c5f25299a1ca15425f2c7f90ee61d7c3ce87fb10161f5c17c82a517ca04a494c92e725f54a663db84d920b20f7c9578bc89f4f2ee491b815f1f4e1fb2907d2970b8a4a627d3c2f90b8a0a94954812924ee4a5c318920f0ff21dcc7d391f30aa24b2c1b092c89f4f3e9c601520f85f20a9493b84d90ebe1e748f984ad08ee4b2a7d5cfab06fd2ee691b815f0fda2ee45efc7ed0c8a14bc17c86350cce0a949658bdf17ca04ec975920f0cea19744d3848905720d6c2bf52eb8a5e4b2c3228d3d0cea4a3a943c73b22830ae41754bdf85f20a9493b852f0b8a4a5c2a88373250d2ee631882f917722f943fd875f02521f5c405879d228241645ef8c4708aa4baa5dcc2f9054a49dc2e2929717720dd494cd1f30aa12ee617c82a50b8a4aa409487fb0ebe1f5c405879d17724502929d24f098948de3f685a50b5616140af8631243f1fec3eb85f50bde11645e0519fa5220a9496587c308ee155c862c36120a12ee682c8c471772175491b50b386f2155284bc0f9212d3f463138653890e4b5400c921e82bf1fb494e815f0c621fb417c86530ff61fe44058773187a4bc426a85d10d1a1a4c2fe830124a530f617c8be5854a191c96a802721652f563fd8bd18fae2a162e885ee8ca7194c17c815f252218c43f68be50ff619a439f880b0e421e145e88a8525e213548988c530c8a0a9417692d506022f543494a85950a303417c92910c6230f423d8fd104423c3c12581f100e2154c2aa868106c243140ba4fd18c620bbc180919e97a316142d58f1708a62ef2329c2f90b8a057c32982a52551194e3f6815f0c622f4453585d10ca52f465c485850b4a1fec62987d70baa17ba5c4c4d10b8a0be4512837506f641bc94c415f8fda4a7409f81290c62057c3af879d17123f445e88c1d250625fa907c33506e212225e8c47b1e0e12b426e8bd09fa32ffc5e28f0708fa2fd25c4c6310ebe1e746068c3d08f6483a0afc7ed02be2e242e88fd0a6070d8495652a58ba213448f993029713134409f9297025201ac3188c3d150a2e2423d91f30ff619a43af87d70e421e7425884ad07b64a94981c5c50be217bc22585850832154c03881f1049d2f562e685d518a6169410a857a82bf18c4606815f0ba2414c5ea51a98bbe3aca7e8c06b027e4a5c8f98a6b0ca604fc2e2813b259615441b984888ca7169432982951f33177c7624bd589a217145ea4c058fae1f543e48f050d1a1a4c2fe8fd097ab17c42f7844b08260dd42d08ba48fdb30147ab8bd523861fb456a8b0108aa46a23f6cf9905f23d5c09f8bd52386132c97884d526061fb48655307814613ca981d30715c13e665ea91c326051fb60d187ed02e12f563188f99261e2f528d4c7fb0f5204fc26582f91fe213ec0d184d502e646a48c984c2a61f30147ab92f105f204fc26a82a505da0c04987931188aa1f8a987cbf10ba21fec4058692a61b17448384bd59f3218c43fd880b1eae315c09f82f925e213542e88bd50d254c2e21f83f0a6130d8c7b551b381e23f5a7cccf57180a4bc426a813f09960be47cc830105de0bb4313829d098a46cc7a680eb25a14bc609f84cb25e2130a929c2ef044216f27abcf572386494c57c909515c9494e7ab930915c6301456a8b01238611ec58692531e3d4c267ab91c321dd4c1e2e887f91e0a451a982c1291e364162981d09515cd4c0657f8acd171b1d7c3fc879d1e0a1dcc5c652ff81f242727abcc0519aa3d5c5f08c3f189618c497ec7410d5e4b9e22a85d10be14b1654782a505da0c0434892138c022e8a7abd2c50c621d7c3c4847b091e03ac95683610ff21dcc782879d05f23d5c909905902520a949735213971a2f9a7abd2ad0ebe1eb462b8bf1242613647ab52c58c621d7c3ce8c0f18362f341ef92c4a5f73e9c5ee52f983e2155297bc52f0aa94b9e17c92e6a5eb0ff42f84fa79f4e17742928fd0a41f483c256526d836e0c9268ec47b06c6114497a916307be1e0c9368d1ca5eb0d8c228848d08064bbe3bb8786a5db3c6c7fe52e985f211ec82c92ad091e04a41b080eb25cf4a443e192d50aae006434092d0a5af2b1c56c920195c20f7c90052d182e205d405e8090a59311dc82852bb88f63c1a95cc5d10bd94ad600c802706fd4aa694887c30aa53f6e31a852f1fb5416623d9058a3e714cc29891f2a5330be494885c50aa2154c1b98f6723e5480e56d9203156d46f626885c5010e46f294bc4d10b8a006c043837b2371057e4d2815ea523189429992d4a43f04248dd4c0585f2301409f92910c7213442e284f301520fa42218447252632ac1b9837506f618643118627090e00a47ae873b243e160c2d84639814a)))) (q (q (q (ReplayFast.packedGroup 6 0x16d626e85b4988b43fc783415fa156057a53ec62b212926167e6831e8f6f14d48b945dd8ba2150c34645b588fa1d7c928879d060231bc25644a9a04e126a0f6c2210f924ba20afc2a503da26140af8c51182a18bc62d82f90ff6202c2ee8c450f6e33642da84a91861177617c813f05da0c048118c3083db0a944c281ed150e2c041008c57192618b417c85dd187e29f433487f909a21c843ca8fc68bbb26140f68a871602080462b8c930bba3d3c5f342b3827e49ca0f6c9850c5a0be465581ed151e29fc29087b7095229da0f6c2a5130a18b464987f90f2a19a439687fb101632ac17c81ed161a312c26c905902524b120f6c62d130a324c3fc87730f2a1fec4058cab05f233fc86082b317c22b545f78cd920b24bec95386490b9a04a439d85850af607b496a42b385f226146498cab0c5a1fe43fd880b0f2a19a439082b30252416457c92fd04420bac180902318450ace4c28cab0565430631691371e9e080457c42b38c5a0be47ae82210ff6202c17683012046134461184d9200e1804159928c9f8f3f1c0948c2f19753f1e7ae822125f932ae4c2862d05f204fc7e382ed19560c043fd880b204629da7e3c627249d32ae4c2862d0cd21c8409f82f91eba088465592fd161932ae09f82f91eba4b5400c82ed060226143168c930e7e1e1426585dd23624b4426a80eb1e762f5c1b490070bfe12422eec98505f249dc8eb813f05da3d7411092d5003207b439d83010f86132c31690c1063245841f48cab196e135414584431f8e4b4c2ee925d18691c7638e8746a62f174498ac5972221324e4c28c1b0a42303c31682f91926301c3db84a917f9324e4c28ae305f204fc5368c1b0c5a1fec3fc92a710161dcc2c282a51eba4b5467f82210e7607b460c92e90c92324a3bfc77f08b9491e1b08414a22318b483f4b71a48e4ba253ecc57187e2a1c8888be6930b4a744c2815f16e22e1457d863114fa3c9a863d0c70fa942fe85f8490a627026c3b884e4a5b30a9496c918ca61f18b46179100a61b165c8bb90a696e34a745b84fd18c8211f426e8fdd0d212dc64c28fd1134e0c045b85305823e126a8ebc2f90046475a5b8c62d16e24bae3168f2696e32dec9288b708a871484405880f0f6a1c743e486af0a86093c2dd92eb0be13f4694e8fd08cc71d443314985a53a2612980c12902e1401680290a69f8f4ba47e386929f773eec2de52fd84020922254c7f90f2a1fec405864120464134254830102520a74176511187be444297dc4d905d63d741808129200e49d62ff84ac9fe311547f84cd989b218bc3fd8cd910163eea90bc0f90e7e3d343c2921699b313643fd87f910161e543b9869320b216f41808cd89ff7165c2f74c2f87b618b43348721049e01c412487410f46150c2dc836124ea41c24c2c9851fa24bec09492fd02be492c9808c2f15d217443188ffaa6031904826879d10221d7c34686310ba22c1297ec15f2496310c60f8af30ba2190431887e69ff71acc7fd52eb80e20d841ed92749ff729f43494f498c821744663cf4909f9261631692fb02523f4466387f90f2a1fec3a392eb130a12b42ff8a7d200d26163fd880b0e8e49b44ba8ffb13094bae93692ea998f331c31687fb0ff2202c3ca930125fa12b45bb85ff1e214c065b78ffb17014bf6826879d102229f481152fb9fa20be431992fa8567080415952fb854a191c86b52f18c5a1fea975c4d909b625d2663c4d9198d472e2e891cb25d314842de52e78a424b5e2e885bca07b199c81e92d49fa33f4492751b1899604fc8d884c2a49f132c09f82f91a36131431c924ea5931614952c1a3210944d689a90a6a10b42142fa5181a302087a950c5f524fb30f418f50dfa1be17d293ac44b0829496e0618176a0f71d04290907aa46703e449d445f88be48ca90fccbb240743fc2dd440387be100a8f9c367255946b6061805aa2c70f7c1b4916323de1e1c09487b925423d728cfc369251543ae26b84fca1af199c96a8f5d0046009c24481ea9efb18b492d4f4f8c5e3d3c6d14d5b8032008c9644b8988a6100a512cd5b0f3527ce0b88c7102e51fb607c91ac8ca715440258208865311e486b415f8ca6289409f815f0fda2b84978832909aa2e242e885850b4a16ac9018adf13e61f52329ca25027e0be43f686530b8a467a329ca250653194c97887ed0996199c17c810b0d2e04fc31c84f3015202bc051843f1efa43ac26283290c32197432f85ab09413d5e22a8d02987b1abc3a54bdf81960734056847095ef047c27e4a2582be30f457f8af7144a30f47ab8af70b56057c569845502be2b8431790710baa2f7c5844c3d82be30f45788af7144a30f40af8ad9159618bc97e4c3d95ee057c61e91f3252e487c7ab4b8d8bde1f5c5c687d4a43f17141ba85ab0aa214cc2989274a3e730f40af82f915b618bc9804c3d95ee30f4512c375252e17147ab82f90b5628942a8806b23e5483e0db8a52987b3d5c0af92d70c5e4c1461e5201887e0fca57bcaf71ead47c62e886ac9a4b1e5409492ba971b1f247828cfe95ef4a7457b85a50b0a057c5c68aff15b649f4602c62f20fd2e3614a85df171a2b8455b85d108b2349478b4b8d8c5e487a57bc15f171a134494b85c520de2bdc57f8adb14722bc43178b890ff21fec33481290f2a1f5c3908cbb07b64a9257bcb8d252e171426882f920de) (ReplayFast.packedGroup 6 0x4da60fc81fb160d078e01e81e2a6cf165c2c78c58857f086415f81e8a6cb035c098536385fa05ca9b0c4a502891c7e0f5871ea6bf0d2c214838ea6bb01dc484535b80ca018c6ca46bd8e861af2633c0c718cd082601e820d04124d662e3855093b3286c47881b713b14d5e061819103994d5634a851aa6a714bc2d285528b3303142cc512f807604221d0c0c303990d5e21e8357074124ee89791c091d324ec0db81b311d124ee49d81ad13a54d4613f90991e594d3e219842709f54d3633a8334a697085410453498c8e19729a3c623098213141af930a9fc31b8c3c547a189ca04c47f087a0a40f481c2dd5345809647ca060c40b0181345e3d4880b1a2e13ea9a1c695093a196a83dc62d20f54d06119815e9f43063c03580cb1f414cfe1a480370d4d45be1fd916ea67b030c28d533b8f061d9a848d09120494ce68968ee2a66f04fc99ac2f905d94cce095904c85b70a7c16d533188f2126297ec29f0d511ab62cf86aca48b15d48b051d5899a475208ac11f02293c560458f149f8f13347e34be189962f82678c69919e1471e2e491c680f302d403c4c51899631427afc5c725f9352631892448e13199c384469f8cca352434f8f5f0005344e31690ca882f01346894415882e1a0420a411582fa04527c7c03d1f1d47ae8f59024a65f0a4414780b0a65b00ec02b532b81f640927cdc23305dd3dee7cd8f7b20494ca61348267051e0902993cfb1061a094419f51e180fe4782992c03f00b14a26034806f08352c8e17c806b00da02940538b2325114c8e05d8090a6430c1454845738ae618a298fc2fd038a325a98ec47b09214c6e0d0831aa63319242bf530f9a0a064c0cc8172a5fb14cc1028552a5f7037c0ba51df8142477a962c18f1f454b0606d8caca54f00a409d91f4a53b136c3f1528d844a0922753ce811b8209147535277853e491a0fec1fd0e7939ee3458e7aa4bf064c8b981cca4bb01ac0368f5ca49f19e40bb51f380de47ca923c30505b5487e63184c298a304f462850438d0e410c0b9521b89e6130a43dc04b0aa1194e018887a83c318940f08652a40b06647d14caf804632ba634c17302ee01ac38480db18d2012400191f386a200a208ac0d1022900ce01980fea2c70a0c12045b9a2c628f2116c5b904591c2601380230cca3e8c38480ad23bb3fdc00151c386ba0fba834d06905953d4e31891c29dc70c141904ecf89963b3a766cecd1dbe1a2c7714ecf890e04f4767930b09893b3e2658ecf09820fc409e8f52827304e426051d78c321fc28e9c64908da18a27c0c1f91f0146c60fc873ca33f2db41828b2ea31f0b2c8bfc0e50c5145ce050809f0635458e54f8225161911b615382a9005110e621c846ca2c30a2410c50c98d1a1a4c31f8b47060a2e42228c4510a012fce5f990c8a29f067418d513788fa13747ca5111811642e287fc627058d33be3188ceea1af245c26e8914a1932fd426e8bfea187012408450958c8e4252860c4cf2461037606e80df0c513e2607c8f88a12b0aa41634f4f83260c6a78ac4d10e093b3e26584be9ab7474c3914cd98cb23b3a65bc305238132ae2298f16992701fc0b94c51890e13022c0c5810fad2e6622c8455173130be24283f09847453c1574bfba4be014a5f0c13f0989280629085ba8c730a948eb815f0d32071417c8fb1061a0cfc13c823b243600640848c968c6f135487b4161940205822eec63d0c9916d623d847916dd058615281608b47173c8ee45438f6a48120dfc1fb261905860b08c9305f206fc2a18be118b618b42d191631955168e2da8bd68a870be409f92d502be133c6ad41bf8c5a0be45fe81bf0b6a301a0dfcc1b17fa190417c813f05da3d741808221239505860b081be86230be409b8638837f06fc188862d05f24c5c61b85b5189507b632084a90d1906fe31682f903da30dc5c985b518962a3c0af84cf05f204fc17692d51eba0c0411b822119b206fc0b980710b46092a0f6c15f099e0be42ee86370a86316c2e88bfb0c8207b25fdcbfb14ed150e0af84cf05f229fc61186410ba22be410085430d1e0c0417582211e2a4ba25fdd30f20a214f488845dd82be133c5fe8a6d0c822fec60384dd03f617725fdc15f099e0be409f82ed1eba08841418cd909d206fc65b817307b601c48c78cc494eb44b434749a78c8a314231bc2f9027e0bb418b831919b105867a781610c8e0be43168637094a18cc86b8129134e18b48f985b51765269e0af84cf08f61a5424e91d50cb613544d38585095a0c047e8917f14ea080457646378b6a2fea0b0cf4f0c8e18dc23d90950a421294319815f099e0be486b8129026e05842e8921f1fba296461791110a7a4ab20b0c695099e127423291d51f8e196c27a81610b0a10fc92390c2a12b0d9c2ca90c298a31a5424e8ba18b52196a31bc2f9174218dc32285d103da31445fc41ed89ba3f743468129101607b47ae4ba1894a057c34a863305f2435c09485d11fba44442c285950cb612745d04fdd8c82137423e8fdd0d193d3e94e8f4e9f8f1a5424e90c886230be409f82ed061e0c4466c4f4f934e0c0418b831919b24bac98b8b8099b30be493b815f027e3ddc05883e909ce32da655cc1b25622fc25f0cc23233e2f82649c2f902be133c33385cb246131be6038c232506261a62dc47b258131462c385cf222111a623484610161)) (q (ReplayFast.packedGroup 6 0x156c0f28008809f07940eb8d7b0aee36140a18d6f0abe00266b981d71af6013c6c385771b0a4e9c36c8d6b00120e4413f8d751afe02c46be813308460ea4223834b1b060e3c27c8feb0efa11743508ff48287075c6bd804f1b0e15dc9d38009051245840f280b10876050c27241e5818a35ca0ebc04f1b0e15d46b9404f8aee3614027855b0aba35ec69980c71e55013e0eb8d7f009e35ec21885771b0a3ea46bc83a7068e0e3c3b186ab03ca35bc06385771b0a391c10d8d711ae635b413c81e683cb07948278d73208e08b20f2c04f0aee17349d38d690afa079401e81dd005214d412fc6490af107962e68577009e15f411681e51ae508b62bb8d8503ae35fc7d48d6d009e35ec2188d79074e0d1c1c7875d2002031c9d380091ae235cc0ea8c5f04f610d46be8297048608b2027c04f086e35fc0ebc5770f99013e6b985771b0a4e9c13686d91ad6002406290ad064e317c6b8827d1ade01940eb8d77009e097c0bf83bd1afe0844099900f0ee10e7e1e1856d1fa60e7a6bac44104fe0c9a131c423074a098a1c8c0cd072135a600b8f631ae5359e21f8f428aef36048b68d7281cf039c07485710aee18a22b9c56f0ae50bce88b873b05e51ffe15392d325bd1dc621382771fdd15d6222800904fe4e9c193439184fe405a116c271045909b6004826b064e35ca12fc21b1ada1b146b9417987821bb2004c0091af6097c6c04133817215d2004c0090ee100ae1d2888080133cc46bf84230012359c0cb8d6900c605e40158d6f009e06446b580b9033a35dc1398fef1fd604cc6c040099e6235fc211802b1ade013c0bc8d810db235ac05c8009092e360c0d0819b1aee35a413980631fde3fac3b8813387460f5c1e68d850ffe35e2004cf311afe1b646b580b9084600ac6b7804f02f2027c0048d77033235a40318d7504da3fbc7f58133072109b60158d6f015a09d41368d87212635c26bacd81005635bc04f8d7480133cc46bf86d91ad6108c05c8d81005635bc04f8273001235d62af903b1b091dc604f805a83d707ac12045758db235aa12fc0ad013e0f048b480568057097c3b8809f005615d402d402b842a04340158d728ee3027c055812d043115d61eb8d8089cb0a5c6b943d987761bb20f3c251052d07960f2906d0057031413d821900a6359c36c8d6b1aea361400d802b007a00fc9d48f311af236146bf83ab0db235ac062805b07b20f046bd8423068e079c3ae87610eaa1dc41b683f91c224c2c1fa8d83094a13e424b84e487b335fc6c283d90aea4f2a118c0c904611086210834907c93cc66338d809e570ef49b58f2a9a6717ac6bf46d99b0245c46c28c67279a35fa006c34922dd00260c4804d00123fbc699900f001a0842004c00700121b626bac17d1ae9038e071917e9aeb359c0bf82c31aed1f362f58d84864f031405842bd86aa3f9212fc2bd1ae9079e1c78fd50ab6157c6c38d6f025a45820a1c1e503ba097c6bf842300a2090c6c28f311ad602e49e782fb04ce19d4340817702860c9c6ba414383ca35c403281e703a2008c6bb82eb067a443c137814320aa1f346b453cf83ca07742cc825ea2e345c46c043d587aa016a667c191199d4f366b98f319aea4f2c13f8f30a79717ac6c3510f83120af615e8d66a0db0af46ba4ce78e660b6a097d10f20da04ba671c2ff00fe05da635cce719c610046354a3396da277407d8ab293374f2c519899f01f2266a519c0f501ee28ca9e5c8fd11ba03ec47b4139899604e2209c4d1082538469e58e1107fe35fa9e5c40107f635f29e4c3471fa94f1e31a876e882f034420b47cda0021f329e2c35107014f0e007838c91e323c44ff80f913794f06278921b01614cb6063932ca77f06dc8ae84fc85c30b848b9405d818a01729dec0c500b535966b2837ca77700640138380a7730c1479353b781f63d326ebc1ab0ebe1be40ac4d9b9b36375a901c3df240612aa90dc0a9014a01bc035921aa76b3e5c3178d60a76709146f251018c5a4402792c5c91e494ec62c2913ca75f11f425652898366294a837c5c520de0dd494453ad854a49729d5c06d00d60a9417853a99ada14f46bc53a7813a005402953a580da01ac17b82ee9a33171468c53a38b8a1542791c41d08320d841ed8f22a50b0bdc9d1823525094e8e014814123e94e861f484e7097d228617b88a104c94e7e13380bf011d29d6174862885470c1453a8ee281df0a8c07782b0a73b00bc1a1539b95c60da456a4f4389763d0a9cccc5f0af5045e0688116a72f4af489c539595f607ec51c4a8183fe07e454053938c0a0aba9c8c1fb14654e3e0e28516a71b1d6c3a9538b8a3e41f29c4c9210402264a9c3ca0301f227029c2c649059d0b7e14f822505bd40168028f34a31f07ec8534eef858e0b2c0ce918f0239336666c8eeea70708d417853818b8e154a9bfc4530be9437e86f85448b4716342d1537d85420ac29bdc6810d0605ca9bcc027003e006417c9284895319042548690a64711e4320902309b612a20a2c4c7099e0512521c039264528ae52181ff14554dde8ee835100054dd623e909ea6e718bc3188912a6e317142ac4d9382aa053c6c950ff8c3243fa9b7c17f01721b229b6d36d0f7216ec16685f90d654db640787410bee1a3a93ac4d91e0a1e5493a868c909321249b5c01b00ad375e6c08dd702a237829b3c59f26cd) (ReplayFast.packedGroup 6 0xf5606383d49e673ccc9c380f701ea2b8a799c97311ea03ec4904e3f860a1fe480390090c02491a716ce3f1c5a14f471a4f2183663b8a781c62f0c622a92767c625050d361e14f81ff226935f631282a9253135de182893a8aeb0d9c2ba4d3398ce1072634cafb137606cc55648e198d2271c07c88e098d303ec07a8926876f155c1db855284e709cc1378e8c964711642298bd8961b0aa46bb4b098c824a6a48fc023123d2c1617e91e090d7188c43548698cce21a20b0c53b02c110861fd84208a0b183c2824aff819a40ba291c6990a4500ae211802a95db131c9d040c1886a03023b4c44121250086010876895c31a548ea4ad387a64cb2561c06126b52ac60cb8fbe953b451c86446098c5e182251dc2f9254d26fe17d9328923f005c767486b890a475a434c67118d11e3e17d93268ed30054591474989924a4a387c4bd24b11a96315863115f1062602681890d8d175e0cc8fe88a0f0e9c9e445058c2e189430e8d8689c7112c1ed841288ff175c2f7444f8baa4a446af86b2882b136c89942bb82be074e2e48f2081db2bb432080ed15fe136c0e942758baa422a10ec4d9226508462ea901083df16a486e4195832a0aea0e9cae1123e11e40768d7d15fd049682782ea821f14bc88f90a90af103ce10a81ee81db42ac58680f31586269c58484e301da135462f40f389c60e8c20a8ab10ed226fc48f81ab064a1d24387821f043a074c3a586af0f221b7c07684d510d221ac84285ef089e116c13a8aed024a049c088810f01e63fbc352900f08fe3e541084415a1562c3448f8769137e1a54076913d05a23e44282850715c2041c07b8d0722da016c02c8fc300120d0c051801b0d060bec20a8a3b00ee2b4a271d0ab161a138c8558b0d0b0a16849a18ac28ed342ac5868f031612269c56185a115c22bb43c787690be91e3e54e878f257a2b8254ed0ab161a3c0c58489a71586114c5698aed0c822b8423c86950c6603b426a849909360e1c1d28d330d1a1a442e6830124222c1436c8ab1060a2a7479085c902c11b6616886d89a6742ac586891f15da2b8423c8f031612269c56185a11a66202c40987b50f061d3c24880eb023e3e2c51d832521a22ac48448b049e0734cc26790ab161a03b426a9131101a1e44781844b26aa12745708aed227e2b0a781c0ed09aa18fc2ea858f1ed934ce8558b0d0c8e070c02d90ab161a1a5407685070cb6161426a89a71612317e2ea8fb3226123ce91c83f68a8b19041829041225a1a42191c0eb260103b60768695216903b619180ed25662c32191c0ed0a89080e3178c5e81db080c24e8ac315da2b8407683230b421da63eb878326122b4c3ec876907620ebc1b0836707122c1423a8b088647080c24e8ac30b4203b42fa420384062ac41918f9116190c8e19192b28a8b167c5864523899e4e3a271c6450b1e2c22101c203064716142cf8f331619080e10180ed2109080e48f81a30356145c26789be81db03b457041f58b9233ea076c91f089618bc0768515099e26fc07b8d611f2e2bb2076c91f218e2b4c576862f08f203b462f89be81db11e4320844b099a14640d1886910d6071455888f3161a1274561844f08b63c0c51d910f0b8a2c141b3859502c22a7418283231a661d1c3a285db0f6a1e0c78285450a7e1244348820303ea148c07684e31fad443e22584cd0a3207145588633034618bc7908a9d21e30c143f74f038d1232a2479c8f31e05431e2298ac3093a42d68558b0ca16718d489d50898b4a44f2841c201210541b62e885d518b940fe26485c507d60dcc20d502f887611ca786c0771e1a093a815c62d0c5e2e9a80bc5370481150e2e8854321f1404686385ec839b03240e64fd383fe42d4850428785920b2c143804e988b0f7c62285ba9a1b17547e946bd8c5e34321b5c1ff200101ee018836b0d7a01ea800c6310e8219a43d1872d2001400e10087b50e4a40069c985409feb18c490b4fe58ba243c27eac30520453f4e7d9869293a303d407c89d098470a7c6114f4386ea4dc279bc35b07313cc655f8f2b956a0da455b496f88463182478c8f112de03dc07d891c92df25bc07a8ade817b02f40494415883a13241fb84149c8f030c87a4e11815a40aa020c173008205c2021c047008605d26c3c35b0739331e26c8cc69b0b136481784ac827313a409c4d83807a01626c0c5970baa45dc8c14d7f88aa17b21afc35f07e935f6317873f1a1a432c3c893049af718c47934d7995e628dc8c18af49aef49cc7d8830d01c2413c1674d7586d214fa6b9c52f0b4e42ca6b8c677083935be0d580f523d535b60d587ee9ad70bfc0b84d6988a642226b3d27d0bdd34e639d93849a670c8c61ecc3d0bdd317e07b8d0c8f9b1f344fc80f515b11f3607b80f9136d1dc6037843f20211d8e23281ce8ddf186431382c88db31a6417e8d388d57191c2becca7059115de1ef8fc9095d15d607d9123092515b61238509055d157e2e385568abb0d841ed8f1489cb11e41b4848c884b06842794419a3b6032c9a2841887fb17240af43e38c5e4bb21c7c5c9222109b63128617058d08b6212818d0d7d054671281511b1d04c617e833e800b109405b83fd094e04c437786eb00221aec1f1800500f507a633b924e83cf02fc129900283cb103c81f41d78a0e359a0a1c1dd057904ce2828f36809f07a410c4009809e))) (q (q (ReplayFast.packedGroup 6 0x403a8f0c617059d476e10c827b04c1475e05080af08e13396672810e842f085c2f251d595360c1455551c3a74e16148728d010aa146fe1dc8005223d46de4ec81ab0366262a3fec1990ff9078631281e0a367360c992855883c307842a951ab87be49e28c3c0fb0d79460e2638686a2ff005c04846ef8dde013a8bed2ab187145de020809126c545c60de833ca2df027c9834d39854a0c349398fb1243234e26a6cd4d10150c5e18b8319016145861fa8377011246e28acc4f3033613128a6c2a5231a15f417944a9888e09fc05842c789ba11f416382cb060204342544fb98e7a2bb67dc904087db139c25f8aed19e20fb49335147994e0b3a10ac2152631345e1808dd28c57136c3158d16a27f0c0411084309a2f1fec68b513b871e32a402593c49d73134475c5135899a146a899c2ff225b022c268817282631a640e28130a24717443ed511ba4320b3a83ec62d20f944463d9877325d1443e0d58a52838f028c05681c6957f07e40fd8abea1c731fc19e4fd38a3e3f4a713ce2702e943267d19362a18f08942e7918724c942f650e8e789c670bfc719428d851a09822c1c6230c4e160a472cfff11c940be23c8202a02b456488e4fff81f603dc4874fed83560c927e5c36912913e9e1ef91009f4306cc7f84f3183ea058278cc48524cd2e9e5d38baf12a24a0c55f4ec183464a5275cc08b1f1632a478a8fa102e93ade2e492489c87080480045d38ba6429a71cc7510c061502719c5c90116099a2e9c5d30f7938c617d834297c3189c5f04e2b888e13ca6a3c2f91a8d38a66ba922509c930f661e832487cf00441f346b18d621402382c23509a2022c714835306ba1c12714c2f9147600a417392fa9a3746ac68d82350209389e96281769c4b03248db40e381c604722d1c5250b45388e34c82fd1ffd388624e8f909bab136c9df4dd385f245321c6c423071936be25283ee9b33191c9a14d8f8f6a1c949c990a09b1b0bfc04585c904d1362617f85c72181324e28f85870a7d2a060e08c9294fb01247d34a238c5a483250ece710cb239da4fac375274527ae07492d093cf185c2aa41dd8a6607742a9496fa2ce1344341841c8fa72a049ca476f993a398a3b1c67902e11d5603591be8e8b3cc456e8363159d14b6917852d15e11b9637291dc8ba71c8494645b780ee00222b8c38106fe17148a44005800a360a018c40100620e941a38263271a0db22b7c06100ce36622b4c0631f9512de25b843f238515262e8936c88630bdc175439f8daa1d541b643558b2e2fb2160c05108623fb20c5c47d16c505463328629020b121c2428028800b00f402980a11f6a00140ee81050ad215bc104410582a20e7c0824151807a014c0508fb503ba16dc1064105807a014c0508fb5000a07742b88208816717243b14005807a4f1c0ee83cf07724e9c02980a11f6a19240828a23028627d40c5803d00a602847da8649079e4e9c9e381dd020a0ee45118143019e0d5468380550e8a0b04059876f0a9245f43e985d3217a1b0c7148e251c72363c71e815102f60012059c3cf274e00f402980a11f6a0b043a2818b0c924f1c0ee8105077200bc5118143019e02cc6838055079a0ae450e857301d2446c721896f1b12374c7158e211c4e0144211815318c125be6c689e71c66388c6ea8e3102aa25ba0c5c03d00a602847da81dd13d60f3c01e805301423ed41dc81dd274e04143248a23278e050c06785790c5242f424383cd007a014c361855b005e0ee475b8eb903163b02511c0530142187480a857893eb03744f5c52f04190416154810490d327d453e89ea8fa71f4c3378869028d28760ee917d0419279e02680511c651fa62f58ec48e8b0f347d4802f1d750b0601e8053014619249e381dd05860b049bb814301ca1d123e9c37100d6439407491d28e8b3f6c106471181b21f4a082d0e50419040e08181050aad1aa63188a1c8ba700a410c84871fb516de2d3917c8a5b1374573452b87f616ea294c2f505d5149e9d9800888ff0a54755445b80ca01846d743038e22087a16cc7e9238107f60cd843f1f4a00947fb4185811617248dc40f185fe283c50184790606279c07885fd0c86289c0fe8a230a5e06120feca030b2a0d9c29f87bb0f123ccc248418585fe27045078a0308f20bdc4e79051205e42c2078c2ff0606279c17d89dd1406270417b89cf053e210c422847f145214ac29685a120821d1c3a587250e621abc0fe90250bde17d407885d3084e16dc22d8fd719da061416c447f85fe283c50182fb13ba11e44e082f7139e0a7c31886a90e8a4102181c2ff060627d44e08a0f08fe190c5138bcb21c511fe17f8a0f140611e44e082f7139e0a7c318847f1446431c78c447f85fe283c501847913820bdc4e7829f0c623c6417f830313ea2f2c513852514510c0e17f8a0f140611e44e082f7139e0a7c3188843108a0bec4ee90c9144e190c33487411e321d3c39686af0a4e14a4192858f03fa17bc6bd85f51e9a02e423f8427060646ca864c2ff1406283c4e086310ebe1e2498489e72192438e85b8a22a1930bdc17f89cf13821a0c87190a88b073cdc2c150c785fe148451450b78b2e0daa85ac62d241142a62d39148a0c714bc2af502f86c207c42af5011a16e1d1a807cf5f25313efe3e6896901f6245a470d06311c2242a7cac1590dea1bc47bc87951df1) (ReplayFast.packedGroup 6 0x25940838f33012616dc47a4451834611423f1c52520e9138e23d92ad0fc63c741b084e2a7cb135487953e38a5a44c29f0c58f27bf175483f53dd89b64f6a7d7c62f0c622ada282c5051f5e15429edc4fb1e7a44c29eccaad036e246a503c1ab140d15f6152857d05d94f5e26885c5208517a626885e8a7ab0dcc1bd846ca7a718bc3188adca7a34d9c2d68e78a72328a407d8c1aa3cf306407d8a26a1d741348f390eaa40f29b407d89a89b0b11ec6c24fc583fe07ec517455d83fe4e42189c3131f89150e2a1855d240d4f3e2e890a6a4af3e5c7c18f9ea0a34144301907c9993136c32092631992401a51bc1ff03f628da7dbd0691f6e3ed416480ab023937b692b846a8ddf191c31986ef0589149e2938deca79b07ec0ff88f68d570a9418686ab24e54f2e88683f4a2e319d43418342862b0bf418a91709ddf191c31986230c4e3bba9e4c367158d4bf631692fca78f190426e87e69a9b353458453c58c86175426d87e69e8b18b47a253b38ba203b29d4c06d00d20992140d01705024c629bcc0c708390dde11a9378816702241bb80b29efb3df407653a5861a46329d0c7250e620c8a8e8c4d1010e47429cfc08b05fe13447c5939f02e5473e2688087239d3e7609d8f5c88cf119c7ce524da49a3e8a9cfc0db218546e691c90c323714e7633a833ea3c718548f151e581b227ca8bfc02723c90c8e812832305b545de8bb917f1f454e56316873ea4fb03ec5fb495192c225b41b189509f9749f47e5501581f2405275cc2ff1d7103ce29b80f28a23008c288462b8c8218aa8b0c01b22c110662688418a37f0f3c8df51b7863a46da382c06d0e0915a60c18568882b190420a48e1829a23827dfc14d1f7d35f61538d7c84bb432412e8f72a13705dc06d920487db0da484d4139a14a133c1f68138a71f4cac5e3538d8baa2b42867c5d5219d4e2e035806f0985496e17e8efca41b0bfc92d51dba3e648328a3c2a5228e0bb2109c21323b53b3e311861d1d9d45fe8bf90c8a2ef071426782fd22ed040e06e810281e70a9c07953878c6a154c30e8686a6db0c348b150c9838a133c92c90c8821f169c087536b86f20dc451d43c7878e0f2c28a535ba5760c8c84e533f8b4e4bda99dc0c504d14cb6229926f15794ca634282688427413c109828ca237446c88b5141a09e45028c1c69923054c9e26384c099ef135467b44bd967e12f41c74d339f861a143418d071a654c6e683802f04c944464c383df12c92fee2518bfa8e3b1c7412350a7a222429a983c58f18a94c162cb8c14a6034c044fb847d13f14c0623d847914094bf61b4938a80ef29dc03b8bd6830b13440c252378b2a4a622f9d2370be54bee2e790748cc7198c39f408d803202323fbc62d0fed4bbe1ef91aea58b17ac2dd50b586d242d2364d2c50d9148fe91f931b0981268e0db81ab13451ac60db86b09ad335a43c34139827202c2976c5d113314b7e79389469f97252c7e58950a4af495c20d47598a3e158c3ac8540a3f7444c1a051278ba247ea77ec665224d179e05080a30bcd09869cf82609a3b116468e49499dfa2522935c4c724d54b4e62a84db18694b4634a865ea30719948c152b3a36e250a929cc5709b630da108c63f04212efe92984c0866f19dc19b9362973f19bc332866d00064ddc959494f80ee093a1c0c025070125265cf8455177d1b264a48455129d0f9e1f386c8a58b1164229895e9da314bc7ed866d0aa1370676d8ed108023702959c41d07e531d60668c749d87031c02d47e98fd23b0a955c4971da5322e645805aa54f169486e4e2ba0e638aa238c0cb08e14a6e26d871ea4ff114c93f4e399eb24852101c62f03f61cfc71c8202a53318bc3a087a306ce14fc3019050a4ff0d8c07b83b12676124a92dc665099642ca09ec13d00510d466c690e719520e3c0ef806d00960d449a28a3b18a2490291ac465246933c614e8cf08b6b441c63b8268831716d40c5525582be2ca2527c1ad149d490e2a68ca8a45f3e2c8f6cd8d1c4a38ca8dac267248609a2866d0fd1bb53ffe02d910721f6496a4e8d1ed13a224e27f9cca923e60e3a5c2c1ff03f628b2472cfff11ca26ba46fd27f11bd275e4eb9255236a2e127d9c63125f9346e8668d1a9e6313447984a8185f62a0268ccc5f1a31351e2658d46923f009448f4c5f8a6248ba2b7c0630add00e601c8ff2845f19c43368269045e099a01cc017028e19c433786670cca00e401d8e268d570b443554419810210623d0c5971f65061e0c387a08e3f165c62f420f841e1c7a94ac067267d4a169d292848b47190c2d149d793ae23bc0db8a1891bf237c4dc45838c32160a949c01b011201248dc527d86ce0d944ac418b83162d8293cc05527391fa63f48ebaa4b30714267931f01b64d8a8ebd1d7203927ae340866d0c5203744f5524ba15a0baa678c22105e1148e67883c50a4545f6925917ca13f11ec84f50f5a5de101a288c2ff027628ec0ba82f102e201fc288832d222643d2361c6c30a31493e1ef822500ee36c2924c10700111ede3db857aa45f0dcc9d151dba09e476a912c0e50591485e297911f069e1fc2359c6b316113dce26786991ee5483608284bea4130a9467f4ce58b8e3d6a28bc2af0c0e1232087d2f7021e0f141d9d1490d0219d497b851b19ca1462087d1490d0219d497b851b0a2e0ecc087500f8b8e)) (q (ReplayFast.packedGroup 6 0x3e2c17f912d01b601ac31a86190c2e471c0848d190abe19441ba837323a616c209ed00b1f45042608480cb1f160bfc89680db00d6022c2b98373207e3c5409e921d1f4504f60658f8b05fe44b406d806b0ae6317c328808b207e042406f8137175e1a6a084c617238e186c0658f8b05fe44b406d806b01be022c71990e7040a15cc8058ff3207e2cfc99e8fa28197022c26882ff0b8e18d4065813d004e009400d903f1fe614343338108827b032c04582ff0b8e18d409e84610a1a3f3c8ee413d819646f491a81c300ad032e06f91130196134404582ff0c6a04f434d82bb1e4a48347fb9297004a04260848e26827b037c88980cb045e317c09e40cb871e032c4cb413d89a241bc0c280df222604f41fb422f81be16ac90a924323d9061606f857323d904f606f91130672314206fc08b09a20bfc5468a27045e081c102854d1e2a32a421a8a3b038206f499780b121ce08cc09e817501be009408440df85fe13440458a8d045e081c1028a270a9a3c546548435147606f499790e7038202c4119813d02ea0714014818501be2efa09ed24d207e04f251dc22f05fe3e2c960912c8663199c90e8fa4845f13440458d8d045e3e2c17f912d01b6022c26885c7273e46e47fc813f244908be17f85c70c6a0cc430f86150c3a188411787090446008c8618174944f2a3404584d105fe171c7af8c5f219e289c00b89bf0ab24e1c51d832d273d2a36037809d015242944cb4a2798be0bfc86780551f16036c8964997871e3c541ba84728fbb2c2c3ee91e7144e30643178a8d132e2d1c3fd93b718ba41b4405829d0c022c7489f868e986b0c040949118951b2a343ee8a2718322c2c0fc86a88fbb1f745854b91846a05823eec997168e1f7418082f9054a0bb40948b91189218c43fc879525ba30d42564b918602265c6e98b468fbb1f746bd8b90a45b0f7c2a451cf85fe18c484bc7f90fde19a480481a3212d46160d18324932f265c5854731860a35ea16dc305011641043a387250e62409491682da8e4f18bc39350978e5a0c8a61ac4dd18693be62e4845f239e3fca720c45f071d355e0d68d5698b318c439f47dd96161f745a38997853e30644cb9097186931560fc90b097df07e412447dd986a265c3ee8a27205e306258ec63120ea18147a647dd861a49cc7d88b1d0c16315434c8c350252317433382b31ee604c4624825509ba15dc3ee8bee98ab265c61a8c5525a62c2c3188c5d24e604a481492e51016289c3cb82b3209a312258ecfb1061a413c58e4809860a20223eeca6b02c2316235dc7250f2e3be22f3cee725563902111c6350aae19b431441f38bce016a04dc4db0fba2c2203cc6bb0856019c05a8079013607cc1118f0ea2a718b49e950dd894a13aa0c3c4a7030d3e561c884470a313e268988bee9e6f481c51e4b1d963a4e925dac20b151633aa5d9c1ad09b23e52545ca8b26d207fc51e44b5896a13aa545d36915152ec60d08fe8975f08cc11a929708d23fca5cbc64527d52d3e0db8f8894b31c943c18a5895734ce47ea45718ae22ae258ec2f513c529661588607256d15c65d985711762173c318858f20fd278e1529141228d15c62b88baf216e2ae2356d003230915c62b885850b4a2ed48a98f370b9a28842b8c6490a5e15c452c85c72702154400292168ae3090c55c86311e6e17340fc86ad176a42245a78fb9163a0a942b88b971e1a278c17c87f19e4e3f3478745718c9214bc62f93a306f61fc49a585709e6f437479b8b4f17662ae42e893ff0bde2ed43eb90890f6a47fc5d750dd9e6e2d3c2c2859f176a0b4486e4f3797664ffc5da8f370b2e2ebc8b592109e6f191431985d115720c742f787d70fc21ed43a791ff20822ebc58e92110b4a199c1528f3721323b229ffc59f23e14a360fc8509a51a14248d853fd82864d4a990d321154115ce103820500510afe32382d285130a2415f82b70ae535c633a8d70a7f7165c4eb4b85a7f605da528c7d3036e2e1455681f914a14fee0b980db225d46de1e7932493b327648db81ad170d4f0e33c8675052a402c8568266a6ff16949c0449994d207e456e4045809601148da439f8c6217442a487fb0ff2202c8048693094e49da1c5c4791771044e23c863f09b62c246a681ed1016203440887830f221eb47cb849909fa00d4089838b073d2bde26d8479161207b440588110f061eb457b8f96a4f716849bf4f098d321d7631a8f088eb718c493d46d38bbe399a03ec2630eba1adc03e81fb00610b961728fe6885f1b4c3ad8497085e4f0c8ad53f991d225da84cc0af2131030e02d83d501864d527c1c1771f0605d29fbc1cd015632f21c0c01707014fd62ea8c3ca67b09f4218533b9a0e4cec02d40c780b6031c99e4f098b8a3c22968c64725a14fce33c867703d205d40c783a0a7134e2448453f19d2a10bc74e53ef9bfe37e41d28dfaa7db175447853eb8b4a19729f4cb3f21cd03ce11a80f2a7cf099c7128268a0870bfc2e4808b09a2410a912c5c72369433e7af8029040e3462813c5ab22793fe62e38533040a155a7c2c4d91f0a427279ec66509923ada6abcf3d1aad3e0e0c781cc9edb175431f84d51ed93cf67c1909c90fb4894314439d9f3e3cf494843598c8e1a5432e435790fa0d5c1ce8359097d3c7681391308127024c484446588ca17141ba8ff9039d16de2c690ce8127) (q (ReplayFast.packedGroup 6 0x3a54028808d20aa1adc65991751b5101362a6804d0ee201ec4248e9480f7003430d84bd092e0d1474d404d8ee20134717861b1bd601ec06780d3222a392203dc04d1c5e3a3c3628e6f0132025c7d48e93001a06040158e970c3637ac328854d00f63a34139827103aa3a4475092950c1a2bfc381806b00d213dc6c981ba80f701347178e8f04d63ea4749802b1d2e186c6f5806d00f63a8413b8e91033a1c1c74a8e9b22ea36a48b683ff1d3e32cc650850680f700ac74b800d0856186c6f5839115fe065c27b8e49029e061a026c02b1d2e3ea4749800d009a36a4883861b1bd603440158e97085619441d183bd00f63a5201ac7430da1003674d8e9d001a023c007c00f0069023e74e800d0a9a04ca007c61b1bd60554007408d816a00d68838da8801b0f341e9894b07ae3a4c74c8e951d3e0034724819b274e15342f58e8f09523a82006d3a700563a5c74c80b90c3637ac01a834b08520144033854d01a6053c0078da90bd602347478ea11cde09fc145800d1d221d4c630869d1d1a0744129823a811b15342f58e8f1d4209fc8194079a2b213aa015c02b1b5203fc72c861b1bd60554435800e805700ac74a81791d3500ae07f8e59011e102c74c83f90c3637ac03c8e930ca233cc0be8e4900c6034c0bd814f01fa07dc01581d700de153413580b103423a441398e8f04a6023411d41f78c3637ac07f8e5902fa39240a7817b01a6018c01581d7011e102c74c841107f201e4749806f0ca215346798ca902e20be407e826b01620684748827704e608fc75040fd874a108c1a38051017200d435f8fef1fae1b2c3a98feb01fa0db413181f70cc505f60eb802b033612ec27a402b811e102c74c80791d260e9421180ff1cb202e41fc861b1bd6194474e817d030213e40dd845d029e1df47248feb097a00aa0ebc08f08163a6403c8e93074a108c07f8e5901720fe430d8deb0ca210fc1f48e9d02fa060427c81bb08ba05340a7877b1c9210bc90c8e2e811f03fc72c865103ae3a6405c808f087e3a740be818109f206ec0a68c90811f023c07f8e9b0c36324452182a10a0635ac25d92008543290c648808f01fe186c4d28d6b09960fca047c0ff1cb2075c74c80b90ca2153474e818109f205f40dd814d011d05f674d817d0dfa0a8432880791d261c047f58e9d01fe396474d861b005612f421783458d8238ba150c0791d260e8c1d286ed1d29075e2378e9a81ff1ab474d861b1bd603fc7248153022b319c00740ff80f23a4c74d861b1bd6194407f8e2f01a2075c74e811505423a549f8915b092e1b6c3b288811d1e0e9c8b68e9e85430f6474d41159d3603fc71781d71d3a186c6f580d100f23a4c3288e99022a05f60bc8e94822b0e94211807ba2b6125c36d8765110101e674d861b1bd601ec6d48079001e05543448e5881ff038482e407980f23a6a03dc07b1d363c041e583c51d323a7c220877e80f7103c8a1400f801e015e01f854d00ae00b61e68e9a801f3a64749800f074a0452007ce991d26194c35c86cf0ca2186c6f5802d001e122c03d80fd01fe04564a58e9481ff194c35c87571fd61ad4200806100a20d1c015826306da1a7432181f70b0e0a847a2407b8c3637ac06880d30a85003e32986b90d9e02dc016807b001e03fa03cc40908dd01360be861b1bd603440268155016a00b403386510a9a33cc08a85d30daa3d5427b86b70d9a32cc07e83f907fe3a4c01f83c906fe10e41a28e9d00f21a9a237c4350a9a0f4c237408f811e006c1f844bd892e12f24a5ce9b11cb15341e0805a90d7319c74d47f5a20e1dc61e98e9a8ca31dc474786511cb22734162477f8bd63a823b8c6511cb2064408e80170ee11b7636e81268ca315343288e2f023e3f046f547718a9a014a03dc40100f51946653854d0c36194474d46c18a9a194659c8fc31d2639246f5814f20ca3a7432883a307a60f0474c93f1017213e430a86ad9a0e36a2328c54d00b5186e2a68fc08c2b10043bf86528bd33a6c1e08e948ba7055459881148a9b031474745439c9212f66538e2e88c325ac0d988e6883f323c6468686883714840458f230896150a1fbc5870d590f867d68caf091107762d281dc873f18d42f4438f83f6165c2e942e98d2e16ac3fa42658ee2107c1c742578bbe3ba211ec175044248ea117c80b03464e82111c57b0afe11148494087810e0dec20d41eb84160a5473c41dd8b8a191c3198665066a2f2c297837b27aa18a40a881dd10d50616472894b13c203d455b413d8b8e46ca084c9d92565037e182839e8107149497d405d8c3a471c2e380830aa20dd4883867100ae0174050823d04c9020e33785c7010604242a6825701bd042633886210c3a185430f85c704460dd42da40838c3a471c33880cb0b8e020c1338fd918ee0f82041c66f0b8e153406f861d238e020c02940df8d821072065c63505fe022c06f80cb1f1644b406d810903a63c9490693d7240a1c2405580ad173e09049f4410981963e2c17f912d01b601ac06f808b021238cc8738207040a15cc7f9900b207e2cfc9678fa28213042433580cb1f160bfc89680db00d6022c31a813d0ae60dcc81f8f15221a0ba490e8fe6827b032c7c582ff225a036c03580df1b1a061494b8d010abe0dcc0148235027906166c6827905fe032c89681090cd6037c31a813f097a07aa084c66b0196) (ReplayFast.packedGroup 6 0x2b9c2968fc926e908962cb841a837f17dc61440b7816e020c57e85a10b2e2af45e58afa816f03b42e88075155647c42f78d6716021f5c3ea830123aa1f2478282f7054a0bac11092d71f76105c29640838b1e2aac03a80970c5e02dc65b91c107520c0415280ed010610c205bc80f0d5e2a14076407588462c0403a8aab27624ecc1134075a76628e4076807515fa163c8638c3d0752057c46f407581da28e49d981bf15f610a42d08abd17962b3404b862f20e2113439f87851e5e05bc573807504523dac05b815f049608941d4442981da28e49d981bf15f6108c58085a5063a0a54691907e8847167c211442786e2434a211c4230c99106e20d8acc87f7440484583fb20f9108e31e8ae6883742d404b441790ca14842928afb03ba2bf2114c09713722b9c8178918844f17bc3eb92bd012d01d6099902f012d01ce1ef812b1ef6339c812817f0e521c8c39587b90f2a402437c8f07095e33b40ae86030902120c113822900ea01cc2dd84331fad1046318875e881f0804284440b897229d21f2cc5f219d0f6618b924a8793426480580cd167e42b496743c5a20e016c9929378860707e41818ba287532a6c04b892b25062cca1c9c47924150e466ff86591c290d5e2cd836a86a70ea46ee407780ee283a05bc0b70c290d1e5ce8b1914ae4a3455a434593a226b2187c5d1013504ce1a9830f12360d1c4908913026624441b48391134e247431f85d519261e846c087b30d1e23dc3b98e21068a24321a9c90f122604cc488830f12360da422985951aa643b2187c357061e0d4c1c981331222243c229937304e90d5e1a985ab1b320e42187c3530b42243c2c78391134e2472099c9150c8204cc490830f0c964dcc818413387220f144878133123648dc489413387220f1448784cd122a04cc48e85d507120f241f2835707b219642ef8ef087cb245448b90d71e3a44da1ecc90f122a0d5c48e83890baa177c76943c9922a0f144878133123a0e242c685d50b8a14142ef8ef2878b269c7e38ae1123a135438f891b0b560ef602a8f42872704cc48e4391922a4dcc48c838d8ff6202c81480ec8267243c48a813312224dcc4898d61261104ce29785a5121e24549d1891306c204cc68e89188267245440c81dd122e13744d3890f122a1904489813312224c243c080ed1e0a3c42099c52f0b4a20649d1836103ba04ca1bfc6691e2e1d3c225832503464d521b6c4cd03e90d4e49083478b3e177448a4345860a03b4485832985ee4822187c59d0b16164c487891d1796246a150c0fb0e4d0a2e888899884ff3eac139c87b0aa509c6152911a84d717742b842638c5e1f9a128c225101108fe2988556847b39ec73f41f792ca4d7447a41d7846e4b3a03dd3cd00f5075609f85d125ce280411083db17c23d720e8c2331df107262e884d10b92106a0ddc64108f242fa0cec4db1e91061e194911c8303190426d84790c5e498c9da929d0ebe1f9c803817f01721e4c2138277082e126a0becf33249105ee8838b8482f318d4672414f85ea08cc18782ee82674ab448b411781f6286208ac4d105fe022c11e8e32819f1334918409795b618c407e8b651e4e025c59480fd060a2d9204cc7db0709025e04c8c0b01fa2d9404b80b5860224ea04bc0991816025c53382f7054a18c405a82ea8133025c53382f7054a199c07e90b71812171c04c88b51fb60cd49a9835303e2033c2b9825101d20bc207ed0b7181218c404c913d2112409c2c28c0b174a03f45e280ff88a609d207ec09714ce026485b8c092112302c2ea86ab16523cf40658bff13f604ac7ee8bf481a7360c99d40cf96ca026406786450c66025c53388b501a616142cb85a118122e942e38205040e35f42978bcb15b605445fa8bc50c622ffc3738c0c81a7033c56d80990c8a18cc04b8a67116a3ee485b8b2918120a942d28205040e14bc0a884eb17e63b1a067c0cf181602642ea869716ca163c04b8a671276191c180830516520a94218904f0bbe463432a8ec8819f302c0678b6501a6413c7da92cf1aee2ca2069cadb16ca302c04c86471f7224ec5948301228d03461688342819f302c04c86ab05a22ca419d830115b6356c39e40b5981a020e1108082812f025c04cd0ab181d025e606809916ca1aac04b8b288133303404b824324aa27ec4b581ab064a1d1c3fd863115b5025e9468ada811f0c142e88641185102360fd8a3480f724140fc891a809b013414a82d31d623ab41eb85b2809b167c1058a8b052a0b4c738402da0023df2015c6830cea438c8b8400f814209fc9cc400d9d3623940068e59199e3a540068e590a9a38bc00784971d3a3a6c0e4814d1a0e04546d4400f9d2a00ac74b834b085238bc0168393001e156c2ef400f9d2a00ac74b834b085238bc007802d0726013436a90af21c20f9202bc2e722c50136717861b1bd6194408b402d8c3637ac32887611eaa045a007c02b1d2e003c74c802d1d260ffc047402d801e3a641fc800d1cb23a6c1e28b44801f00ac74b83fb00ae3a4a006c00d009a003a006c5e9074600340168e92801b00ac74b834b001a013474c84f9017210ac1fd845d0efa01ec7f5838c809b3a6c1e986510c3637ac0158e97001a06047d48e93009a13dc046808f8fea36a2046c3ff0dfd013674d804d00563a5c30d8deb001a10ac0c080670a9a11ac23983f9086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469c35583a88ba7174c35586970c66177443a885900c60184794885324b620c22eec6970c6617a42ee80748bd3018c0328cee8bbb4624430925b00a220ba2e9c06700ca21b446d85d3110a469c46b87348ba716cc15988448b6b019c03080651a4e33322d9c86d117a018c0308f288b3b1aac418459b841637a22c9c2b5216224cc07c8b2e8b1704cc81284748b07022c6f68ca8819b033423585c91bd9160682f82688ad300a415593828aa7397c732853d1cad150e03a813311be06b44d645378cd23d34396829f056a07e4522451186ee057a284d0fd03f6266a27fcc8119061a1a238c58f0b2e263a1e1c3c322d511863e9807b035a17821dec4cd077a17141e2444f984611d2221c1071a0e31e45c2443783f207fc515909114d10b060fd8ace811b0b040468ae8858307fc16043e79ffe1a040694375a21632b21a5c5810bdd044e26d85d509724f6c22a929b02250b060fc8a70836306c446e88f90366240a0d8c9a3149e26720d2c4611271067e1b387ec833719a43fb872d272501e607c872680a3136c03c931100f20fe422a809b0bb6176427b864109b60dd416084eb0f8a129421b81ad0362069402884f30336067c65c85691935014621f84431a963504033805106960f9a21bc4f7058201e41fc87c508aa05340ca8cd0858301e41fc84550136176c2ec85d509ee190426d83751aaa11ac1d182c119a613fc23887a9086e10d43cb8d451a9e4ccc1a5902126bd0b0627b846b074606c40d2844f086e10d46a28d4f0696019c160444fa036347a1bac5d10fce0dd43e28e2b1ab10dd66af91d71aa901e603c862d09b619043f385d104c742dc076407980f2098c6098479230e03b2131c4db0c8217448a987e680f3142429d85c50a220e8c1ba8bcb0a6e16ac2ef89f50c46098c22785d5252220443d68f9f022625c42ea84c909b613dc95f80792789113e26485ab13ea14743118bcb0bbe0dd42e284db0c8213dc2278b09101620443d68f9f132a43cc3fd807987b6357c3a48078889f2f2c2e88f3f0a85098e28885370a122f2c26d8641089e098c0958fd11fba0c142e88543a04e2e3a131cc4718061744131444f89ee13ac28485111796177c26d844e8a6f14242888bcb074614ec2a187dd0baa044c5e585430fba4a4440887ad1f3e25ca288c5090a86136c288845909720c3c27d87a90e4a14dc2e280ed26561cf40f89353182d14de39280ed2656306a288c511060a150c26d86410a6e202c346902916a62f0c8448bc08a6f4b1c07381ad033b06740764511a04620443d68f9f082a116407345098a223cfc28445118aa6144429b858309b6164c0d68d130b162fa22c9c9630b1716a489e45838b063f545ad92f10f523e7c49b45839016204c978874f1e422d6a288c511156a153685b8ba68a23136c22c84fb0f521c94978938f159d14262a9814d0a2214245a58459061e2d72284c5090c8a169427b8697251d14462a985110a9a4af43d48f9f103d14462c1902310221eb42884583860a409c5aa45538a8622b45e6854da57a1ea47cf81808a8718ac2ee45378746175494d929110221eb408985119f3e2562284c5090a222e6c948880b0e4a2ad49958b948a23142426d8459097213ec3d4872515a24cac5e4450993e212e44ef45078ba2314a282c6451741140e24e86950b56196c15f8f3888eb24c49b9847517a912ee85b813288eb249c49484bb075211d41b0928a88eb161427a84751b32039a23ac9290b2e24b449384f50b1a0e2c4978475124912ee25d893089eb24c49ff8932897704cc31885d10d6624a21a7c35701cf25542e8834f0976039c47d8585227a24d4099863103f24a347938f0f12461cfc1808221054a3de417582b505f20612073c4bb01ce04cc89e8585258e2f42073c0e709ea2e9a073c0e70b0a12ec2d289530b9e0d3e2f787d7258e04ca073c0e712a6163c2e785ef0fae1ed409991ff027a2e9a073c93501ce17342818935026618c425d848103e2171c29782731ebe039c2e6881d1f72248c9658571020a4f1c4a640e789761914319881d0ba214142bd91fd070e1a7c27a8ba70b8e3d7c240833504e607c4099834f00523ee40738923054a446417b917905723aca27ac5d109e914162e8852f0a072e9c27ad30d097b07fc09944bb92ae09ae2cf826a877b16ac1de8fc6897311649ee44af826601ec8584447888e01e20f4c67527ce07a2254c1b71571122e2d0927e88df1844237408789a2021a198c6650661120e07b8d568873185c21c42158a6e0852240c52f26fd0b960c1936483330664172401d803a1442239c68313d50f3e1e785b488df187c2c144398c1e3b3a219d38b23b510be15b9140885703d497144298b4a4bda211c2f90cce3cc41cf8ba688370be4175441781f61aa439381f106c24dc2114c6310e7e1c9c7bc836125f20ad2113c6310e7e08960fc91f8816f402c82440838a4a428a03ac0ed00ea2bec2cb85d10fb601d466d8afa80eb01d4041908908462c02041c07515fa173c2c7808316020b442ef8d3117a9020e57e858f0c76193203ac07515f603b405b822480eb02dc076822901062bf403a88650a5e4ffc58085a5082e403c48f8226882f020c57e80ed27fe2c042d286450a5e174405b8acd10ca2af4996846b0b423afc77d900b2132003c2f2422781da02dc5668af107be) (ReplayFast.packedGroup 6 0xb74060c3050e5d02be02383a910960184032847510b206dc0fc871d06490126023884d10e2018c032804880af17042fc866880933e0442d4047815e030402b856f00c2019c0328db1008e01246e191730bad0126033805700c203040668dd1009212da066c0c100c2019c02b80470ade1ff46e180af04822ac46c880491b9a09e424b8dc71b9632946e28149019a45f42e38334829301840338065045636c2066c06100ce01946d885671b9e14f46d382391b7502be12080470182015c2b7806700c201946d880af015a32fa02bc0470482015c05780ad08820c6c066814880af012402382410182015c0a48ac30332018403287fd1b5a0934873900b03d10936032806115862ac46c58db50a26116c24b827883d33e8c01280db197a3e2c1f74199815649320a4c0c1158601840328c6d008e090431981492096066487386472795052603080c100ca36dc0248db50d1636b202bc04704820a1402b8d05019b052402480c100c601846ce8d9f0d16365a02bc04704824872024c24109d5011e12080c1049a011c17f805709a202b409b88f302e9011e0608241049a0bfc02b84d107fa018c0308065008e3654899817525261c1496591132451011e1268633057603040308065008e0b9c6d586571b65011e1bb813b018209041268057019613441fe804701424d047199345041a45842c1404782760304120824d05fe18cc15d83fd008e32a47f991d1009207a2023c05f02763be402b84d1081210d475c80cd1b1a011c914870f2595015e1fe805f00ce018403290b91b6215bc11a8233026e015c80e8e411b86374427784b6849b0904126835f07ea0d74965424d81820184126824105fe019c0328db10ade0b9c6e18331222605dc6d084f1096a3732278c06300ce0184032868b1ba210ec6e484f9118e46bc467433181820184033856f00ca36c41738dc3026e0904278424d84820304033806100ca09346d8856f05ce04dc6e1833109e3018403380651b62424c2788dd1096f1a2c6e6433181463f02126c24124720fd2120c0c105fe132c120813f02e6444c02f813f0ade0cc402f8d47027e15bc429923926160932198c4cb05fe04fc0b983fd07d20ce4126c4cb05fe04fc0b98d4718a21304656862704d2354488b42418482032c8a9919900c6019443f8cef01d9090626580c105fe018c03080650b6616741268d95261e365c12085c2849b16cc126859c84f32244182887684a71e74316875e83fb21c48d3885a8183030404581fd118e14a426e88c083fb019c13c88a5202622a2060c1fd0116132c19880c109960214045806300ce019425b85b304a618347298e4b1ca20a0c682923f015a30ba306c06300ca115443982dd0e72204c7ea88a284a7022c12984550b870c14439425380c6019472582531c9903060608e11243d16ce031806510e233bc42d44b78996017c48f93470ad212149654331899607f4042808b066216cc68d9347096e4b2a2d9c8950b3b018c03380650b390cc644a805f00c6019c65a84c50986121c24284d50ad238fc1d441fd80c6019c0328331027e07f444a859d919e0ea469d908105b907f609f808b048207f2294c063114e233c2bb88c68663018c19888cf118e17447ee88c08663022c0fe827980ce018466685b50eea1e548d2424d83fa04fc120c06300ce01840328ccd0eea40242da887f05ba22620fec06300ce019444488a91a76404c3e888a50e7204fc16e887280070cc400182ff04f1052690e92411f45000e033806100ca199c3328149000631b41268c728007052438486650cce022c35181fd00ae090400180af07e507f60a48fbd00ce019464a8d090f8e07f468743318d2a019c03080650662052480f8c6d1a121a8c38581fd21ed0cc619888470ada217a198c27905f214a417c83308a5314a4423856d8c5e4682294c06700c2019429480f90c2a212c125871b0ee634ec43f452980c2019440b881b234e1cd40b7824a8663018c03288511f0221d2126d241066104c62e1824d0261051e0a38148849b093442f88230a5220dc07a86150c3514a67c8849d096509367c8849d049a14a4259882e8a533e4424e824d0a5212cc40a45299f22127412680f90c2a1674259c2fd038a133c0bd427990a64302126c24d0dea3de43c2827901f6451213cc13321aa2182126c06300c233d40ae824781ee04ca098c1310b662112098c8db10da04c412388d519c21f4439c91a7061a2212123c2470b861a64031806700ca48348d788cc848f215c46d886d00c201940fc82470e360932123c06700ca462a098c86d0b86133c032860d110a199c098817911aa165c0ff93cf11b504c630688850b8604c40e2869900c6019c030806510ae07e4123856d0e36181c14e87950a524cdc13c88cd18ca18dc259460da34e1cd42eec7b900ca019c69d88da8ba732ec45e45c38ba617742e188290bba174c2e188cd10da22f407c8d108b8718442e1885f0c1a1e7c39c91a70c371aac43a45c390a6018c0338065197647bc3cd83610f72186c0768ce110ce170c19a88b88c37019c0318cbb0f3e1ce43cd87770f321e1468886970c66018497f80fb234e206c40a82bb199a207a308c611117d185639991a68c23209443188b3224a1aac43c460d80c6019c65d8eff116117762e988d1118e230423e806300ce12c403a879f0e72)) (q (ReplayFast.packedGroup 6 0x4e601a894705fa133c0e2817102524c7c038813112ca26648958987051625cc1b48a25257504c608a8035128e26640998131027224240a3899302c205220a3c035128e045409882fd0d3218d41cf85c51dfa18744c38557260625ca09cc1c505fa133434c8d8d0b923c2c0458b051f160a3c92c8139237104c62668115006a251c34c81331e66051c27a866705ea3c244c9815503ea041c0984155828e13d43338035128e0bd4784813311ea4e243548972828f3ccc9138132826307fc63e4115806a251c0aa813101d60454799808b263d04560f88133028e1ef4396806302623ccc0a387b30f2a259409880eb02aa00d44a38999099e07146b5912b025204520a3c147132626640f889651b4625ca0aac147041505262078474828f051c7bc8100828f07c40998063026218d401a8947028e152c2a785471f62077c10441478cce00d44a38f731e6504c60f8813323f2040208ac987211a25f2080cc590265018e39e8474806b00d425d8992806b04cc318803500c61cfc7bc81010b1604cc01a8063133204047a68601053a181431887410f721fec40592d7227e3cd2080c0cb1e65018e01a85c71332018c099863110562594145873f0ff219a43fd8f790ee61d3c3eb90e90fba0c7c93d830112ae42a486981f1040a164c3ad936b1e6500d64cc8133121200d49468474806b2424099831d0c6200d433492df0eb63c3c3a787210e5a0c041108325049e0abc0aa88f5053a106a066d3b70c0e461a033c0eb0229018e099863100ce264c03188f5133225cc79986a90e4e1d0429e912280c7019c4c9806309ea25f4320899905f207543dc880f1a2e3cd2033c06700c613d409980898c624bcc6e9406780c613d403382f702660c7431887f913323c143b986690e9e0a9467f87dd0c920b4c18f83010af9019e47a81330c622424033896503f23c32033c0670fae04cc47a8973082e161497685ee80cf4af44b94065845e0a8a031c73102650186317866880bf163c5c640478f121392003d19b1e5e350c35792f4800703b456a89c115f22a7c9278a3c800342ac00080070262000400186f50f0a216c44591d9112100060008047108e011c001800100c6018440b81ab01ea05240ab404780060184032824b02de1d2c19281ab234604ca01ac1f90265000e0008003105a15b441b4007800604c40318061106600d442d400180be00040448007012e231c031806700c232ec3cf86fb19ea01d2000c00700c6019c03280cd0f9e1e740808001235e001c033806522ae2322000c0070112011c34a80cd0f9e1e7408087790fa21ce437d87b90006051c098806300ca056c44982dd000221e445282f70eb9056e06687cf0f3a1dcc0318067096217ec3fc40cd800e019c03280cd1a76040603180671196330c46140cd8f2a46540cc88ba8113000c033806501121e6c3dc8d3b1081022600380031076018c0338cc31071017e00180891082000c003805f10750226003806300ce022466586f10df61e5468a919710c50226003813100c6019c030885b112634543cf86fb0069017e033901280af18b4334403599ea222a005c4c72461001e003800b00ce019469d87d10e72000c031805705ba00d44184057826207f201ac06700ca34ec3e887390df6018c03082dd10b211d40d580cc801704c4003800300c60184032884110fe226416e87370df2234c0764007808e000c0a382f700be022402b8007119e131c4299230800f0bdc0238003028e019c0328d3b0ba21f443e787b90f921bec3bc87d70456000441e8695098e42cc7fd883e8003002c003800100c6019c0308065080e3cbc202838522ae05740ad845303560dbc01a810084570bdc0238003028e018c0308835114e131c918881f03564624066c0f502ad015e06685b500ae20d2066c841196222a202bc06700ca332c37b86fb0f72015a044c05f05ee04c444c88890262000c023814700ce01840328d3b0ba216d43e788950ef21a542638405080e42cc448844b08a6227c44b86410a2a14849f2405f8262019c032805f113234ec3dc838510b5017e02384c90006051c17b85c92462017c31184850456019c0328d3b0ee615248ab87f9060218bc94291c7116d017e17b805f0bfa17dc02384c90006051c2e4923100ce019469f808880bf017c26a80470992000c0a382f70b9248c4001806700ca08ac7f28d3a80bf011c2648003028e0bdc2e49231097e033402f822b9082233c0d98ccb02931be43a68324819b1324001814705ee011c2e4923100ca17dc2fe80890ba241d2044c0031082233c69a8cca80bf0fac264806700ca34ec8e685d10f921dcc18087d7250a1724044805f083a0dec8a987f880bf112c2f8404791b6019c032919d0c6221b2001c04702de000c79788bc808f000c0238cfd10ad011e001806300c201940238149027e236c02f8d950ade1da42e88d9e80bf000c0238149019a0534078805f010a01fc68d84e709d207a60588233259d052600188cd029217743cd40478006011c44241998c5e1fe20a4c00300c6019c2e940cd800621b446880cd119a18c478d8063209a2312066c00300ce019446d80cd0e8e1f2469d40cd8006011c4428dd3060204c444d88d11f0e20a2023c0030bd221b2001c1310006011a057c64713c5012607c8096808f0124023815e809301240318065015e) (ReplayFast.packedGroup 6 0x3ec41108bee86bf10fc19c42db85fe0b6a0abc1571b71020617e81c11eea0204881916685e70bf484d9362830304cc4d880f7158d03f607e9125075101162988f5f0b8e15cc01480450ab1049609287dd19aa2baa092c12503020bcc0f88aeb05ce2dd48588b3505ee35ec18080ae824b060417981f115d60b9c5ba90b1166a0bdc6bd83010c8e4634152812485e72fe4575818105e630b42e3835f0ab20d8403c897a86bf2bac318835f17a60bcc61685850b5632ac2b8435f95d60bcc61681810196282c0668bf885e742dc575418195d606046168a731c8606042cb8c2c830329cc0c08a7305ce2dd44bd82f3184e2fe4317920e85e72bac0fc864705e615c4198c5ab26850bce2d0821f0e261f842f785d1186506060c087dc85cf0b9c575897b17f203e47a642e795d60ae414f86ab16690ae685587dc8303060457541fb87b616fa0a8c2a502a20bdc89387fb0c622b7c02f80ec82a31e5c15293ab0cce171c31a86490a5e03cc7ed90ab258e2b8c56385a504e634f40a88ad7134e04e407690bb012d0526179814785ce2da40a48aa503f62f2c0a341fb96aa0b9c5b48149134e025c22a82b8829307ec1738b69029214bc2e3828485732dac1878b6083f70ae45b38a490b2e07ec55290030e1a087a15cc2b905e742ac5b642b994922a9419882e716d21694446829501c60b9c5b48eb1000616845a640e38a5e0a9433385a50c6a192415c93190af6111463d80e327090ae629792cb054a199c31a864905720bcc94380e90d064ff419a433198aa2c42173cf0327c10b7e17c923080e701cc18542dd9e9a181c35e428b8a4a3112071c57b20e6038a079c20501e50176266805d02f10a166c193250aad08b615293ab250a009c0a8407383b201ca0c0c59f03f21032081c635020500060008180842b00044024189800206220f1c001045903760009312812b00049b7407380021b1a009c0010025000e00180050b4e14bc03985510cda4d6400186350c92447c2bd839718f643fc0f14073800619248df4003a67e0ee40008285274e4cfc854866d06e218d42978d7323a611b434185a7270209042cf8bcb0c92085498c90e502a21cec07480dd08e64f2c96a809500060a2c42a8a61151e26a479b8a7f00e62912145cf3303f2379a142c5a7179614bc31a86491a5e42ac142821526320a2c120933f215235cc9c083710d061cec9d390e508da474c07480dd08e6121c96a8e05012a4f2c0018ea7240d0a2e29785a7050a001498c42858782169c77042798ba22a3a133c62d221d085e3249319042e15e2049c4550125093679583652791092e31885a108b23c5a122c1f9129d09065cb867526a508e61c48b6e845f1964061868501a508ae6558bda841306ac50241f7987e4a245c141999882269c61c415da35a05720b8c2f92181056e07c8a5882af3a8c1228e70806344f417d803124f200bc34c84a31d5900c6683913d05f6056c14881570d42014c00c801b007605c434085c902ee42ac799817d1c0a379c6fc80311ee207fc9338bed07fe37f20b8cd0702b60a44029803b02ae44f40cc8c6703ee38040b88ee083fb167c98241f7a27a07520cccd0702b60a44029803b00321a840ab913d006206640ead0ab006906ee85b90fc806338146f38df9001237fc9b3821b0a7a156c00680311bf649142f58e068333341c17d826702b60a4402980190d42055c0cc8d7126da0cf20ccd13d215606647408dc115aa07fc5f64199a27a05c68558f7101f24c120adc2fb02b5057668382fb277a360c0add17104d1055e148802f0d4244820aaceb30bd63aaa0a4caa5028f42dc5b3413982722d8c0a3809712d22fcc9df4139a04e04e20a3c647268616ac09cc11515b104c60db8096822b42dc60041018ba228a205ec455061d00d69768035131a04cc31886b312f9024e96387d70be100d60988139017a0a2c01a81f71e66041c049817d014602fc1f98df0806b000405e89870262259409c88f5022a266401a89470266209c4b98f33028e264c2e3807309ea04047bc878505624c7414e8361061a49cc7d8855720c6413c90c91e0828f25cc09c813112ca23d44cc813303fe0fb205ec4c70cca04cc4cc8035128e1a64318873f0ea202f417d90b323fe264a05ec131027207dc0a48129028e02f40be4149827204c40fb88f502663ca44b94147933217442638131026600d44a386990c6225f432087e709aa4c9c2618f190a3104e60988035128e1a6426781c50272051c906891f121204cc01a894705fa26644b989f300c204a409f873905be11d20a3c1390262259408a8999006a251c0998987051625cc0a381490fba4cfc83180e712120d8c22981f91ce631d47424149838a133c17e90e90f961f3c3c2879d26b5051e4c3897302620a2c01a8947038a133c17e896513320d840a3852309aa4abc84f414786c2039c7b48b8913e634943ba4139827203ac4c98035128e0714267813112ca26644b98369028e01c49b181290292261c98e8f7f2575052601a8947038a133c0a3807126c6264c098896512e60da409c80eb133214840998631027e11d414f81bb12f9051e09c813124720e0c4c9896512e60da407581150266051c48f8c7103fe36920a3c965130e0a2c87a931c827326644c985210262259409c897306d211d44b98133053e25f423c86410c11))) (q (q (ReplayFast.packedGroup 6 0x3e02590ab001e19f431a867f0c6619ec03683d3079a0f5c6838269083a06145458c6b04a101b6855800f0c6a19fc319867b19d22a2c6838268809746b4855800f0cfa18d433f86330cf6360c883817b04d23ccc083804a80d3025c4768074803f42ac54540158ba2306a007d3bd001e0054036801f00d240e482b40b3a1620ea2007c0b3001e45b407383331a55039e31982d31a5502ce33e867f0166341c5c240b3801e041c31980ad018a40ec64440ada1563cca007d0ab0c16184c07380ab015a402c0078333065608c4164400f81ce046c062800f0cfa19fc22186350c664c1401a8f7101f219f433f8c890f7e014c3508c67170a128c0be80b3190a321c2008250823718cc01a867d0cfe19cc33d8cd7047a327c0cb811b13e6041c799841e81cf18cc062863503c22a2c0ee80b1053209fc07380c50cfa19cc3198397254610ec7ca8bfa84ff18cc01a867d0c6a182c309867f0ce619ec199832b1a5a3dc498280f909fe418416441e18c6600d4062867d0c6a19fc339867b04fe077414c8289066634b466e8f71260a442c0f0428984fe0a240eec63304f60a3c16981dc8513031405888010cfa18d4339863319d633a49b384a3072e3e54951427f818a003a135c5d11691003e31a860f0c1618cc84381db052e0614007936684a318d4319835481cf4d9c073423d8cfa19fc339867b023e330420f41e1995a03e427f41dd8c16184c83541858c6a18cc5da40e78c66177c8368d6280972a2c63e404781ee495a005c04b008e12cc00581dd01ce15c411e8185204a1cac3c481e1175243544f241e1808e09ac8448ba7216e002a0eec26b008e1aac0ee818501ce15c4005823d163e270c58d90d50f1607848aa41dd809612cc023c0e70ae209fc12881dd0016011c0f09014808f012c023826b13c2038c58d427f83ba09fc00581e11f7109fe00581dd01ce078439e872b0f1215c488e8b4c84a3002c0ee81e104a20ad407a80e684a33de462c800a83c3011c13581f103fe4d4c5d341dd84d6012c11e804716a207741828b1f01ce038c4f281ab1842002a071c4cf01c5077611e8b511752002c025804704d6039c0ee89e5099e038c58f91250ae1077600586311ad9002e55b800b154209ac11e8ac121122e9c2b8847903ba011c95883c51569077602584cd03b9002e55b804b01ce002c26789af205e15c20eed2b11569002e2b88ab701ce002c4d790d5220a3fb2005c26b009615c4320831d047a2b04322885d008e18cc0718a912642151461484d509ba173455d86650016314417f8a2f03ba4d4c2d2852f066a09cc0f081430f6d077655f825101d9012e0ee8ba7009642dc03a404b83ba2e9c0258faf008e09ac2a68ab71576136413f8aa10d5644f4548837b07c604ac27189ae84ff13645d392f10f523e341fd41dd809608f40ee8ac117522edc07392ff0f1210420eec26b008e360c9a9404b87da0a24149826b00960b4402384cb24360ee419a93530b4a14bc0ee827e877309ac5d3820b1f8a0a5450e8ba71f8a165c0f54289852609ac02582d10cca3ebc023863307da0bfc77e865505122e9c1dc826b0096199414983ed0c66011c17f8efd0caa1534144c26b008e18cc19a852f019609cc83b8d3d24220a2498c43ed852609ac023818507da42dc5d3935303e21d6a1f6c29304d6012c1688faf00ea21744d78aa107de3e845d381dd15690a4e135804b01ce0b4411e8bbb15822ea45a881b702b644e2025c26b0526011c1f6833526a616942978b97009619dc90d81dd256a41dc7b48d3d1aca4844223843287db08f45dd8ac117520fb407c83fb800215c21f6c23d05ba2b02149c3ed05262e9c85b83ef80ea2a840d9834685270fb45d3826b0d5642dc03a829315210fb65d38faf008e09ac31990b7135e0ee434b925a87732a849dc8a911ba60c04975437b86fa0934235837b19b10d1e19292f10e8d0b7e7f6815b0e8d0a4e028857082e3199c0b8815e847b3ebc9f040e38cce0b7a032c5d50c7e0192023c0e3008e08f455082930cea09ac31985c5084603b45d389af0ba2165c61e8341835604ca071c23d156a038c2e380ed174e40ac2e885970191038e14982a5047a2174341867504d603b42e585d100be038c560425184a22a42149c23d008e2a8454880ed011e15c211ed0b7174e011c11e8b53110e1a0c33a866d0d0242cc523826b0ba24a3458782a500be038c5a8423d8d021a0c135866d216e2e9c33a90b30b8a18c43a086690ff61ee43a7880b27720c9418f81a306020a4c9f0823d173622741a380e381c62e5a149c26b0c8e1a0c33a866d0d0242cc4278a5d147e0a9496c8cff01c6296a11ec6310d061a0439f8f790e8205bc0fc8ba317de0914127875b053a088403880eb05d605dc4e14065860a019465b40c98a420fea023c0c90b8e2e9c13585c9227a1614355857101ce08f4290829323fe361c3dd8b1b008e2c62149cab51c522ada11ec0ed164244945d540c984d644f42c282d10cea03245cb8bc10bbe34c483f40c984d644f42c282d11f221a0c33a8ba704163f142b8829306760cf40ed80c90682290411e8e8285270c0434086750c8240140768a5d20061f5c4058e710bea1a4481182930896135428c8bbc86f749bc03a426b84d60dea1c1c5d106ed0dee5628bad0ae24a0c01a43778f96203494092e686df) (ReplayFast.packedGroup 6 0x1614115800a8057003c03681c701fa044401c913d0b0a0b4434b83150d560bf4005802b0216051c1a1825d06f64a6408a414781fa46b201cc03900b1042e00782d10d2e0c548d690428057082c51b802b0222071c168806d0d2e0c54355810b1c46432405f91768217071c08882d101fa002c2358b231cf900ae07e8a37038e04441688cdf0d5601b434b831505fa1344040810b235a00aa088c18502222dfc07e8aa90016071c2c8893d02f62dec0a3845902b61d9c11c83ae82f7071c07e869500da133c0de4111830a04445be80fd0a5e01b414291ad0d0205ea09cc2ff07cd044607e81851552002c0e3893d03fe067c0a340fd838e03f481381c7030a2dbc0a3811116f604e457b893c827306142e88b808223071c0c580fd838e03f424e8f91030a2dbc12881c7093a3e440c28aa9134e2dfc28f864100da07fc2c485d50e3e36048508759149a1ecc3a8849505fe3ecc0f040fd84a203f40ef813281fb03f485b852c81fb06140e380fd16de0b440f7871f05cd03f60c281c701fa2dec55481470c822bdc88e818701f244943c181111e761ea413b84fd269e0c2c0da81d9031103f60e386ab05a207bc09c827115ee03f403a427184e244942ea8af484e3175459e4251830a071c5be8c1f1302300457991250d562cea0c2c251030a0a241388af30526071c1958af50b4a14bc2148ed126b20f82128c361030a0a241388af3038e191c56c85d1052e002c198813304a201d214bc289030a17441388af3052e2bd429781c715b216842f787d70fc21e0c3a79041153245949654297830a0a241388af3038e191c2c785cf0bde1f643ea87af1e0a0a5c2d18ae48657163c2e785ef0fc21d3c0c2806d20822a6417c805e852f071c005833127c50a4e0c282a515322b64147c62f27710a260c280ec84ff12749684271a62a06149d9425195ee2b92125c59703ba43b211ec58d001508261ab800a830b42dc0c2417b8d0605ea0decec300b646b436141858c62071c3238185037a0824198800b047a168465583bd14bd08f603681c7037a0824267864706620bfc7ff4209983e26049418c00837b0614104824b037a25fc04b9283183906f611e800b00da032c5cc8631037908f6128823d12d109460e3806d019618c40db8139169e3fc45e7424b94f224045328b4f14dd082661c86310ff23c146219029183d0616104818500da07e47dc8b3b04630be410fc2a503ed06160c2821f001608c429781c7027208a407c897f047b00044ba42318c6219a43a793e1187649b44c1421f8b4218c4979818504860c7403682951d6a0c140af8230830b090c0e385850b561694005821f030a0c14118c24b0751087e9508d6708b2175461d420984860c7410482950462161431881f9043e1fec3864231838e191c198800b03f216846c18e788413071c121831d052a0824005849d041607e473b42098486071c10581f90b4242f20fbc1f90c621fc20f0cb7d17022c542e882a506ed071e8558c6f15f106f62d08f1683330be40de922a830b057c036414588a6002a036c06d11d625a47df93b512e9039e1b3800a80db42ac0738145038e01b40f08aa880db066429d806d038e06ac0c2800b03ee05144d38647268628dc2c283250e8e1ed43928541272635e20ccc06d038e06ac0a2800b03ee13dc6cc85850b564fd40cc41c7830a05144d0806d001607dc4d38a13136e17541fb8a11031716ac6cc418580da002c0fb8145134e039c281818514222754509862d0c7e17540c589c9060a201a0c5c145030a039c0fb806d0016269c50985031422161c34a811b13da4bf44fc418581ce07dc036800b134e12740c28aa915ea06ac31f85d505b20a8c1808a9905ee191c968842f04e1061607381f700da002c0c5850301ea18c40f081ab23d6061459d418b83ee01b40058647268616141b5418583561fbc61a8dd6828b039c5c18a1703561a94529406d80da05148558af8828b05147df806d01ce06145c18c07035608f20c2c14501ce342c3f587f30e9e4af47f68148828b01b44db8a17030a193c4fc406d80da041c0c581f70d2a0e8c063d10700b2016c8d680c71b36005c04f8144831708c40fb869501ce06140e3820900da06ac0a3818b256e44943c58b150e5a0ad40fc848b149a046c5ac406d84624c044fc806d142209445dc89ec84a30ef40fb420981ce08245b7423d82b61b720e3c0e7020e08c40c281c70cb20e8c8d68ec322d6378c1a98dde838f0e8c6ed81c7069a1a247ef916927dd08c657280e7155226dc0d58ad904623f8486a42319f7e049a0fbc1f7136e23ac7fa89f883ef42ac07381f700ea2aa4944862f15b107de073863103ee18c40f09289019a025a0f0c0e7019a051a08dc00f06d9039e08d86a521de039a0eec1ff1b1d046e08d810703ba44f41688f91094216ac27581df030a380c85b917c83bf42dc4c041dd82361aac4db8a9900ea0144572411b9c42002c355913d05a2046c099847512d225d44758575071631544c0895d00ba240208dc1070f9a046a0c2c0f501f227e208dc3c3236e0f549f740e795f2039c5a0829f142e4edc60340e782360c346258af9142e0a9421882210ba2039c58e411b94fe1a9439f8f7915f24f848d887dd1a722d02073c0fb180d01b60ff819e809707240b0400f8c6a19fc33d800f007a082c64c81df2635)) (q (ReplayFast.packedGroup 6 0xd6a008c357002218bc007835b017202540af93b90449025604a80ec81731294202800f06b603b41f1812901720c041829119044902e60078d7b06b50256007835b00220d541b6807983663082008c0ed06ae18bc03c82390cd21cb4909800f06b60d5c317807904721fec4058095060a089415287f90f2a1f5c3a384f706660c940088417044d00461838309060211ec0a6933502520f8c65d84df0d16004204ac00f06b610bc1ab407981e2089415282f706ae18bc076826f0f2a0c7426e92511a6e4eba008c5f1012a02e40088215084201e2078c3570c5e003c1ad830502560db407884cf0ff219a487890090e5a068c19180ec82570d5c007835b060a04ac11a80ec885f18bc7934289a1560a2200ad0ab002909de855827684d742ac135442ba1564da2080d0ab020110a6855853680ef42ac03b4423a1563cda20fd0ab1f11107685585b8883742ac9034417a1564e42207d0ab260d1036855894881e342ac078440ba15641b2204d0ab1465101e855919e880b42ac8f44401a156316a1ffd0ab25b50ff685588ae87f742ac43743f7a156210a1f7d0ab17f90fb68558b3687cf42ac61543e1a1562bba1ead0ab162d0f4e8558bcc877342ac5304397a1562b521c5d0ab17ad0e168558b5e86f742ac5f34377a15622aa1b9d0ab143d0db68558a2886d742ac5594367a1562a7a1b1d0ab15c50d6e8558b9286af42ac60d4355a156315a199d0ab11b10c768558c3685cf42ac53642b3a1562a1a149d0ab14a908e68558a8e844b42ac5a4420fa1562c920f3d0ab148906d68558b2e834f42ac441417da15627720acd0ab139d040e8558a76810342ac51e4073a1562702033d0ab141d00d68558a02801f42ac60d90ab006a2d240078a290c5e1cfc7bc82e6801f03b4855800f044a0a1c62b91e9006a2d24318873f0cd23de439c806726222fc201ad0ab01da18c4333800f005608947d89273061a04a401a8073145203d40408c570d3209745f88103034644a40f387f91e9a05f43ca8607183612c41ff82a0820742ac0769273025200d40398a2901ea4b840ac408181ea2eca039d0ab006a49cc09482d5050e315c855800f00560c7446c8c37052643ac7ee81b5034e17642ed8072801f03b48558333067e0acc855822505f6171c107833f0cca020429780ed1f6249cc1868649001e08e40819391040e35cc929849f1c350206855822505f6171c1078c5701022fc422a87dd20da163c2f686af070a03b2040d0ab044a03b40658a290b8e42ac11282fb041e315c19f9273025200d4855814d08561bcc0408c3686a71cfc3fc8f792012019a19fd0ab18362d2401a80ed04c703e49134225a15603b4547822518aa2d22112d0ab044a315c17a8667151e03b431881f904c63c245f88f0d0c7228a2199d0b704ed0cbe855816114d609da112d0ab24e604a427b815f14522a3c01a80ed01ea10ac11286f484c742ac131827686573e6c0584279a15609e211fc5c506e608fa18acc5100550c4e33382a501fd0c2e2008008860749f450442f38ba20f7c78386030b750b9e99580ec80870be40218802857b01d47ea8ac88577134409d813f23710a5e1b1800a825b19b414b8b0505fa199c683812d23690a5e017866f0cca19ac33382fd00aa0cfc68382f285273f4461b4289965e489c57142879a0e4964897931e850b42ac13b81ff273509de6188035160e4a0c60a4271a25600aa137c6310ff108d607d8ce68427171c17b82a5040a08d48e28fb104250746268808b0332199c12e82f705d614440e8425d8b9213340a3423b8aca15ac07f422d8142006411d41898e2a3bbc0c442298b920f120c6c6812651037655380dd216e2dca06ec25d031a2d5c0a48aa70c622ddc4478f2f0f721abc06e81250a5e16949198228831b2a9c0c6822d13a506362e28b7704ba032c0b88a4b251a2c4a06ec7fb1016174493291ab21d2163c13a9019226209bc1ee8d7f08ae063406e422d829203ec11640678e7a40940f8806684bb42ac5bc4251934e0492116d0b716e61c9c913836116260e1435482271e9a4af43dc81f114960a74405906305ee049467f8b76801f003c1164239801e102a115c00f065d0846007887c809f003c027420f801e460a0fac00f221907860078f7283bf003c79841d9801e0aea0e9c00f03e9071e0078286838b003c0e941bd801e1ffa0a1c00f0285067e00782bc8313003c1074187801e3c920c2c00f1f1d05ee007903c82b7003c67d4147801e3d6a08ac00f06b50446007850c8217003c34340ff801e18a207ec8e1138e03e44d5408190161ea45848f9f020101b6264802a807349ec005402b80da071c07e811100720bf434b802b073e1aac16883150102042c00580ff17b212e45e740ff822a18c40e3810b022244f42c280fd01fe002a08ac06d038e03f4088803905fa1a5c015839f021644f42c282d100162b2c22982110b6e0c043ef86d9067a1eb42288074821701b40e380fd022200e489e858505a21a5c18a86ab05fa00ac1cf85a517ba2bd43188be51876020671186d921923624189402b80da071c07e8111007244f42c286ab00562bcc59d8631053e02040d181c518723fc41818bdb14f6134475b408180da071c07e811100720b4434b83150d560bf419e83430216134475b808118fd042e08881c7005603f45798631227a) (ReplayFast.packedGroup 6 0x2c2042c4cf05f20bbc17682330c4e33e41b6802a80ff012c1438021099e0be4042807f029e0db40ad83650655056e02584cf050e0084042814f06da01fc18b414f862a00ac1ad856881630db418b404b85f2012c09f814f0b92022c0ec869b066e4ea4058414f809604fc939804b06aa04fc17c869b02b6053c17782ed04b2189c0b983e506be00aa0a7c04b06aa04fc17c86670602053c12c82e302e6064c0cc8189222613ca0ccc00f07b64b3415c864903ea444c1f8414f827e2712025c04b05f206642e4808b03b21a6c19b93a9029d0666025816904ee003c2e881991f4e0dea0ccc00f02d209dc290862d206e0e2c23e864104de202c3e487e519e24b5a025c16904ee165c02581c9001d012e094804b06f60ffc2bb800e809705a413b8253009604a40cc800e80970a9409d812900d605a413b82f903d2076434d800f061a074411c804a83d30a9426c83d31ffa1e6c3ce87b91022003c2e892e71f9a1a4a0ccc3df1a2a276c1f3414f89a2022c0cc81d90b920be48998175029e2a0419b832d04ca0d44176845f1bda0ab486140b189a2022c0cc813f2266053c540826501620f8c0c4416983d205a400780cb05f2174402f85c704e60f7c318873f0ebe1fe47bc879d0ee616ec78986030c0a088478382af025207c417790450519068617c8f5d05de068414d41e982d2008417c8667027e0d540fd90b30d360d941b6850b02e601fc0f4416982d204fc9394169850e437414380cb02d2081414180f306650a0e0658287040a171c869840b0572003c200927302520a2c0ea837b07a62bdc1c542058c2e08149ac86490b6108162068283001d05a61028169040f0be47ff420585e60ae414380cb001e171c85490d3084e169c102820706c20fac14883df061e0ffc77a433385f20c349d6936a861f470c09d927282d305a4179c55b05f20c34199416982d20ae2148c37b07a60e2c2e88d4c85070d84141837b061e0e2a141c40107be100c3ba879507fe12aa0b4c6770b8e49cc0b4816511421e3c14886a120c508962198ed483f70d5409f82f903120c54015806f0c460d74112410fa5d209dc2de8525057216fc1ed851d05f204fc1aa81fb07ca189c1ad835724ba043c112c5c70ad215cc53e8556821f0be409f86271eba0bb4141925d0c32057c3e1873b06da33e42f2810f08dd07ee0fd8189827e0d541f4408380564c2c1f2405d8b2e09da00fc2b9003e163c0c4401f803e171c2c2808300ba0a1c0838224828f18bc829408385e60cfc0a3405d80ba020c051880080bb0ae40078525003e017426a836d0802102c901827387a609cc1c540838572003c29283f308c6028c054801f00ba171c34c840b0bbe0dc430e86170a6214cc0a3833f07d611241c3863f076e15642c285630f821e943e4880f0106107c26e838a876f01742e382871946439458689be86e3118c2e393810aae0edc1e3837108920fac19f43f3857216c411e8188844b007c02e80d10bbe003c20583f31c260f7c04c839683130a1c068840b0bbe041c70f401f84ee007c15c80d11fa6017a00fc0d1003e082c0c48cc127a106262d69367003e166a0abc12907d10416082895081a3111c0688e21015903468d680d08297039c1268105044a03d44f440d1888e02b435580d081fb03f423a40d1a77a111c05680d10d320b44323814b1c6206244cd91071b06055a068c4470d3219c422980ad235a4ef406844539c42111c05644518b1e0ae2223c0eb1a0e4c7a222c547041510ee1b181f905cd10d671d811f1cc510ce76c84a71c9d066e316819a885f09dc0ff805f003d108617c813f1eb910762c28d9926cd0ece32483b2863b4ecc18e434180e60d0452943ad84424b0a1d1c3a308b9002e1d6800a875f0ebc00543b18762002a1d2c3a500150eae1d5800a874f0e9c005441788b2002a1c4c389001510162d0800a87f7129426943f5894a12221f9c4a507e50fae25283f48057130401543e9898600aa1f2c4c500550f8e1f4802a87b30fac015436d89ce00aa1b2c4e9005505060a0802a827f04fc015435b890a00aa1abc48700550d56265802a867f131c01542f38cca00aa16dc4d105b5084e15282f281e703cc10940878b8a021a05cc2f90171007600b801c8407165c101433393c615f2179d25d07b109ce31793c684230aa410841058a763f2a02fd3b300be35243a08f710fb5017e1fd85c706660e5c179805f0a5e003c9d9831301e60d8c19f802b020a081c1398d7307c216140058d6926110cfe50683e080bf0ae417982f7001e1754152805e85e70bcc33283671ea60d542638179067d0d5619983971ea601d422a929d07c10bce1b18f5306660e5c01583671e5e1d7c3dc879d05e50cfe9dc836a85e7003c9d9922d05e60b5c7894333a7660c8c199802b1ea64f1c1f0433380ba0dac1fd8f530ff61f5c1f08641100e1f9c18284d506ce49ac51083e4862714bc324831286470d8c03a800f257a202c81483e0863b107400783671ea60d8c1c7800704ee0e5c2e28f0f20fe1f8c0f8858522920ae2142d2d71f9a3cd2137d029001d08e62ca800a846b191c633865a844b0d94005412b820e072c4eb90fd1bc103c603a83a90fa642c205cc2ad1f3902563f78384811309dc853828516e1004620591a8801f0d5c00780ed082e0b72007c33f001e004401580ed0112)))) (q (q (q (ReplayFast.packedGroup 6 0x3a042c0210c62017c334874f064a068c3908d7b060a090c0208407041e02140528361052e10a40fc93e101d6093c15c8071013a434a052c1f908221e2431886690e5a145a042c27708560212010c2430042017c2e5800f0d06029403f8f5301630a942e886690ff61d0483f90710e9e02c440587b90b0a112c19281f119fe068c1d982b8814b090c18e402180420d9c147836280bf3d4c08780a506a6017a052c00f021e02940b08293011e040a0b0c00f251a0c72087c0a5036a043c135816102d201320b9c6410d1a13840f1877b074505a65e5840518090586052826b0c5e114483f410f819609dc05290b706cd029605280208173003c2e88021014a0be41c280dd1e5e283440387b9027e2854087407380ea3d4c03981b30171056e26a831480f33fd403c800100cd054e07483f4818303041c24141880a3c5a085c23920a103861ef92c5080502763418176812b171c3118357201e34f2044c4dd0249007e355815b0d5602740078fb10442199c056809504ba022417b801f1f62038412a852f27020f3c2af40958d56027400f864905ee4eb40a086671f62038412a830d054a49cc04a9361032e0b24115805f07f6042c189823f07e9042e217815281c349cc355809d05ee4eb40a0809502160c346838160812b1aac04e801f0c920bdc9d68141015a003c7d8822124e604a418682a50cce005c07080e9059e0c4c11d82771ec6025412e8088812b009404a4161a73a09a204ac00f21ba0ffc68382690b9202541f583df0b2e3bd200fc6ab0816177c04e80ad020e007c2518e1c82b707c4025805f02a702b43ad414181e6199c0a0833f02f2003c068825d1f620884044c5d104ee148497480890f96056c0fe4141854a017c007804b0ba205040a982770ba203cc94f907a82a718c42e3914920c642a42c2908b06c2105c1b982a1012d0506007804b05ee0ae4292863f02a6058413b81690b8e18fc2e882f70b0a08f47af8f4322420de487282610282088417691c924c905a6542800e82c30ae4292863f23220e0a0adc7510f0a3e5c1c585971ae903ce0798277272a1d4400785212142017a0a9c7d70faa1f24782828481e7017c0258631001e1fec3fc87d710161dcc0a9810106520ae451080f282a7054c35482a103e20d8483191210816161404c40f38a5e199c2e38649062603cc17b93ad054a45249ac819f01d23d74002822282a7012c318803502921fec3a38fed03a9053e1108b1c827713541f44111882e01d2085c18f26c1029e6df8e4f02a637fa043c6df024101be0ac80fb036901061aa8f530ff21e540378087014e021c7a9806f0d0200841aa81b502920c1402040a7a13e003a043cf530cd21d3c340802109a2083c82083848083401c2ff804080df133c1ff835480833c7c007402986aa00aa008c09d0152012c14a82d300060042010c2f9054a00847ae822105da0c04939806f0c5e0204793874102de053a010c1290216008402580a70151008609d8137025201bc31780410096008405482f90cce04441cf86390d36488c1ed80870052075c23493030825053e5f7836a822304a4085c04b0cce057c0f0800f008201bc23d862f01020be48a58385043e0e5a05dc2a501631d3c39080b0817301d493183e08163261412440a98096058413b40a58cea012c1974081809602041dc80a5008219d419740a5854a012c04e804d014a02a40258081077202741498bcb080a0c0418f874b0d5e09e42f740a985f20bb409d804b0cce027402680a51fb6012c04083b9013a01341fa80a79f5a08fa052c04b05f2027414982b90baa24ec18082a505da04a47ee810281030a94025809d0526020400782f91af60c0417682eb025204fc11092ee813b012c31c40918c82087469b923c810b0da40cd406f808201bc15c85d51eca1f54782913109ba0fba037c06f080a3d4c00a907e80df199c03f81e10292012c173802105f2013421390d306f20aac0fb8362808304fc02040218cce00840f0815e8083199c1aa804100de027405280a7015200840c481e12781010602582f90082188c312861702f5010603f80850cce0be41aa810b008206241f2850b0c4e05cc1768f5d01762ec2020c07f010a199c0f082f906aa042c02580b100560c442858173008202e47ae81a1055602841ec809081730be48c98f7707b23fa48fa40b180fe02141aa804b05f2189c1ad8f5d0f864b541f8823717223ddc67c827702e607942ab40858cce0be41aa804b06da00ac0c4862707b610f422082ed001e4b5418081bd259a0ae203fc15f0097017c0258085060201fc09f81291fa1012e042830100960a1c6bd80dc812b0e2c2e88fdc810b0a94218822102d209dc00785d120f501fe88c807f0096133c333816904ee0be404285c9011644cc0888175039e42e4075836121860f6c05c8221001e33143e587510f0a43e498e81fc810b0c04025828702d209dc3168085034602c404a87ef029102560258169050e09dc3168369012902c60258287010a07540d18169060201fc13b82a505e20884007852125ae1f2c3e887850e9e053c98e80b0829f017c07c80b186420522042c04b099e35ac075830100fe05a413b82a505e2003c11092e723961f2c3208785213a0fba03fc04b099e0be403f8175010a0c54897408580960a1c01082f9099e01fc0b980850386) (ReplayFast.packedGroup 6 0x25a058c00f0376002a056c007010207bc95380ad02ba082a056c00f020e379a040c00701024a9c00581ff015a02c416e800a8163002c318905b165502b6003800b03fe0204953800f01a202ac05680fb012e014459540ad800e003c00581ff254e034405581ef0c62286420b929c81570c0c00540a9800e319c7c840118092175400840a58c7e1904092400f800e44f400781c120763e4204ed0b70015021622a92a881031aac0034077800e279c86d400f800e01dc17e908f0d2e0cf41a1827d210e003a03bc00700ee44f2039cf9107ae44f2007c1db064d002e0408007001602145638073001e04cc710807515ee07bc9c64085800e03b4039800f1c4202f403a4073800e2b5c0058ac9001e01cc1b4902715d101ce003800f1c4201d40058ac908aa3e4489e800707960f4466c406d849a1d12007c00705a2003a023c0070cb245ac63380471c1e0eac7064047874e0e9470c400f800e003c0838f91094203449928df922d6319c6fd83a51bfd003e0038f9109661282005c00b001e134417e8ffe801f001c7108075001e002c17491530719003e003800b0d2e38840ec82e9001e03b45748a97071e28d2007c0070d2e04b40c3400b800e002c0079027000e04cc710807515d22b7402389ba801f001c036800b2112454c5748add080a4ed40078f1680db001c005806d15ae2b7456f8073077a01d2039c4db00e501b603684050266021481789bc810b001c7c884a1099a04cc005808521aa0ef44dd4085800e0e2432180d10d2e1e1c3c0878b0ed61e3437183af266233dc093406d8c5e4f84092402d84724342005c007001604cc0838e2100ea00b4040808501ee320c101902f146a3adc241806c810b001c0f78e2100ea26d494d89bc81030b44003402d800e002c4d982d1000e2b5c0998e2100ea07bc1ce8ade801704cc11c80071f22128426682290016039c2ae802c8017001c7c884a101a203b487c87b30f763c14370876d0f12124c56b86410ba2048c00584970d1901fe1d88d530ecd01e66d7822480ef001c7c8869722da38c2039c41727b50126024807480df3a1c74583a51d11018603092270751019e09f933480c30be4152862f0e821fe47a687b91e0a18143008285189d017e17b82f90361013603a8ff5012d012e9dc8474808b001c32285a5172e485c9a6403789ba00da020c1490262069201bc4d912ed00d60a28f16804318c420b8f16803f437476c401581563e4a008c6411e963e5a007c0d10221001e00783e106c6001c00880d127690046191800f806a003c008806f0041003e003801f001e18c46b08014801f003c31880070e8205bc1b7400f8486003a01ac011015a489a00ac01105ce108c7cb81028023001c01a8011050e0104858842f019600dc00a4041806a004402581b5006f03e40ea4015812e005404983d2806b0044025802185ba0a22008c007001e01fc008808101a210140fc82b506961cb40308014801f00840078631000e03443fd87d70ba242dc13b803727c241fc2f882b9080a2f2c01a40378c62001c06887fb10164a341599029020500d61d48455041d00867a984288027039c0854007806a001c010817d06d6102431786690e5a089c995829301e60f52003c021000e00d402080130c5e00841a040138c5e003c33487390ff6202c02285d10c5e19a439680fb056a1d043dc86fb009a0c1418381a7276e0a84077937d163a181401b85bb06924a5400986eb0e323f8c3008cf51e8e1f9a026c62f100e18049db4045801e05640808869060a49dc06f85490d2604a403683db0275010600785d101e600d431780210ff6202c3eb80070bde1014022804100ce21a45848bcb08ca103a020c0350c5e1fec3eb880b008a17c42f784050b0a1d1c003804106ee0e2c584831f064a0c1c0d78172808b03cc026404181e600842328f4303e21aa40394035800e003c0108149006a0f4c2e8804101e64c5c13b8f5320fe4a242028465012d001e00780070ba2010407982e7004200d47a9843b1e1901060a481b5080e06fc9dc40078082001c010815907da40bc0ea4007808a18bc7938045001e1744317873f0f0a3de41848307004218bc1a080f307f20084003812900be11e403b8f2900cd017e0108f2f0f7218bc3fd874700f218bc8388457089a0c9402f80fb01f20fdc10a405f89220ac4302852a800f0c0401080f3000e106c0a792c2800f0c0431783ad000d0116020802107aa05f4079829300c21c84122836a80830084317873f1ef24ee40be932b06d500860078f53010a0084040805f008201141cb820f07720bfc02ec305212d011602282770ba23d4c02e80c8808b02140108081008201141b181b505ce101c8e740458ba23d4c04280210102017c0208045072e083c1fe83b90182037c93b8305025202742c28d66813b171c04a808324420f92022c5d100821fe478290090ee602740228305059a201c916869307b6180426a8157248d01169d38f2f0d5e1ddc030872d0e9e1744040814d06ce069c0f3804503e20abc15a860501f20c9418f85bb0be205fc18383dd08aa115c10a409da2463cba042c021010205241ea836b04c60752022c5c70ba20bfc2c293810ab2452428e804506c22a74070815a804300840a4862f010a037432080b8810b00841b58c5507a900860108631010a02a403f82f90162)) (q (ReplayFast.packedGroup 6 0x444c3cb833901223bdc26d8a96813b001c00584f701ba136c04d93dd1dee1734557801522de16a414c87e8812b4ef475d4091854a4cd40949059027d021e0d680f71bbd013e180801f082a002c09986b101b900ae099800b003e00ac18084f7082a041c07580dd15ae340c7c287a906aa013c3c19271004900ae0058133020e03ac00f802b09b23e1427d81490f6206dc3a78ee3152a0a9417c809115ad00ae0998107029a03ac00f804f00560144043800b09b613ec3d487b10f061d3c7cb926d0291021e0358305036e340c72287ab025e021a035c00b01b9014600584151cd206dc06e402b809e041c1aa814d01d6007c0d185010f521eac3c186df024200ac0c180d705ca014437484150dae0462015c00b003e13dc889801f09ee068c28087a90f060ce472a802b09b611dc2478ad680a3002c00f84f72226035c17286e90dae442426d8f97067205246aa920e809f041c1aa81670885007e03a8007003e003420293bd1d7600b632c8ebe803f001c00f86470d2a12742828331083a00b426792a526a900b6003801d093a1a542828647066210740a385f4803f002c00381330c8e0524781801f020e26b407b8007005a00ee20283911c3100b6003800b0d2a12742828331155e107413a401f800e191c267801f0016001c0a48647005a2ab401d8297077a2a8a01dc40507621db43ef92b901d900b6005840501ce00ec1d882ff0ece28b43da802c8077133c7ff801f800e002c34a849d0a0a0cc428a8aaf083a3db200ec00f13650036003803b013a007473e800d0b5216ac09981ff0145003676d800b003a39f410d8eab0b32003200ec0070016007404e801f134e000c0548ca72216090c71d8cad1bfe3aac12d93f70ede36fa00fc007013a007c76d85ab000e191c8bf910b003a01ac6948fb70c4e061200fc007003a01ac04e8d29007616142b08647269202a46538471003e19d421c89f5012a35f407f403d8c8e001a00ec007013a00ec099804f00a202a417b801d0b56028c0ff8e7d1ece00f410640a3801600ec4c78eab0baa4d4476e401d803a01440518edb009e0bdc178904f001a086c75591791cf9028e76d93a70076027431280a9201e11c2028c04f054a001c322809d0b52197433b89a71c9e007c01d80a9009e0b5488b82f1004a188c11182c31c76035c0c1813520190076003804f013a0ab400e8645134e16a432e80a9003e19dc88b8357004b00ac1f2843f08490076003804f055a0094011809d1a52191c051801f01520d5c0e380ff0a72177c06c85ab1dba37fc9a4866127da19dc00e404f9c9e00ec23a8051009e3aaa029c00700160aa4011864704320b2c8a79094809f002c0038647055234a480590491d960b24108909505ae039413d8ea5202e013a028c09d0146007c005809d014600ec05484751c9e014c731807927f201441828eab016e3b2a028c00b11c6014449f405380160274051925f00a63b2a051c27f000d014e01d847505ae014c752407985fe0d544f9405380163894755403f92de459c01f838127761a0c8f990b8803f00ec01b801e80773b5c05880c11a0e02b47e180a7086a37fc01d912f2472041c02980db26f6028c233916f00f20c52053c00b0182341c0568e630e22329c6ff816d014e01240db8344816302b405840c1800e02b4055849d016343ec02c805b1bfe005c04f811d086902b60038d29235a09fc0058007235a31e468381cb23be0e849ab93f303264d242d486ee81574b4400340a9801611fa04ed3bd1d55020610584051cf101de202908480e7002c55182bd1525006e15b8114801f003c039801b012d01ce003800f00e642dc4b6818b0c62101483f85d112e100d6202803480e7002c0078149035600c6005863114a60522007c00b000e05240998fed001e1d2c3a68ac70d5e1eb401c8031134e3dbc56f4031801605247ab8096801f002c0a4800f04ce2b72007c00f0016001c0a48fed0e9a1eb47cf83bd012d003e0078bf7000e002c0a48ad70036025c34a896701ea35bc7f68227164e1d1c531811b02a1006e005863125120522007cad712ce07fc07a875a8017001c16880071f22002c06884a1204e02c2005c00700e6003c083808100163e4404e84790152006c710848f224a1e043c58f050dc600c409086ab075206b494889ca8063001c0078107015637ec7c880810036388403984971c0645bc0ca8ddb07ae0f34400803100ee11846f340ab800e3e44040800f020e006c1df913c8153001c039809d08f2123c3c5872d0d56162a04ec007001e041c0408f91013a388400d409d800e027400788e700e6025c355805108e90276003913d000e3e44040800f020e006c7108073001616142d5809d05f60bd410584371bcd0276003809700e6003c08380810d2e136c70181951bb60cf40d683011a1a27fa039c007001e041c040800b1f2201cc054812501560bec3558b27204a1c8c782801b1c420272055c07301020494054800b14c607e42ea858f069502a6039800f0016259c07a89f680e7001c039800700163e4425080d105b9006e9928c6700b601646fc8dff0146006c1d2839b1bf50276003800f020e020434b85d52382381c180833b067a3d647964081800e4a9c0f7800f01520204056809d0156030420b8e7d000e4a9c00586310d2e082c17d8cc88183034400580b9822e) (ReplayFast.packedGroup 6 0x434051802880cb19dc33c91e500c9028e03b85eb07ae3b92050c061009a01dc051905d03220c540b480891d5d01866538061028201340758d0702d9019633b876280c3018403287111bb50196830819102d237ba030c0110b0e18b42ea806100ea04cc0db806b15ee03ca030c0a500c20b7404b40618baa09d427c87e6809b041c06d804d1bb6010416e81ac809b041c02680db27da1b4c0348041022604da026c0db11e20422012c077079a045a00cc03d00b60164050809f0032005c10c811d20d2037c162401180220134052802500c2078426d8d2080c303cc57b85d1023100960f084db0002449c3f3401180ea0134008803d00ee128404b8095038219d433b85df018a095c9d38d7d00c215642a881f1004a411c0aa83bb21620ea48a683190586318c2f340258c4600f4165826d058e329c012406180ea18c41b08d611ed501360088061009a25da030c0a5024a01ac01e8077094202540e086770cf2018409980ab026e019423a80b50af902ae2ea803d05b20a8c180914d08e9018603b84a1012a0294092806b007a06dc0308ff50baa0b641518301229a2c9a030c1c10cea0294092806b00ee175466382a3152e177c73380db014607ec0b84011802225e45fb8ff515d10046030807703ca135405181cd00224a442ea880b1cce1e0c0b980ab022625b2055d11d015501860f384db00ea025c4c48049019a018450c4011812e00444c441e783ca17540f340299c7a329c0f6847708fa00a20f3c5df1dcd07960928b03189a02b44c78b4f1821078e0ae90cc83c3177c31791271a6104260848dda80cf4cd4033812921d5076e71b8e61023e37ea0ebc46b24de00320eac09d04161f4c73841d1a276082a0bfcd07037e05fa0e7c20b00f639c20cfc0db1c0a00b46ed414f81ce3d4208bc4a100ed03760b081c3048e03ca062c5d50a0d02ae0db80f280ef02ac75680dd022e029c0818077031203143629107033d03760a78edf22de005406e8eac829f3ab42ef84d5029e09f476641cd802a178a06fc2a501bd056e16582c5054a056a0e5c62f0c6200720e4c00f13fd071e318803481cb03cc073829701c906fe33b86790885017e0df807a8017002c02f4041801601020e1c00b0689001e11a80068257002c095418b8316001a0e0d349000d06fe0058a50837b0cc400340e381c6001a0b8c171000d042600581088377090400340af815e001a0dcc00b069906d611780068363002c8ef41af80163e0a0d6c00b0a8506a600583c8834f002c0d841a586fe001a067c0cf000d06862408006833f002c9e1419b80160afa0ccc00b24bd065e0058bde832b002c9fb4193801607aa0c4c00b2131060e005900a82ff002c9f9417d80164fe2061c0c3000d05ee005922e82f30d640034177972e001a0b9c00b27b105a600581cc82cf002c8f64161801627420aec00b13ad056e0058f4e82b3287400341579b12001a0a8c00b18d1053e005917a829b002c170414980164d420a0c00b26ad04ee00583a0826f002c4744135a6aa001a098d343000d04be0059112825b269c0034127801646ea091c335000d048691880068233002c5c741178e2e001a08ac49d000d044632d8006821f1954003410b8d2a001a081c645000d04060058b8681e7002c0a440ef80162a8a072c00b16b5038600589ac81bf002c18d40dd80160a6206dc00b03950366005893681af002c4a040d58016238a068c00b127d032600589448183002c55740b780162ab2058c00b128502b60058b8a8153169400340a78b52001a04ec00b052902562d58006810f196400340778cbe001a028c00b11f100ee32b80068057001c1c8802a805b002c9fd402b800e00ec6cc802b003e014470c80871c2e136c6f9802d00ee377c2cb800b00c2275a043c00b002a45bc14c8df280a3002c70c803b1be600b402884f700ee377c06e81b70b2e25e203bc00b27ee37ca028c597184a163c1288006807700ec003402d8016031414a86a10b8e20042ac402b80a200ac04b80950016001c00682bf099e1a540a4802d00ee196c964935480ef001c24e8139010d00b60058007099e00340c5840500ee04e40d18295005a4d5204ac00700a200ac04b801f0c62003c4fe818b0281021e1058499277a39d2028c24b003d013e00789fc8067003c473402b801600ac1808149082a1ac44b3402b801613dc0a4801f0056208402781a9036606e40208033082a259a019c305060e11d41529335025204fc26c926109f61ea43d387250f2e1aec93a84ad085a181c06a86cb00660aba027c00b22be0522015c00b029206dc8ae8d02803f002c006801f009e00ac0288133029206dc00e84f71dda39ac1829113152a0a9417c82ed026e04fc26c84ed1ded01460058007026605240db801d09ee195c68187b10e9e3b8c54a82a505f207641768ac7025204fc07684d924d100ae099804f0056007c04a841500a2068c28087a90f621e5c3a7800b01ba3b8c04340958016007c099804f012a029c06e864109b611e427d87a90f561e0c3c88f970936047c04e40a7812a0c140534087801604cc27b8a97012226d40e58086814f04cc68187b10e9e1ea43cb81b7013a2a5c0488fed1369027600584f709b6027400a917b1cba028e00591fa813b002c73693f71d790256005813309ee025404e8305036e340c73587a90396))) (q (q (ReplayFast.packedGroup 6 0x1d4015801680470a940334017860201ac56b8305036e2a5c01382a52669001e01e8131080a00f4098810b00aa003c0758d83000e4c948b5801f00de051400b801d00b2060408d8022802f4c948d68d070272005c4b78a3123660b0202ac00f00aa01d402b80f300d64c8c08f8f4080af06dc7a08f270c5e2b5a02ac055001e0164267803d0262015a02cc0091335015e00780eb080a341c6c191ad264a005c7ff805b078a05b42ac814d00da3baa02ac00f00aa2b5c07b803d136a04c409c405581da190479a880f0d5e00f409884051509013654a84a915ad00ae9d98af6801f00ac007803d0262013407993b500d5013603a81b7272e375456b400f801e0b74079402ba1f600aa007c2dd001d00ae20293bd1bed003e0268097007a04c40158053001e133c8d986831ffd00ae02a804d012e00f4098802b0b8e08245958bf7011e304a015c055009a025c01e8131027246cc0154055809a025c01e813100aa0bdc06981310b8e082409c804e80ab00f4098800f099e081a007c009001d014e02981ff0472064a029c499080a064a026c631241d011e085811a808b0e240354003815e000a020c1b5000500ee0878002805b021c00140018002029c8d6402b809e00740ff802c801f003c4cf4025803a092c027401ba16e23ba000c01b008a454c76080008037000c01280010a1e00ec0dc801b03b206c402284a107760a040ca90e701e1006e01280010a1e065a000c04101b6006c1aa8001008a068c8a9804700a5006e00d804d04be14d4311804500020094020802b01b60be40b181a31a66020c8a9805381e2432c52984d700d5013602081b1025e179200dc01b0082009409783c10731006e001802b0ce2040c00d804c8057010401580da809b14d40128041020615fc1ca84a0808f0004020815f01b500ae6838c790276063c0ba400198f2010406d8001054a0bfc097802b02ca44647238f5c8057010406d8001054a049c0c7813a8003000c0128041025e036c01d8199000232a49bb81868003010402281a3000203cc0158347178d00ae02980968003010402280db032a454c17f81a30002013402983a90056011c0f8816b0319014e8a98ff0809b3fc403a40018ff23c1403982dd01f2257c000895a808f098c02e80d0808b0094020812f0a5e011402383b5042d011e29780550aa9011601284a10083040c09891ac805f018c099402d801e00740798fb9138d00ae05980748053032c1ba8166804f04a46c2813e804b040c088810b02fe036a011c0fd01ee0c140e14019a35a46cc00bcd070d021a0c5c2401581b6041c00481a713363762009c01d216e013a006c00f020e003400981ab064a1d1c3a787831f2e015c16f8ae88027060c0c4809d0266004c150922708ea42dc17b81a90426258401580bf06150036007800d002a04cc00992bd0d520a843eb84bd020a04b47b7898e8027042c26681d308ea2bb42c5400d820e003c1058de500f606ac19287470f063e5c04640098006041c0cd8243001200340088013013a006400b8015802a003a00cc243037a441c02c805b1b0608b42934017841617846f2401583564e5a009c009020e090c04e80db1bb2089c0d6401182660024113400d801203cc006813303f20e4c035400d81e60024083800d03f20ad43958789223a01aa006c0030486066c070800d0216004400980c7010e011c9928e0a802704b40c580c11b0202da008c58502621012006c0db035a02746ec400981ba072c0069035001204cc0fc928d08ea0a9400890d90e821fec0fb86070f461d1c34183250082004c87e802d231d004e8628122802340d40e5812d080a2f52004c00d206a090c0e58009002204b487e8509080a46048c74011800640d40cd80a9013a17440de840519163b22006c8f103964f82004d20f0091000e001817900ee045400480eb00220f0c8b68f61207600647e18c67235a06ec04f800d023a004c0e781db074a3aa2009c077022a46b47e1817920763d848b6910701d6090c0c680150452338c0a590fc8023000c03b8115002e0162004c00300ee0044004811521f5002603b811502f216bc2ad8d831bce441c1e18fc318ce00246fd8df900fa0032008c00300ee04540858177003100160ef9151040203e422740038022000c009910700ee00148b68fc318ce46b487d800d12de1b240118dee8027029c002c17f0381000e0088077000a000c05383cd01b6004c0128041035a009c01482dd01f20002014c06905b9009e035817d026e281a012ce5b005e154a009c10701b6078a002c01100ee0014009844b15a638e4012804f219a054416e81cb01724a7418140258026112c11c802504960072012c0e700fd004e008800d000a105c03a8097002602e416e4005837600140224023809211ac0eb800d01f2021200ace351bf236f464e8e5e802300f4008853b002a45fc83c910b1f6e189c3108184802b00540118025022e01dc00883d70a7607047168553004e047c0bf81bf033d009e29d813303fe11c47404023807a06c400a815b025e036c21c81950432413c0118027054e1b9416480ff03320fd42104015809a028401490dd002a4194833827100a500a603b8117194e0134050806503820f4403080110a7600a40448315023a01e40c191f703a900a603b8117194e0134050806503820f440068061024a) (ReplayFast.packedGroup 5 0x2e9de81f31d890016001800b012a0012005d15327c100160058003005a156c2d78f990016000c016858f000a01d42ad809d029235740ab8c05003900160058013047a001409984170be6340a00ac5af0005004e001800722a616149ef400f8006161431693b320fd002e2e780ec8013029c0014007812a000a002c0050006161404a80a90182175407685250bde1f643d780452059001605b80f30006001407380a70182051c7b74005816e000c00280a714460302002c0b7000600ec01685850b5e000400287d7007217d4077844b082e44d403a4005800616143da87830a7e180c24680f28007001c002800f0006002c0098133031602742028027001223f423c918700322372004c03d026600240fc84cf1f7239e423a8fad00860a94071813f02a6111407f4013826623fc00481f91f7208c423a400b800a171c001818b2365000e0018007013a0054007937302be012a001c007001e00149b982430b8e1fec3a3803d27720c9418f8475274e002c1808667054a446400191470626068409180e90285003e0098007000a005c17b86670b8e04cc064800f01a201ac2e880f308f2353404d9187017a0d8422580d519520362007c121019e01ac007833e802f171c0998475007a005c09891b2802f005c06c80cb02c2489a00bc0d1012617440644013800e01449b981330e821fe4334816f0f2a1cb40fc93e1044e2fbc5d18009049e00bc05880eb0442181c14e807105f200047ae8271192e04a401b84ac801f283406c4005800e04cc00d802b002e1724007808b000a001c099801301d600a49139133057611d2015c005001e001c9b98133095e11d417c802b0cd2294c02f80ba805742dc4824005802e003c00381330056042c07980d703be11d414f803100a2420c058812d01ce08e400240318216134417f85c9069e478c098402b8216005c0078007026600c416d802a8063001c01e8131013a01ec040402b823611d200bc0070266005c00dc0d7097a165c8004017800e00f40079373026635ec3a087f9277242dc18086af0f2a11d44b0896d0072024409889888027172404582ff09a23e2c0bd8175035e06c4097910b0b0210643aa400f800e00cc099800f01f64dcc85b80d7001a0574529400f800e006c0994007801e001c07c803d002e04c400980590032014a013c66d2365004e01e801702160444098800f000e03e407a80eb0056009c09e8012805700f40988631006a04e44f4402781963e2c0bd850f03a1005e007800701f203cc02481b70061001e007800700ea005c00e81ad01ee06744da401780aa001c03a8301002e009c079804d036e008a013c055000e)) (q (ReplayFast.packedGroup 4 0x2a40168013001e072426780c2801f000c016800501f2003c04e8016801f003400080030b8e0102006c001000602a40028631002600340808097131603e416f8227006a286c54180cb17c50036001858500420012000c0010016003c001800501f216143188bd51321000600580030b0a000400280190c6200d4113801b0c622f545f5800d05b62d0a00dc63117aa2a2200ad0112081003e0028631000616140058bd51825003600781c48003002c0008005009e43f400689ef052e1c9a006c001009e001400c863105be00d44b040018006006c0168001001a1724020812a801b000c04e820b0bc20562000c0050032006c027801505be03ec000801d036600344c4401d800a013c07d8003005a041c6f0401b802a003c00d8003005a00140009135089600940ff80030b0a039c86f401b8006161400281ff029e025c20b824a8033002c06b8013015a03cc00280f900061614053801b21f6006200dc00f01e6004c05680a7005a001407c800121f6441c7618de1007e44d40ae401981ca0df4705802d1c11005e87d8df48027000c2c285d501320012007c03b0005002e85b8005801e0014005800700122c0a005c003002602a401693b30015004e761801300ea105c00f4013801e0014581800115ba000c01d802d0a3644d419f806d2559) (q (ReplayFast.packedGroup 2 0x367fa80048017004c0058125001a4a0c002400d81e6072404b81b709523d0459683010045002e0098003000f002c4c74003800e00060068001000602a40028013001e02c4008801712c6011c065847511e2005200bc1c70009004600980050162000c01685850c62241c00884cf0349003e000800d0006) (ReplayFast.packedGroup 1 0x80090006004c0058005001a001a002c0010006045407981c91822133c002824b03ba112c3a391850269)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29201 : (runProg 6 (evenMask 217) (s29201,get4 s29201 0) p29201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R Z5017 u106 106) u117 117),Z882,Z882⟩,⟨Z1937,(R Z5762 u106 106),Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,(R Z4408 u117 117),Z288,Z288⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6130 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),(R Z7529 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z464,(R Z4776 u76 76),Z464,Z464⟩,⟨Z1553,(R Z5401 u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6452 u24 24),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3471⟩,⟨⟨(R u7 Z714 7),(R Z4877 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u106 106),(R Z5628 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,(R Z6897 u44 44),Z2664,Z2664⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4009 u76 76) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5043 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z7173,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4491,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R Z5340 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6232,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4797 u76 76) u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5528 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6524 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨(R u71 Z751 71),Z4929,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5663 u106 106) u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6940,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4107 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z5227,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),Z5823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7256 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4595 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1381 91),(R Z5358 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3384,(R (R Z7727 u24 24) u44 44),Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4832 u76 76),Z644,Z644⟩,⟨Z1657,Z5564,Z1657,Z1657⟩,⟨(R Z2582 u54 54),Z6633,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3611⟩,⟨⟨Z798,(R Z4950 u90 90),Z798,Z798⟩,⟨(R u68 Z1853 68),(R Z5698 u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6999 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨Z2058,Z5898,Z2058,Z2058⟩,⟨Z3121,(R Z7446 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z424 65),(R Z4737 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1476,Z1476⟩,⟨(R u63 Z2418 63),Z6368,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3437,(R (R Z7764 u28 28) u44 44),Z3437,Z3437⟩⟩,⟨⟨Z680,(R Z4853 u76 76),Z680,Z680⟩,⟨Z1712,(R (R Z5608 u106 106) u107 107),Z1712,Z1712⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R Z4992 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5730,Z1888,Z1888⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7078 u44 44),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5023 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R Z5768 u106 106),Z1951,Z1951⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7148 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z292,Z4427,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6154 u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3229 63),Z7550,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4782 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u63 Z1563 63),(R (R Z5408 u90 90) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2489,Z6472,Z2489,Z2489⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z4883 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R Z5634 u117 117),Z1773,Z1773⟩,⟨(R u20 Z2670 20),Z6902,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4043 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1041,(R Z5052 u117 117),Z1041,Z1041⟩,⟨(R u7 Z1990 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z7192 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5344 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2313,Z6248,Z2313,Z2313⟩,⟨Z3325,(R (R Z7689 u24 24) u28 28),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R Z4817 u76 76) u107 107),Z599,Z599⟩,⟨Z1638,(R Z5544 u106 106),Z1638,Z1638⟩,⟨(R u57 Z2522 57),(R Z6552 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3568⟩,⟨⟨Z768,Z4935,Z768,Z768⟩,⟨Z1824,(R Z5667 u106 106),Z1824,Z1824⟩,⟨Z2700,(R Z6961 u28 28),Z2700,Z2700⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4197,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5237 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2024,Z5830,Z2024,Z2024⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7322 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4627,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1390 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2382 126),(R Z6308 u24 24),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7732 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z650,(R Z4838 u76 76),Z650,Z650⟩,⟨(R u1 Z1666 1),(R Z5582 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6652,Z2596,Z2596⟩,Z3616⟩,⟨⟨(R Z806 u76 76),Z4971,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u68 Z1857 68),(R Z5712 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u126 Z2818 126),Z7022,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4297 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5271 u106 106),Z1128,Z1128⟩,⟨Z2071,Z6044,Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7456,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4742 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5384 u90 90) u107 107),Z1490,Z1490⟩,⟨Z2431,(R Z6386 u44 44),Z2431,Z2431⟩,⟨Z3445,(R Z7768 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R Z4860 u76 76) u106 106),Z687,Z687⟩,⟨Z1729,(R Z5612 u106 106),Z1729,Z1729⟩,⟨Z2646,Z6885,Z2646,Z2646⟩,Z3654⟩,⟨⟨(R u65 Z853 65),(R Z5002 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),Z7093,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z5030,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1959,(R Z5774 u106 106),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,(R Z4435 u107 107),Z296,Z296⟩,⟨Z1222,(R Z5328 u90 90),Z1222,Z1222⟩,⟨(R Z2161 u46 46),Z6168,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4788 u76 76) u90 90),Z500,Z500⟩,⟨Z1582,(R Z5511 u106 106),Z1582,Z1582⟩,⟨Z2499,Z6492,Z2499,Z2499⟩,Z3512⟩,⟨⟨(R u71 Z736 71),(R (R Z4890 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,Z5645,Z1790,Z1790⟩,⟨(R u20 Z2676 20),Z6911,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5197 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5805 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7227 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4555 u106 106) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5348 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6264,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,(R (R Z7695 u24 24) u28 28),Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4822 u76 76) u117 117),Z621,Z621⟩,⟨Z1646,(R Z5551 u107 107),Z1646,Z1646⟩,⟨(R u121 Z2541 121),(R Z6565 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨Z773,(R Z4941 u90 90),Z773,Z773⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5675 u107 107),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6976,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5241,Z1103,Z1103⟩,⟨Z2041,Z5841,Z2041,Z2041⟩,⟨Z3102,Z7365,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),(R Z5368 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2394 126),Z6329,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3420,(R Z7746 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z654,(R Z4843 u76 76),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6664,Z2607,Z2607⟩,Z3620⟩,⟨⟨Z811,(R Z4981 u106 106),Z811,Z811⟩,⟨Z1861,(R Z5718 u107 107),Z1861,Z1861⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7026,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3809⟩⟩,⟨⟨⟨Z247,Z4371,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5279 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),Z6068,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z7512 u24 24) u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,(R Z4746 u76 76),Z450,Z450⟩,⟨Z1498,(R Z5390 u90 90),Z1498,Z1498⟩,⟨(R Z2451 u127 127),(R Z6408 u24 24),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3451,(R Z7829 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z701,(R (R (R Z4864 u76 76) u106 106) u117 117),Z701,Z701⟩,⟨Z1741,(R Z5618 u107 107),Z1741,Z1741⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,Z3668⟩,⟨⟨Z864,Z5007,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5748 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z7122 u24 24),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5036,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1974,(R Z5781 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2956 121),Z7165,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4455 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5332 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2210 u44 44),Z6208,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3306 126),(R Z7592 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4792 u76 76) u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1591 91),Z5521,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2504,(R Z6512 u24 24),Z2504,Z2504⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R (R Z4899 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5655,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u20 Z2681 20),Z6926,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4087 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z5201 u90 90),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7251 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4571 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1372 91),(R (R Z5354 u90 90) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2334,Z6273,Z2334,Z2334⟩,⟨Z3375,(R (R Z7719 u24 24) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z629,(R (R Z4828 u76 76) u106 106),Z629,Z629⟩,⟨Z1653,Z5559,Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z6584,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3596⟩,⟨⟨Z778,(R Z4945 u90 90),Z778,Z778⟩,⟨(R u68 Z1848 68),(R Z5683 u117 117),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2735,(R (R Z6982 u24 24) u28 28),Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4259 u90 90),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1112,(R Z5249 u107 107),Z1112,Z1112⟩,⟨(R u56 Z2047 56),Z5855,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3117,(R Z7413 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z415 65),(R Z4713 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5374 u90 90) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6348,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3427,(R Z7760 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4849 u76 76) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5600,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,Z6685,Z2612,Z2612⟩,Z3641⟩,⟨⟨(R u1 Z828 1),Z4986,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1865,Z5725,Z1865,Z1865⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7071 u24 24),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3828⟩⟩,⟨⟨⟨Z268,Z4391,Z268,Z268⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6108,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z7520 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z456,(R Z4771 u76 76),Z456,Z456⟩,⟨(R u126 Z1536 126),(R Z5395 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,Z6428,Z2463,Z2463⟩,⟨Z3456,Z7847,Z3456,Z3456⟩⟩,⟨⟨Z705,(R (R Z4870 u76 76) u107 107),Z705,Z705⟩,⟨Z1754,(R Z5623 u107 107),Z1754,Z1754⟩,⟨Z2660,Z6893,Z2660,Z2660⟩,Z3677⟩,⟨⟨(R u20 Z875 20),(R Z5013 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,(R (R Z5756 u106 106) u107 107),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z7129 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,(R Z5019 u106 106),Z883,Z883⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5763 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7134 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,Z4413,Z289,Z289⟩,⟨(R u71 Z1169 71),Z5293,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),(R Z6132 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),(R Z7530 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4777 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1556,(R Z5403 u90 90),Z1556,Z1556⟩,⟨Z2481,Z6460,Z2481,Z2481⟩,Z3472⟩,⟨⟨(R u7 Z716 7),(R Z4878 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u106 106),Z5630,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4011 u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,Z5045,Z1024,Z1024⟩,⟨(R u7 Z1984 7),(R Z5794 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7177 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4519 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5341 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6236,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3320,(R (R Z7633 u24 24) u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4814 u76 76),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5534,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z6525 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3563⟩,⟨⟨Z758,Z4930,Z758,Z758⟩,⟨Z1818,(R Z5664 u106 106),Z1818,Z1818⟩,⟨(R u20 Z2686 20),(R Z6942 u44 44),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4113,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5824 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z7261 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u91 Z1384 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3385,(R (R Z7728 u24 24) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z4833 u76 76),Z646,Z646⟩,⟨Z1658,(R Z5573 u117 117),Z1658,Z1658⟩,⟨(R Z2585 u54 54),Z6636,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3613⟩,⟨⟨Z799,Z4967,Z799,Z799⟩,⟨(R u68 Z1854 68),(R Z5703 u117 117),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2745 u61 61),Z7003,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5268 u106 106) u107 107),Z1125,Z1125⟩,⟨Z2061,Z5930,Z2061,Z2061⟩,⟨Z3123,(R Z7448 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z427 65),(R Z4738 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5380 u90 90) u106 106),Z1484,Z1484⟩,⟨(R u63 Z2420 63),Z6370,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3439,(R (R Z7765 u28 28) u44 44),Z3439,Z3439⟩⟩,⟨⟨Z681,(R Z4854 u76 76),Z681,Z681⟩,⟨Z1723,(R Z5609 u106 106),Z1723,Z1723⟩,⟨Z2634,Z6710,Z2634,Z2634⟩,Z3649⟩,⟨⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5733,Z1893,Z1893⟩,⟨(R (R Z2874 u117 117) u120 120),Z7080,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5024 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z5769 u106 106),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z7150,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z293,(R Z4431 u106 106),Z293,Z293⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6160,Z2145,Z2145⟩,⟨(R u63 Z3231 63),Z7559,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4785 u76 76) u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R Z5410 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2490,Z6476,Z2490,Z2490⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z4884 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,Z5638,Z1779,Z1779⟩,⟨(R u56 Z2671 56),Z6905,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R Z4044 u76 76),Z35,Z35⟩,⟨Z1044,(R Z5194 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5800 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7195,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4545,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5345 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6252 u24 24),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R (R Z7692 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z4819 u76 76),Z609,Z609⟩,⟨Z1640,(R Z5545 u106 106),Z1640,Z1640⟩,⟨(R u57 Z2524 57),(R (R Z6554 u28 28) u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3569⟩,⟨⟨Z770,(R Z4938 u90 90),Z770,Z770⟩,⟨Z1830,(R (R Z5668 u106 106) u117 117),Z1830,Z1830⟩,⟨Z2706,(R Z6972 u28 28),Z2706,Z2706⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5238 u107 107),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2030,(R Z5833 u117 117),Z2030,Z2030⟩,⟨(R (R Z3092 u44 44) u64 64),Z7338,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4635 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1391 91),(R Z5365 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2384 126),Z6316,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,(R Z7736 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z651,(R (R Z4839 u76 76) u106 106),Z651,Z651⟩,⟨(R u1 Z1672 1),Z5587,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,Z6653,Z2599,Z2599⟩,Z3617⟩,⟨⟨(R Z807 u76 76),Z4974,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1858,(R (R Z5713 u106 106) u117 117),Z1858,Z1858⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7023 u44 44),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5273 u106 106) u117 117),Z1129,Z1129⟩,⟨(R Z2077 u120 120),Z6046,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),(R Z7479 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R Z4743 u76 76),Z440,Z440⟩,⟨Z1495,(R (R Z5385 u90 90) u107 107),Z1495,Z1495⟩,⟨(R (R Z2448 u107 107) u127 127),Z6394,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3446,Z7774,Z3446,Z3446⟩⟩,⟨⟨Z693,(R (R Z4861 u76 76) u106 106),Z693,Z693⟩,⟨Z1734,(R (R Z5613 u106 106) u117 117),Z1734,Z1734⟩,⟨Z2648,Z6886,Z2648,Z2648⟩,Z3656⟩,⟨⟨(R u65 Z854 65),(R Z5003 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R Z5739 u117 117),Z1902,Z1902⟩,⟨(R u56 Z2884 56),(R Z7097 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),Z5031,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,(R (R Z5775 u106 106) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2953 121),Z7162,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,Z4439,Z297,Z297⟩,⟨(R Z1229 u84 84),(R Z5329 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6172,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7589 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1584 91),(R Z5512 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2500,(R (R Z6496 u24 24) u28 28),Z2500,Z2500⟩,Z3515⟩,⟨⟨(R u71 Z739 71),(R Z4892 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5648 u117 117),Z1791,Z1791⟩,⟨(R u56 Z2677 56),Z6919,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R (R Z5198 u90 90) u106 106),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7241 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4559 u106 106),Z334,Z334⟩,⟨(R Z1312 u28 28),(R Z5350 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2321 u61 61),Z6268,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R (R Z7696 u24 24) u28 28),Z3341,Z3341⟩⟩,⟨⟨Z623,(R Z4824 u76 76),Z623,Z623⟩,⟨Z1649,(R Z5552 u107 107),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z6568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨Z774,(R (R Z4942 u90 90) u106 106),Z774,Z774⟩,⟨Z1845,(R (R Z5676 u107 107) u117 117),Z1845,Z1845⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6978 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4239 u117 117),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨(R u56 Z2042 56),(R Z5843 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3114,Z7383,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u106 106),Z6337,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3422,(R Z7753 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z4844 u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5594 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6672,Z2608,Z2608⟩,Z3632⟩,⟨⟨(R u1 Z814 1),(R Z4982 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5720 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 Z2829 56),Z7038,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3823⟩⟩,⟨⟨⟨Z262,Z4379,Z262,Z262⟩,⟨(R u7 Z1146 7),(R Z5280 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z6080,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7514 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z451,(R (R Z4747 u76 76) u117 117),Z451,Z451⟩,⟨Z1499,(R Z5391 u90 90),Z1499,Z1499⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6409 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3452,Z7832,Z3452,Z3452⟩⟩,⟨⟨Z702,(R (R Z4866 u76 76) u106 106),Z702,Z702⟩,⟨Z1744,(R Z5619 u107 107),Z1744,Z1744⟩,⟨Z2657,(R Z6890 u24 24),Z2657,Z2657⟩,Z3670⟩,⟨⟨Z869,(R Z5008 u117 117),Z869,Z869⟩,⟨(R Z1921 u117 117),(R (R Z5753 u106 106) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z7123 u24 24),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z5037,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1975,(R (R Z5784 u106 106) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R Z7167 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4463,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5333 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2212 u44 44),Z6213,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7593 u28 28) u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4793 u76 76) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1603 u127 127),(R Z5522 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2506,(R Z6516 u24 24),Z2506,Z2506⟩,Z3527⟩,⟨⟨(R u71 Z746 71),(R Z4921 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u67 67),Z5658,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u20 Z2682 20),(R Z6928 u44 44),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4091,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1072 u117 117),(R (R Z5204 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2013 71),Z5818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4575 u106 106) u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u91 Z1373 91),(R Z5355 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2336,Z6276,Z2336,Z2336⟩,⟨Z3376,(R (R Z7723 u24 24) u44 44),Z3376,Z3376⟩⟩,⟨⟨Z631,(R (R Z4829 u76 76) u107 107),Z631,Z631⟩,⟨Z1654,Z5560,Z1654,Z1654⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,Z3608⟩,⟨⟨Z780,(R Z4946 u90 90),Z780,Z780⟩,⟨Z1849,Z5688,Z1849,Z1849⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6986 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4263 u90 90),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R u56 Z2049 56),(R Z5858 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3118,(R (R Z7434 u24 24) u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z418 65),(R Z4715 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5375 u90 90) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2407 63),(R Z6360 u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3430,(R Z7761 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4850 u76 76) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5602,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6688,Z2613,Z2613⟩,Z3642⟩,⟨⟨(R u1 Z830 1),(R Z4987 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7072 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3829⟩⟩,⟨⟨⟨Z269,Z4397,Z269,Z269⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6112,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7522 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,(R Z4772 u76 76),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5397 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6432,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3458,Z7848,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4871 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z5625,Z1757,Z1757⟩,⟨Z2661,Z6894,Z2661,Z2661⟩,Z3689⟩,⟨⟨(R u20 Z877 20),(R Z5014 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R Z7130 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5021 u107 107),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5764 u106 106) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7135 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,Z4415,Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5294 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z7541,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4778 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u63 Z1557 63),(R (R Z5404 u90 90) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2485,Z6464,Z2485,Z2485⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R (R Z4879 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u106 106),Z5632,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4019 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5047 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5796 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z7178 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4523,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5342 u90 90) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2295,Z6240,Z2295,Z2295⟩,⟨Z3321,(R Z7647 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z4815 u76 76),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5540,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6529 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩,⟨⟨Z762,Z4931,Z762,Z762⟩,⟨Z1819,(R Z5665 u106 106),Z1819,Z1819⟩,⟨Z2694,Z6951,Z2694,Z2694⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z7302,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4615 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1388 91),(R Z5361 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2346,Z6300,Z2346,Z2346⟩,⟨Z3386,(R (R Z7729 u24 24) u44 44),Z3386,Z3386⟩⟩,⟨⟨Z647,(R (R Z4834 u76 76) u117 117),Z647,Z647⟩,⟨Z1659,(R Z5577 u117 117),Z1659,Z1659⟩,⟨(R Z2586 u54 54),Z6641,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3614⟩,⟨⟨Z800,Z4968,Z800,Z800⟩,⟨Z1855,(R Z5710 u106 106),Z1855,Z1855⟩,⟨(R u126 Z2815 126),Z7010,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5269 u106 106),Z1126,Z1126⟩,⟨Z2067,Z6032,Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7451 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4739 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R (R Z5382 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2423,Z6376,Z2423,Z2423⟩,⟨Z3441,(R Z7766 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z682,(R Z4857 u76 76),Z682,Z682⟩,⟨Z1724,(R Z5610 u106 106),Z1724,Z1724⟩,⟨Z2643,Z6712,Z2643,Z2643⟩,Z3651⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5734 u117 117),Z1894,Z1894⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7084 u24 24),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,(R (R Z5770 u106 106) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2950 121),Z7153,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z294,(R Z4432 u106 106),Z294,Z294⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R (R Z2157 u44 44) u46 46),Z6162,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7568 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4786 u76 76) u90 90),Z493,Z493⟩,⟨(R u91 Z1580 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2495,(R Z6480 u44 44),Z2495,Z2495⟩,Z3509⟩,⟨⟨(R u7 Z725 7),(R Z4887 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5639 u117 117),Z1787,Z1787⟩,⟨(R u56 Z2672 56),(R Z6906 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R Z5195 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5802 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4547,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5346 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6256 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3333,(R (R (R Z7693 u24 24) u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨Z615,(R Z4820 u76 76),Z615,Z615⟩,⟨Z1642,(R Z5546 u106 106),Z1642,Z1642⟩,⟨(R u57 Z2525 57),(R Z6562 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3570⟩,⟨⟨Z771,(R Z4939 u90 90),Z771,Z771⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5670 u106 106),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6973,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4203,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5239,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2033 56),Z5838,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7348 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4643,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1392 91),(R Z5366 u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2388 126),Z6324,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R (R Z7737 u28 28) u44 44),Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z4841 u76 76),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5588 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z6656,Z2602,Z2602⟩,Z3618⟩,⟨⟨(R Z809 u76 76),(R Z4975 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u68 Z1859 68),(R Z5715 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2825,Z7024,Z2825,Z2825⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5275 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z6056,Z2078,Z2078⟩,⟨(R u126 Z3197 126),Z7480,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z444,(R Z4744 u76 76),Z444,Z444⟩,⟨Z1496,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1496,Z1496⟩,⟨(R Z2449 u107 107),Z6400,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3447,(R Z7787 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z699,(R (R Z4862 u76 76) u106 106),Z699,Z699⟩,⟨Z1735,(R Z5615 u106 106),Z1735,Z1735⟩,⟨Z2649,Z6887,Z2649,Z2649⟩,Z3658⟩,⟨⟨(R u65 Z856 65),Z5004,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z5741,Z1908,Z1908⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7107 u24 24),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3975 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),(R Z5032 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,(R Z5777 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2954 121),(R Z7163 u44 44),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z298,Z4443,Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5330 u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,(R (R (R Z4790 u76 76) u90 90) u107 107),Z515,Z515⟩,⟨(R u91 Z1585 91),Z5513,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2501,(R Z6500 u24 24),Z2501,Z2501⟩,Z3519⟩,⟨⟨(R u71 Z740 71),(R (R Z4894 u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,(R Z5653 u106 106),Z1794,Z1794⟩,⟨(R u56 Z2678 56),Z6920,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5199 u90 90) u107 107),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5809 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4564 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2325,Z6269,Z2325,Z2325⟩,⟨Z3372,(R Z7703 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4826 u76 76),Z625,Z625⟩,⟨Z1650,(R Z5554 u107 107),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6576,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩,⟨⟨Z776,(R (R Z4943 u90 90) u107 107),Z776,Z776⟩,⟨Z1846,(R Z5678 u107 107),Z1846,Z1846⟩,⟨Z2731,Z6979,Z2731,Z2731⟩,Z3776⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4245,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨(R u56 Z2044 56),Z5845,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3115,Z7389,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,(R Z5371 u90 90),Z1447,Z1447⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3424,(R Z7754 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z663,(R (R Z4845 u76 76) u117 117),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5598 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6677,Z2610,Z2610⟩,Z3633⟩,⟨⟨(R u1 Z817 1),Z4983,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1863 68),(R (R Z5721 u107 107) u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7042 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3826⟩⟩,⟨⟨⟨Z265,(R Z4383 u106 106),Z265,Z265⟩,⟨(R u7 Z1148 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z6092,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7517 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z452,(R Z4749 u76 76),Z452,Z452⟩,⟨(R u126 Z1530 126),(R Z5392 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6416,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3454,Z7840,Z3454,Z3454⟩⟩,⟨⟨Z703,(R (R Z4868 u76 76) u107 107),Z703,Z703⟩,⟨Z1750,(R Z5620 u107 107),Z1750,Z1750⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,Z3671⟩,⟨⟨Z871,Z5010,Z871,Z871⟩,⟨(R Z1922 u117 117),(R (R Z5754 u106 106) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R Z7124 u24 24) u44 44),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4004 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28),(R Z5038 u117 117),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28)⟩,⟨Z1976,(R Z5789 u107 107),Z1976,Z1976⟩,⟨(R u121 Z2958 121),(R Z7169 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4472,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5336 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2285,Z6224,Z2285,Z2285⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4794 u76 76) u90 90),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1606,(R Z5523 u107 107),Z1606,Z1606⟩,⟨Z2507,(R (R Z6520 u24 24) u44 44),Z2507,Z2507⟩,Z3528⟩,⟨⟨(R u71 Z748 71),Z4924,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5659 u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 Z2683 56),Z6929,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4095,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1073 u117 117),(R Z5206 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),(R Z5819 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4583 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1375 91),(R Z5356 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2339,(R Z6280 u44 44),Z2339,Z2339⟩,⟨Z3380,(R Z7724 u24 24),Z3380,Z3380⟩⟩,⟨⟨Z632,(R Z4830 u76 76),Z632,Z632⟩,⟨Z1655,Z5561,Z1655,Z1655⟩,⟨Z2576,Z6600,Z2576,Z2576⟩,Z3609⟩,⟨⟨Z787,(R Z4947 u90 90),Z787,Z787⟩,⟨(R u68 Z1851 68),(R Z5689 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6993 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4268 u90 90),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1118,(R Z5254 u117 117),Z1118,Z1118⟩,⟨Z2052,(R Z5864 u117 117),Z2052,Z2052⟩,⟨Z3119,(R Z7439 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z421 65),(R Z4734 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5376 u90 90) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),(R Z6362 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3433,(R Z7762 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4851 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5604 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6700 u44 44),Z2619,Z2619⟩,Z3644⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z5727,Z1874,Z1874⟩,⟨(R u63 Z2836 63),Z7075,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3830⟩⟩,⟨⟨⟨Z270,(R Z4405 u117 117),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5288 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7526 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z461,(R (R Z4774 u76 76) u106 106),Z461,Z461⟩,⟨(R u126 Z1542 126),(R Z5398 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6440,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3469⟩,⟨⟨(R u7 Z710 7),(R (R Z4874 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u106 106),Z5626,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩,Z3691⟩,⟨⟨(R u20 Z878 20),(R Z5015 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1928,(R (R Z5759 u106 106) u107 107),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7131 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5022 u107 107),Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5766 u106 106),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7136 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,Z4424,Z291,Z291⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3210 126),Z7544,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4779 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u63 Z1562 63),(R Z5406 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2487,Z6468,Z2487,Z2487⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R Z4881 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5633,Z1765,Z1765⟩,⟨(R u56 Z2667 56),Z6900,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4041 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5049,Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z5797 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7190,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4527,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5343 u90 90) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,⟨Z3323,(R Z7650 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4816 u76 76) u106 106),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1637,(R (R Z5542 u106 106) u107 107),Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R Z6532 u24 24),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3566⟩,⟨⟨Z765,(R Z4933 u117 117),Z765,Z765⟩,⟨Z1821,(R Z5666 u106 106),Z1821,Z1821⟩,⟨Z2695,Z6953,Z2695,Z2695⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5235,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2023 71),(R Z5828 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7303 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4623,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 Z1389 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2377 126),Z6304,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7730 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z649,(R Z4836 u76 76),Z649,Z649⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2593,Z6644,Z2593,Z2593⟩,Z3615⟩,⟨⟨(R Z805 u76 76),(R Z4969 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1856,(R Z5711 u106 106),Z1856,Z1856⟩,⟨(R u126 Z2816 126),Z7016,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5270 u106 106),Z1127,Z1127⟩,⟨Z2069,Z6040,Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7452 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4741 u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5383 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2429,Z6382,Z2429,Z2429⟩,⟨Z3443,(R Z7767 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R (R Z4859 u76 76) u106 106) u107 107),Z684,Z684⟩,⟨Z1726,(R Z5611 u106 106),Z1726,Z1726⟩,⟨Z2645,Z6884,Z2645,Z2645⟩,Z3653⟩,⟨⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7085 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5027 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z5772 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z7156,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,(R Z4433 u107 107),Z295,Z295⟩,⟨Z1210,(R Z5308 u117 117),Z1210,Z1210⟩,⟨(R (R Z2159 u44 44) u46 46),Z6164,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7578 u24 24) u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z497,(R (R Z4787 u76 76) u90 90),Z497,Z497⟩,⟨Z1581,Z5509,Z1581,Z1581⟩,⟨Z2498,Z6484,Z2498,Z2498⟩,Z3510⟩,⟨⟨(R u71 Z733 71),(R Z4889 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5643 u117 117),Z1788,Z1788⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6907 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4059 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,(R Z5196 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5347 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6260,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,(R (R Z7694 u24 24) u28 28),Z3335,Z3335⟩⟩,⟨⟨Z620,(R Z4821 u76 76),Z620,Z620⟩,⟨Z1643,(R Z5549 u106 106),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6564 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨Z772,(R Z4940 u90 90),Z772,Z772⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5674 u107 107),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6975,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5240,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2036 56),(R Z5839 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7357 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z387,(R Z4659 u117 117),Z387,Z387⟩,⟨(R u91 Z1393 91),(R Z5367 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2390 126),Z6328,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z7743 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z4842 u76 76),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5589 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6661,Z2605,Z2605⟩,Z3619⟩,⟨⟨(R Z810 u76 76),Z4977,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u68 Z1860 68),(R Z5717 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2826 56),Z7025,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),(R Z6060 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3198 126),(R Z7491 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z446,(R Z4745 u76 76),Z446,Z446⟩,⟨Z1497,(R (R Z5388 u90 90) u107 107),Z1497,Z1497⟩,⟨(R (R Z2450 u107 107) u127 127),Z6404,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3449,(R Z7808 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z700,(R (R Z4863 u76 76) u106 106),Z700,Z700⟩,⟨Z1736,(R Z5617 u107 107),Z1736,Z1736⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,Z3663⟩,⟨⟨Z859,Z5006,Z859,Z859⟩,⟨Z1919,Z5745,Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z7118 u24 24) u28 28),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z5034,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,(R (R Z5779 u106 106) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z7164,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4447,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5331 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,Z6200,Z2207,Z2207⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4791 u76 76) u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1590 91),Z5519,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2503,(R Z6508 u24 24),Z2503,Z2503⟩,Z3522⟩,⟨⟨(R u71 Z742 71),(R Z4896 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R Z5654 u107 107),Z1797,Z1797⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6923,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4083 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,(R Z5200 u90 90),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7250 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4567 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R (R Z5353 u90 90) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3373,(R (R Z7714 u24 24) u44 44),Z3373,Z3373⟩⟩,⟨⟨Z628,(R Z4827 u76 76),Z628,Z628⟩,⟨Z1652,(R Z5557 u107 107),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩,⟨⟨Z777,(R Z4944 u90 90),Z777,Z777⟩,⟨Z1847,Z5682,Z1847,Z1847⟩,⟨Z2732,Z6981,Z2732,Z2732⟩,Z3778⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4247,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R u56 Z2046 56),(R Z5848 u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3116,(R Z7401 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z398 1),(R Z4695 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1461,Z1461⟩,⟨Z2402,Z6342,Z2402,Z2402⟩,⟨Z3425,(R (R Z7759 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z673 u30 30),(R Z4847 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5599 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6680,Z2611,Z2611⟩,Z3635⟩,⟨⟨(R u1 Z823 1),Z4985,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z5723 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 Z2832 56),(R Z7064 u44 44),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3827⟩⟩,⟨⟨⟨Z267,(R Z4387 u107 107),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5283 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R (R Z7518 u24 24) u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z453,(R (R Z4768 u76 76) u90 90),Z453,Z453⟩,⟨(R u126 Z1535 126),(R (R Z5393 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,⟨Z3455,(R Z7843 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z704,(R (R Z4869 u76 76) u107 107),Z704,Z704⟩,⟨Z1751,(R (R Z5621 u107 107) u117 117),Z1751,Z1751⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,Z3675⟩,⟨⟨Z873,(R (R Z5012 u106 106) u107 107),Z873,Z873⟩,⟨(R Z1923 u117 117),(R (R Z5755 u106 106) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2933 57),(R Z7126 u24 24),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4007 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28),Z5040,(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28),(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28)⟩,⟨Z1977,(R Z5790 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z7172,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4475 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6226,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z547,(R (R (R Z4795 u76 76) u90 90) u117 117),Z547,Z547⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5527,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6521 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u71 Z749 71),(R Z4927 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5661,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6931,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4099,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u117 117),Z5223,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7255 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4591 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1376 91),(R Z5357 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3382,(R Z7725 u24 24),Z3382,Z3382⟩⟩,⟨⟨Z635,(R Z4831 u76 76),Z635,Z635⟩,⟨Z1656,(R Z5562 u117 117),Z1656,Z1656⟩,⟨(R Z2581 u54 54),Z6632,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3610⟩,⟨⟨Z788,(R (R Z4948 u90 90) u117 117),Z788,Z788⟩,⟨Z1852,Z5691,Z1852,Z1852⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨Z194,(R (R Z4275 u90 90) u106 106),Z194,Z194⟩,⟨Z1123,Z5260,Z1123,Z1123⟩,⟨Z2057,Z5878,Z2057,Z2057⟩,⟨Z3120,(R Z7445 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4735 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5377 u90 90) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),(R Z6364 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3434,(R (R Z7763 u28 28) u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4852 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5606,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6705,Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7077,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3831⟩⟩,⟨⟨⟨Z287,(R Z4407 u117 117),Z287,Z287⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6124,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),(R Z7528 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z462,(R (R Z4775 u76 76) u107 107),Z462,Z462⟩,⟨(R u126 Z1546 126),(R (R Z5399 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6448,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3470⟩,⟨⟨(R u7 Z713 7),(R Z4876 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u106 106),Z5627,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,Z3696⟩,⟨⟨(R u20 Z879 20),(R Z5016 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1931,(R Z5761 u106 106),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z7132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29201 ok29201)
