import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s33942 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 8191075019440519381000) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 6125057710773940551712) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 1138774) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 1071931485487562760) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 7674737337554715590692) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1117012563415990362) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1035940071327055948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 5903633724897170210836) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227913) (lf 107764488273988) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875817996) (lf 12214255656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557171377) (lf 936857581996605510) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101313232) (lf 1044923084546768918) (lf 15101313232) (lf 15101313232)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 136352327729216) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 7231871349203642138632) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407546245323) (lf 7674638256163890004000) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 918813498284261508) (lf 15704342539) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 900822185827434554) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1044916486805815308) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 891813892429758502) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 105563585773596) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276715) (lf 1053968763756265558) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691900407449987498056) (lf 693635712381304852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3424537) (lf 891817185730150462) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 1008906378532012072) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 7305541231908302716936) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 828755799991205910) (lf 15772442819) (lf 15772442819)) (lf 3440973))) (node (node (node (lf 4630814725) (lf 900805696709787676) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 14630469718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 7674638242969750470664) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 909815091565248544) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 900822189384204346) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 9150485886046581620800) (lf 3691405331) (lf 3691405331)) (node (lf 114912858317001) (lf 693631314334793740) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712122552) (lf 828759099868315690) (lf 16712122552) (lf 16712122552))) (node (node (lf 2214764553) (lf 7527136358968959959068) (lf 2214764553) (lf 2214764553)) (node (lf 35738356211743) (lf 101165137043478) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321755) (lf 7231871355800711905300) (lf 6510321755) (lf 6510321755)) (node (lf 3326247) (lf 936859779073704010) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 1117002666804314152) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 666607517547266056) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040516) (lf 7305793441184017317910) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178845))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 1053937981793255562) (lf 136354743648356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052440094493458500) (lf 7674728314962298044424) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 202317522141232) (lf 7010528450110397169700) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10805715085) (lf 1035937874518523976) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 1026930672914841672) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794259) (lf 1044928581433901068) (lf 1794259) (lf 1794259)) (node (lf 15973728446) (lf 127555698294832) (lf 15973728446) (lf 15973728446))) (node (node (lf 102814874558611) (lf 9150503880653881835548) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 127554355683364) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1044949472692011028) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 106113677893777) (lf 1117015860944044072) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1044917586049024008) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 6125039693076896153626) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 6272631650169745866760) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 738678305724858400) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 15033171975) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1026920777310191670) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 6051198665889813790732) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1044949473765752868) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8634058123372137234508) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151126) (lf 828744804740546580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 999907981276201030) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638235) (lf 13690830888) (lf 103914654638235) (lf 103914654638235)) (node (lf 869299194305118384) (lf 114357464399952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3211591))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 123158724870216) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560226109437932765320) (lf 747672310840082440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411962027) (lf 936849888300892192) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 16644137080) (lf 647185) (lf 647185)) (node (lf 401449) (lf 9150485882748046737466) (lf 401449) (lf 401449)) (node (lf 16040714439) (lf 6493929530858903093260) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 9150593986731289870426) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 50033349713947) (lf 828750302298767380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 891820484265033796) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 900822184887795752) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1044912088490803208) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 7305703369191469744150) (lf 55531981545509) (lf 55531981545509)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 327691) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 15704342614) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8781442887394336833544) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 999887084515426336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 1116994971498381370) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 1026926274868330560) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 6493974566855176880140) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007675) (lf 1044931881982099498) (lf 1007675) (lf 1007675))) (node (node (lf 1261056276323024916) (lf 7527172387765978988572) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691405487) (lf 127553416159254) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321693) (lf 828759098391920660) (lf 6510321693) (lf 6510321693)) (node (lf 3457321) (lf 127557308186704) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 1026932871938015272) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 5903633718300100444168) (lf 15369576645) (lf 15369576645)) (node (lf 1062977070777794724) (lf 7674737329858134196246) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375457))) (node (node (node (lf 1122313) (lf 12214951990) (lf 1122313) (lf 1122313)) (node (lf 3288686629) (lf 7379535399074901999670) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323595) (lf 7453376393276635529224) (lf 130306155323595) (lf 130306155323595)) (node (lf 958563) (lf 7010555471708161441828) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 1117002668079775816) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 8265123239698251857992) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 882806691430170636) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 891809489148756016) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1035913683047989276) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 101166479269930) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 6125012669280108625942) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 864779649745649808) (lf 105565330604086) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 7305604282303086018568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7674566195271317061658) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 7231862342004387381256) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925227) (lf 828753601639006240) (lf 1925227) (lf 1925227))) (node (node (lf 5167620109) (lf 15301640199) (lf 5167620109) (lf 5167620109)) (node (lf 12819243183) (lf 8412697182392592056374) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 828743704692031500) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 828759099599880230) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 10469310492) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150593979034708475980) (lf 1531963) (lf 1531963)) (node (lf 6510288983) (lf 675621313871790100) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 127556906319946) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638229) (lf 15301640232) (lf 103914654638229) (lf 103914654638229)) (node (lf 869298094524989600) (lf 5534653800828964536328) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 6494001593950499291158) (lf 7181492323) (lf 7181492323)) (lf 3342663))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 828755799051681800) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 7305793446681575456800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 918834388602028086) (lf 1302673) (lf 1302673)) (node (lf 12886352046) (lf 8412697184591615311930) (lf 12886352046) (lf 12886352046)) (node (lf 5436465225) (lf 675616915825278988) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 7674728331454972461094) (lf 2039929) (lf 2039929))) (node (node (lf 100066162565254) (lf 128653330300956) (lf 100066162565254) (lf 100066162565254)) (node (lf 855786745484361882) (lf 936823497538797576) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 720657310145576980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 1044949475913236548) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 105558888153128) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 6051198663690790535176) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425541) (lf 855785094336987158) (lf 128108474425541) (lf 128108474425541)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 105562176487464) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732491784) (lf 126458467762266) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8634058123378647646346) (lf 101164197281800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 6494001601647080685604) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 1008911878707740736) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 8486484164185122619456) (lf 34638307680295) (lf 34638307680295)) (node (lf 941365585509941392) (lf 720652912099065868) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1933500) (lf 882798991359115306) (lf 1933500) (lf 1933500))) (node (node (lf 1269787) (lf 8412616103305648078876) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 792721503602212896) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 936849887495585812) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 6509830173) (lf 123151745466408) (lf 6509830173) (lf 6509830173)) (node (lf 13758931077) (lf 6493929528659879837704) (lf 13758931077) (lf 13758931077)) (node (lf 65427854647335) (lf 909809594007109654) (lf 65427854647335) (lf 65427854647335)) (lf 3490145))) (node (node (node (lf 4899282953) (lf 12886040640) (lf 4899282953) (lf 4899282953)) (node (lf 164929965735972) (lf 7379562420672666271798) (lf 164929965735972) (lf 164929965735972)) (node (lf 130306155323589) (lf 1044943974328483848) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 792723700276658212) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1117004867103031372) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 9150566955237920948296) (lf 135802102669463) (lf 135802102669463)) (node (lf 14094467220) (lf 127555697999884) (lf 14094467220) (lf 14094467220)) (node (lf 3350935) (lf 999895880608448560) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 8634058096983858167836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 101166881923120) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555735073) (lf 6051252714582900473878) (lf 53332555735073) (lf 53332555735073)) (lf 3375425)) (node (node (lf 1008911880453079184) (lf 119858981978166) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 6125039683181291503624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 828752501724708890) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 6778331173) (lf 123158187999296) (lf 6778331173) (lf 6778331173)) (node (lf 128107132035271) (lf 738665111585325064) (lf 128107132035271) (lf 128107132035271)) (node (lf 13355992209000575549482) (lf 765699903489130528) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 112710479126669) (lf 15436144742) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 792724799788285990) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 1008892084880736284) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909018) (lf 1053962166686400598) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769417) (lf 6272586620770541846548) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 15570763864) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228692) (lf 837769590141796392) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033746499) (lf 6124949611188743929864) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 747680007421476886) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 10470121500) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 125358016593996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 7010555456314998652936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 7674737335355692335136) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 1008906381149601846) (lf 1433739) (lf 1433739)) (node (lf 12886352016) (lf 7527172407557188288576) (lf 12886352016) (lf 12886352016)) (node (lf 5436448785) (lf 828747003226963980) (lf 5436448785) (lf 5436448785)) (node (lf 206716307144792) (lf 936839987864404006) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5972877333) (lf 8412535038512355262492) (lf 5972877333) (lf 5972877333)) (node (lf 105565801365660) (lf 720652914045222924) (lf 105565801365660) (lf 105565801365660)) (node (lf 122060489244826) (lf 738671708655091732) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211559) (lf 8191291226307494019142) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1008916274136809512) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 828743704423596040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 101165136805910) (lf 130307766132933) (lf 130307766132933)) (lf 3391835))) (node (node (node (lf 73735) (lf 9060401192) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132727140427) (lf 855758701897170952) (lf 51132727140427) (lf 51132727140427)) (node (lf 1076488969238724782) (lf 7453232293481722200100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288604689) (lf 109960491614280) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 8412634141893413404744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 747674509863337996) (lf 1728595) (lf 1728595)) (node (lf 16040845503) (lf 882806693846089776) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 792723702222815268) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 7674737328758622568468) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 1026940568519524392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 999881586957287446) (lf 131407277777123) (lf 131407277777123)) (lf 3391845))) (node (node (node (lf 900799099506311300) (lf 13691347020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 8486403093894271664182) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 8191291192222633558024) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007699) (lf 936849888569327652) (lf 1007699) (lf 1007699))) (node (node (lf 3422724115) (lf 125353386082390) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 909804096448970764) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 127556101013566) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 8634085118581622439964) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 114361558278224) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600452128) (lf 7010483406417541988374) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506497)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7231844327605877866504) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1044928582373425178) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 12482953274) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1044923083607244808) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 6493992592248802672672) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 352267) (lf 14630469639) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 5534689831825006821388) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 891802892078989348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8265123241897275113548) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 6051207677487115059220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 127556503666756) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 12482723880) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171361) (lf 936857582399258694) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101313184) (lf 8781370837496880168982) (lf 15101313184) (lf 15101313184)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 112163608428616) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 7305658325498614562824) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407546245291) (lf 792721501253402656) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 918820095555379338) (lf 15704612970) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288719401) (lf 8043681238323460374586) (lf 3288719401) (lf 3288719401)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 909828290939273254) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691241495) (lf 109961632350236) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 8412724223781565628506) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 6051252713483388846100) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 936853182003937342) (lf 3490073) (lf 3490073))) (node (node (lf 2214846491) (lf 1035927976698888232) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 7453115184498247565320) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 765694405930991638) (lf 15772442787) (lf 15772442787)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 918820095219302428) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 15033172054) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 792708307113869320) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 8191264183819008819232) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 981886982677020730) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 8043699256020504772672) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 6051252709085342334988) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708339384) (lf 7453277332776530870314) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5972959253) (lf 8043645193033766928412) (lf 5972959253) (lf 5972959253)) (node (lf 96111964126363120197550110) (lf 101165137092630) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869901) (lf 7674593213570546450452) (lf 6241869901) (lf 6241869901)) (node (lf 3375401) (lf 999910174259609674) (lf 3375401) (lf 3375401))) (node (node (lf 14966579355) (lf 112155958018088) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 8191020976244990836744) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040484) (lf 7453367393773962166294) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277151))) (node (node (node (lf 1237127) (lf 128652189450280) (lf 1237127) (lf 1237127)) (node (lf 1053944579064422538) (lf 128658296356966) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12249052440094493458444) (lf 882780299661443080) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 202317522141232) (lf 765702102512386084) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879456909) (lf 1053952273028038728) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 1035937872303800392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 828759097855049740) (lf 1728707) (lf 1728707)) (node (lf 135255903944894) (lf 7305793455477668479024) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120407060603027) (lf 981870486714236956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 127554489901094) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 999880487445659668) (lf 14967070879) (lf 14967070879)) (lf 3440955)) (node (node (lf 123705863938193) (lf 1035953265466703912) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 8781325793804024987656) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 6272613645666841002010) (lf 131407277777063) (lf 131407277777063)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 6493992579054663139336) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 8191093047033168429088) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 15033491552) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 1035927976699150390) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 6124985642184786214924) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 999889283538681892) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 8412724216084984234060) (lf 16644513974) (lf 16644513974)) (node (lf 103367511405016791359471638) (lf 7305586274501646270484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 127556637884486) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 704552) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 127557308424272) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6913040483) (lf 7674584207470803320854) (lf 6913040483) (lf 6913040483)) (lf 3227975))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 125357748158536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044945627757707400) (lf 8191102041038283653128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411765419) (lf 101165807894560) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 837769595577647158) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532529) (lf 981886979388653626) (lf 532529) (lf 532529)) (node (lf 16040845519) (lf 7231799293808627335180) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 127555698212902) (lf 2023655) (lf 2023655))) (node (node (lf 819742003734659206) (lf 123155772080156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 8634103167064992415834) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961290) (lf 7231844334202947633172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 8191246189211708604484) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1026922976333217832) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245797105732) (lf 7674638250666331865110) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 1138728) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508196) (lf 16643981398) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 882806691161735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 127554086961184) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187857) (lf 900825487650652224) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1035933474257289280) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 7231844329804901122060) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007709) (lf 909828291207708714) (lf 1007709) (lf 1007709))) (node (node (lf 1261056275651919880) (lf 900805693153017884) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691405471) (lf 765696606900404250) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 7305703368091958116372) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 1071984268622544976) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 1035940071326973992) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 6051207670890045292552) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 891795195497594902) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 4899020805) (lf 12483354682) (lf 4899020805) (lf 4899020805)) (node (lf 3288686605) (lf 7527109351664846848054) (lf 3288686605) (lf 3288686605)) (node (lf 130305886871749) (lf 7674737322161552801800) (lf 130305886871749) (lf 130305886871749)) (node (lf 958547) (lf 7305703376888051138596) (lf 958547) (lf 958547))) (node (node (lf 14026940553) (lf 981896878281670732) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 8412697192288196706376) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161584277) (lf 909828289194442764) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 936845485422542896) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 8265123215508996046876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 909820591069544490) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 828747003898052630) (lf 53332690018337) (lf 53332690018337)) (lf 3277119)) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 7674539163777948139528) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 720660608680460314) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 7305649318299359805448) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 7674593220167616217120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 15301927012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8634058111277509328950) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 7305703377987562766374) (lf 991349) (lf 991349))) (node (node (lf 1946329093) (lf 864776894657396764) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 9150639015030982262860) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 8781325800401094754324) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 114361558040656) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 15435874344) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 5682227753418909384712) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 828753600967917590) (lf 15504023779) (lf 15504023779)) (lf 3424585))) (node (node (node (lf 872488965) (lf 9060401163) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 13690912844) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979623499) (lf 7674611221371986198536) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 7674728328156437577760) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 918834388870463542) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 8634058113476532584506) (lf 11879694480) (lf 11879694480)) (node (lf 6510223439) (lf 6051225687487578062860) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 882796792335859750) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 819742003734659206) (lf 136349911810076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559227) (lf 74775045799944) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 6125057704176870785044) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 999906875724726340) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 981890277923356712) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 6124985639985762959368) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425509) (lf 891813891356016662) (lf 128108474425509) (lf 128108474425509)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 109960223064104) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 999900281473581064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 828753601907441700) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 1116998269764829248) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 918844280918343752) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 738667310608580620) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577847519) (lf 891806190613872682) (lf 16577847519) (lf 16577847519))) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575607) (lf 936836691678330912) (lf 12953575607) (lf 12953575607)) (node (lf 105784551419033653416149022) (lf 101165002588180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440941)) (node (node (lf 53328528777233) (lf 126450683002920) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 828744803935240200) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219142) (lf 1044946174291296278) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 13422878792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 164929965735948) (lf 7527172402059630149686) (lf 164929965735948) (lf 164929965735948)) (node (lf 114912724033677) (lf 7674755336560062316552) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 8191147092427720228900) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 119855827861590) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 8412724213885960978504) (lf 105015642841255) (lf 105015642841255)) (node (lf 14094467220) (lf 882782498684698636) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 127555160703024) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 9150566931048665137180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 936845487368699952) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 6125039690877872898070) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 1008911880453062800) (lf 123157516910646) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035937878814244998) (lf 6493974564656153624584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 738675007189975066) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260783)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 11074289796) (lf 125357211287616) (lf 11074289796) (lf 11074289796)) (node (lf 114912455614601) (lf 1044925282630533128) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355992209000575352874) (lf 828759099197227040) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 112710479093893) (lf 15436177510) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 8634112154473037873206) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 1044931881713664038) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 1116978477548240924) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104749883086422042) (lf 1026943867054456918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288969) (lf 7231817312605183361044) (lf 6510288969) (lf 6510288969)) (node (lf 3227927) (lf 130854232637528) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228684) (lf 900819985864507432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 6272523563778688778248) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 8191102048734865047574) (lf 15772475619) (lf 15772475619)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 819740903148535836) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 7231916385199915925512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 891800693055733792) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 900825484362317888) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7231817308207136849932) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 1044949473899970598) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214780937) (lf 7379535384781250838556) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 792710508083281932) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 1044925283435839508) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227943) (lf 1044949476047454278) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1026930672914726952) (lf 12819112095) (lf 12819112095)) (node (lf 13490495683) (lf 7231790284410349322248) (lf 13490495683) (lf 13490495683)) (node (lf 130307766132901) (lf 999900282413105174) (lf 130307766132901) (lf 130307766132901)) (lf 3440987))) (node (node (node (lf 188423) (lf 123154362794024) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 128657893703776) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 8191210127429340741640) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 7674593222366639472676) (lf 7449747505) (lf 7449747505))) (node (node (lf 5436088337) (lf 981894679258415176) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 9150503904843137646664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107619411) (lf 1044926382410612748) (lf 6107619411) (lf 6107619411)) (node (lf 16510730462) (lf 891813893100847152) (lf 16510730462) (lf 16510730462))) (node (node (lf 87421711769747) (lf 8412634117704157593628) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 792723702625468452) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 891794095985967124) (lf 15101321435) (lf 15101321435)) (lf 3408183)) (node (node (lf 106113677910173) (lf 1035947767908483112) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 7674521149379438624776) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 127553415872534) (lf 128108608643271) (lf 128108608643271)) (lf 3424613))) (node (node (node (lf 109960357789828) (lf 704519) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719399) (lf 8633977046484216512566) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1044949471886704648) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007667) (lf 101166076330020) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 126452897726550) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 9150611991234194735176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 936825694213242892) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 9150593952646429409308) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 114361558327376) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738332016672) (lf 7674566193072293806102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522881)) (node (node (lf 3422855203) (lf 136351656640566) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453701) (lf 7305631303900850290696) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 101165405241370) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473))))) (node (node (node (node (node (lf 548871) (lf 3506545) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 119859250413626) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 8781370829800298774536) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117020816129425608) (lf 7453223284083444187168) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 981884780365398070) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 5682263784414951669772) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 936838888352776228) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 8412697194487219961932) (lf 12886417590) (lf 12886417590)) (node (lf 65426780905495) (lf 6124994653782087483412) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 936857586492899398) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 12885426216) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 936859781019861066) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709957996704) (lf 6125057705276382412822) (lf 123709957996704) (lf 123709957996704)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 15302172804) (lf 13422477384) (lf 15302172804) (lf 15302172804)) (node (lf 128107132035209) (lf 7453232278088559411208) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900334283) (lf 1044931881311010848) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 918820095354028164) (lf 16643981319) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477615) (lf 8265042167208377647162) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 6051207673089068548108) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 936849888703545382) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 112160655638556) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 8486511200076538052698) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398212635) (lf 6125039689778361270292) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162395) (lf 127556100227134) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 1053942375476805672) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 7674476113383164837896) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 828759098526138390) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 15301640278) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 8191147077034557440008) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 936836689329520672) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 1008908580441292858) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8265060184905422045248) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 6125039685380314759180) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007723) (lf 7674638261661448142890) (lf 1007723) (lf 1007723))) (node (node (lf 5972860937) (lf 8265006121918684200988) (lf 5972860937) (lf 5972860937)) (node (lf 11732412989545260630046) (lf 936831193717538838) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869853) (lf 747678907909849108) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 127556905533514) (lf 3408169) (lf 3408169))) (node (node (lf 12819095703) (lf 981896874993221672) (lf 12819095703) (lf 12819095703)) (node (lf 13758963909) (lf 1044916486537379848) (lf 13758963909) (lf 13758963909)) (node (lf 1044961022799544484) (lf 7674728322658879438870) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 1053944578863022218) (lf 136354877866086) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249052440094493409292) (lf 8191237149027105013768) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 24696717360) (lf 1044928583044513828) (lf 24696717360) (lf 24696717360))) (node (node (lf 14026940557) (lf 1053952273296474184) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 1053952271081717832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 792710506137124876) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 882802289893998640) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 1008892084881113116) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 792727000757698602) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926708908190) (lf 127553281654804) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473723)) (node (node (lf 123708011454621) (lf 1053967664244621352) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 5903651732698609958920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 7231844337501482516506) (lf 135805324288199) (lf 135805324288199)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 128655343566906) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 828752500516749320) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093896) (lf 1044925284241145888) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1116992771199778870) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 6272559594774731063308) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 127554355396644) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1117021359509012586) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 8486511192379956658252) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 7453160227091591118868) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 936859785516154954) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 14630469672) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305052832) (lf 15570264152) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 738672808166719510) (lf 7181475939) (lf 7181475939)) (lf 3260743))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 126457259802696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747592) (lf 1044926382142177288) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207851638955) (lf 127555698163744) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 864791193073483830) (lf 1187979) (lf 1187979)) (node (lf 4362477609) (lf 1008908577555529786) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 7453160222693544607756) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 1071957877524906022) (lf 2023607) (lf 2023607))) (node (node (lf 86871553228934) (lf 125354795368476) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844155546) (lf 8634103170363527299168) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961242) (lf 7305631310497920057364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293467) (lf 1044943978355015748) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1053944574500093992) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 5682263782215928414216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245797105700) (lf 792716003695263766) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 100064618266664) (lf 11074117765) (lf 11074117765)) (node (lf 1333088032240467976) (lf 123159932829786) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8634004080183119200394) (lf 891813890416492552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 1071944679627096096) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1140957193) (lf 900825487919087680) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 8265123235300205346880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 7305631306099873546252) (lf 123709085524113) (lf 123709085524113)) (node (lf 208915397509212) (lf 101166478983210) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1261056276323024904) (lf 8043681221830785957916) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12953575611) (lf 101165405528090) (lf 12953575611) (lf 12953575611)) (node (lf 12839366271999406604316) (lf 7674638249566820237332) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3195179) (lf 127558247759960) (lf 3195179) (lf 3195179))) (node (node (lf 2214846493) (lf 1117004865827602472) (lf 2214846493) (lf 2214846493)) (node (lf 125907571875973) (lf 6124994647185017716744) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 1044943975268007958) (lf 56631493189671) (lf 56631493189671)) (lf 3440993))) (node (node (node (lf 2751602697) (lf 12483387450) (lf 2751602697) (lf 2751602697)) (node (lf 2885984269) (lf 8264979114614571089974) (lf 2885984269) (lf 2885984269)) (node (lf 112713566560397) (lf 891787498916200456) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 7453277329477995986980) (lf 958515) (lf 958515))) (node (node (lf 11879587985) (lf 1008918475777507404) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 8486484168583169130568) (lf 101717107859607) (lf 101717107859607)) (node (lf 1720516) (lf 936849886958714892) (lf 1720516) (lf 1720516)) (node (lf 3318163) (lf 8191291214212866113584) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 8412697168098940895260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 936842188833816618) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 7453178242589612261398) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 1008911880453079196) (lf 112162400469046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486189767) (lf 693629115311538184) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 6272631660065350516762) (lf 135805726941351) (lf 135805726941351)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 12885606464) (lf 2751766563) (lf 2751766563)) (node (lf 128106595147973) (lf 7453223270889304653832) (lf 128106595147973) (lf 128106595147973)) (node (lf 58830516477995) (lf 747685504979615776) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 86321394720901) (lf 15301640203) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 7453277330577507614758) (lf 958565) (lf 958565))) (node (node (lf 1243008891726479364) (lf 918820090991149084) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 1008926169741606998) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 6051225691885624573972) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 127557308973136) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 15704342568) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 5903588682303826657288) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7305658333195195957270) (lf 15772459235) (lf 15772459235)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 85771235426332) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 119860458373196) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 765686709349597192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 882793493800976416) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 100064618528822) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 8412724206189379584058) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 6125012663782550487052) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161204) (lf 7674737338654227218470) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214780949) (lf 7527091322972686172188) (lf 2214780949) (lf 2214780949)) (node (lf 12685107357) (lf 666609718516678668) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 6493992585651732906004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 127556502880324) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 1008911876090232872) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 6272559592575707807752) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681093) (lf 909828289865531414) (lf 130307497681093) (lf 130307497681093)) (lf 3178841))) (node (node (node (lf 13221798021) (lf 109960491499560) (lf 13221798021) (lf 13221798021)) (node (lf 7181131819) (lf 136354072559706) (lf 7181131819) (lf 7181131819)) (node (lf 1679437) (lf 127555697967112) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7010510435711887654948) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 918844284475113544) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 8043699260418551283784) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008921229322158224) (lf 1044925282898968588) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577847487) (lf 127554758049834) (lf 16577847487) (lf 16577847487))) (node (node (lf 85231410240267290920763402) (lf 918820091662532636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 87968782680096) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 127555698065428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325)) (node (node (lf 53330676293661) (lf 136347495612456) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 7010438362724686807048) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219110) (lf 936831191771381782) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539297))) (node (node (node (lf 79174032212100) (lf 13422911560) (lf 79174032212100) (lf 79174032212100)) (node (lf 164929965686796) (lf 900819986804178998) (lf 164929965686796) (lf 164929965686796)) (node (lf 130306155323533) (lf 909801897425715208) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 1044931881579446308) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 119856096297046) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8486511190180933402696) (lf 105015642742935) (lf 105015642742935)) (node (lf 1605780) (lf 7674737324360576057356) (lf 1605780) (lf 1605780)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 936845487771353136) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517712) (lf 6493974572352735019030) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 828750301493461000) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8781695141208057757862) (lf 828753601236353050) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 15302172834) (lf 126456722931776) (lf 15302172834) (lf 15302172834)) (node (lf 128106595147913) (lf 6494001586253917896712) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992207350703931434) (lf 7231916398394055458848) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 702640716170477700) (lf 15704342535) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 7379562422871689527354) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 666609716570521612) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 1035951066443415638) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967257) (lf 7305604288900155785236) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 127558248497246) (lf 3277079) (lf 3277079))) (node (node (lf 846763051944411276) (lf 918834384642424872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 6493884492663606050824) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1044926383081701398) (lf 15504007363) (lf 15504007363)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 128656551526476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 7305703361494888349704) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1044943975939096608) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8043681241621995257920) (lf 3959873587) (lf 3959873587)) (node (lf 5436416017) (lf 7305604284502109274124) (lf 5436416017) (lf 5436416017)) (node (lf 16712122600) (lf 999890383050309670) (lf 16712122600) (lf 16712122600))) (node (node (lf 5972959255) (lf 8412553052910864777244) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 792710508485935116) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 6494001592850987663380) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260711) (lf 999907975236354118) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 1035937872303685672) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 7305577260705321746440) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 127555698081814) (lf 128108474179749) (lf 128108474179749)) (lf 3473755))) (node (node (node (lf 319495) (lf 125353386082344) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 136354475212896) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 7305793433487435923464) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963152) (lf 747687704002871332) (lf 24696963152) (lf 24696963152))) (node (node (lf 5436219409) (lf 1008916276754251848) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 981894675970048072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151171) (lf 7453250294686092181516) (lf 5839151171) (lf 5839151171)) (node (lf 16510730430) (lf 936849889374634032) (lf 16510730430) (lf 16510730430))) (node (node (lf 102815008792731) (lf 8486421093999130017820) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 936838890701586468) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 909808494495481876) (lf 15101321423) (lf 15101321423)) (lf 3522871)) (node (node (lf 123705863954589) (lf 1053962166686400552) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 675614716802023432) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643239) (lf 1071939182068957206) (lf 128108608643239) (lf 128108608643239)) (lf 3457381))) (node (node (node (lf 109960827576454) (lf 1106006) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228259887) (lf 9150485880549023481910) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 999873890375893000) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 127555698196516) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 136348502523990) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150639012831959007304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 127552744783884) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 909834889216999492) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 8486529180390187106332) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 15570763899) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944727638820388896) (lf 720658409657204758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 7674566185375712411656) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 127555698114586) (lf 136904835916005) (lf 136904835916005)) (lf 3408241))))) (node (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 6125057697579801018376) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093924) (lf 7674584212968361459744) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1008906378532274230) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 5903624713299868942348) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8191291207615796346916) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1053965467167572064) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 8486484170782192386124) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151174) (lf 6272568606372032331796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 108863999901766) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 13422362664) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 114357061746768) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101198496) (lf 6272631657866327261206) (lf 15101198496) (lf 15101198496)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 7674593206973476683784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962059) (lf 891813892027105312) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 4362477609) (lf 8412616119798322495546) (lf 4362477609) (lf 4362477609)) (node (lf 14966972615) (lf 6272568601973985820684) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 101166210547750) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 10469687324) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 8634085152666482901082) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 6272613642368306118676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 1116992771199516712) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 630578720528236552) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7231916392896497319958) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 1105960) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 15435874390) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 1044931879700398088) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 8191291205416773091360) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 1053944576715079738) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 981890277923536960) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 6272613637970259607564) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007707) (lf 792726998811541546) (lf 1007707) (lf 1007707))) (node (node (lf 5972959241) (lf 8633941003393546321948) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405495) (lf 82471627194390) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 765693306419363860) (lf 6510321741) (lf 6510321741)) (node (lf 3424553) (lf 999913472794493008) (lf 3424553) (lf 3424553))) (node (node (lf 14966579351) (lf 1008918473160097832) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 5682272789415183171592) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 882787996242837526) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342687))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 136355146301546) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 1044942874816839688) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 828759099465662500) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 1117002667811340360) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 1117002666804428872) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 1044931879968833548) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1026906483659030556) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 101166479220778) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 1071938082557329428) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 123708011454609) (lf 102266795671606) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 6493947543058389352456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 7305631313796454940698) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095304) (lf 7010501413119470108680) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136355080077512) (lf 6494001599448057430048) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8265123229802647207990) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 6493920523659648335884) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 828755801064947750) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1117021359777448042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 8634085144969901506636) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769431) (lf 7674521155976508391444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 111063023157322) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 15033172008) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194036617376) (lf 5460866824533992112136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806339) (lf 1044925283570057238) (lf 6778806339) (lf 6778806339)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 128656283091016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044949476249731208) (lf 6494019600652427411464) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071986469458690250) (lf 855771896036704288) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 1035930175722405946) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465229) (lf 7674521151578461880332) (lf 5436465229) (lf 5436465229)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 126454307012636) (lf 100065692762246) (lf 100065692762246)) (node (lf 846779546229620890) (lf 792708309060026376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584816600607743361050) (lf 7674566191972782178324) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375389) (lf 936856480538820676) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 918839882200645672) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 5903624711100845686792) (lf 1613893) (lf 1613893)) (node (lf 1603345245796859940) (lf 8191147084731138834454) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 102263909990440) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508168) (lf 125358956118106) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8634058124478226456714) (lf 936849886690279432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 6272640672762163413028) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731789) (lf 105562176667712) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 8412697187890150195264) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 7674566187574735667212) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 127555698245674) (lf 1941693) (lf 1941693))) (node (node (lf 1261056276323008520) (lf 8265042150715703230492) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691372719) (lf 792721503199559712) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 792714904183635988) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 4362346525) (lf 119852807929896) (lf 4362346525) (lf 4362346525)) (node (lf 15369609413) (lf 6272568599774962565128) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 7674755344256643710998) (lf 61029808136231) (lf 61029808136231)) (lf 3473761))) (node (node (node (lf 4899086345) (lf 12886007872) (lf 4899086345) (lf 4899086345)) (node (lf 3288637453) (lf 8412553067204515938358) (lf 3288637453) (lf 3288637453)) (node (lf 130305886871693) (lf 8191246156226359771144) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 7674638258362913259556) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 1008918476045942860) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 8634058121173113978952) (lf 135802102669479) (lf 135802102669479)) (node (lf 1720468) (lf 101164465717260) (lf 1720468) (lf 1720468)) (node (lf 3326211) (lf 1044949474571059248) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539944263818) (lf 8486484144393913319452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 101166881873968) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332555800609) (lf 693636811892932630) (lf 53332555800609) (lf 53332555800609)) (lf 3350935)) (node (node (lf 8265006124671624773776) (lf 12214517814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 927851487757353094) (lf 6051252706886319079432) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 6493992588950267789338) (lf 131407143297191) (lf 131407143297191)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 119859653066816) (lf 6778298403) (lf 6778298403)) (node (lf 110514274869385) (lf 7674584199774221926408) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355992209000575549514) (lf 1044926383752790048) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 112709673787525) (lf 15301959780) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7674638259462424887334) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 981870486713860124) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957909034) (lf 1035947767908483158) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120901719) (lf 6125012668180596998164) (lf 8120901719) (lf 8120901719)) (node (lf 3178773) (lf 122058139484248) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 16643981352) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 6051162634893771505672) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7674593214670058078230) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 123158993305676) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 828759097586614280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 8191237162221244547104) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 981884783653765174) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 8634103149472806371386) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510223437) (lf 6272586616372495335436) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583256) (lf 891803991590617126) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675913) (lf 8264961085922410414108) (lf 1543675913) (lf 1543675913)) (node (lf 12953559197) (lf 666609718919331852) (lf 12953559197) (lf 12953559197)) (node (lf 122060489244874) (lf 7674584206371291693076) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162407) (lf 936857580050448454) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 1026926274868150312) (lf 10805829787) (lf 10805829787)) (node (lf 11953832472922519257092) (lf 6493920521460625080328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307497681061) (lf 936849887629803542) (lf 130307497681061) (lf 130307497681061)) (lf 3359067))) (node (node (node (lf 1105927) (lf 112159246352424) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 125359358771296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 109960223178824) (lf 5435957257) (lf 5435957257)) (node (lf 11437260579116744491030) (lf 8265060189303468556360) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008921229187940496) (lf 828753600296828940) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577716415) (lf 855785096081817648) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590831888008332066826) (lf 8043699236229295472668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 87969185333280) (lf 12953575583) (lf 12953575583)) (node (lf 12913148743045081579550) (lf 7674728321559367811092) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522861)) (node (node (lf 6510092321) (lf 1008926169741606952) (lf 6510092321) (lf 6510092321)) (node (lf 8412634141899923931268) (lf 7231799291609604079624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012120989734) (lf 8191291199919214952470) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375461))) (node (node (node (lf 900799099506311300) (lf 13691314252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 936823495189987336) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007715) (lf 891813892295540772) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 123154362794070) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8634085142770878251080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 891789697939456012) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 104465953390654) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 96764875702320) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517664) (lf 828750302432985110) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473729)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7010483398720960593928) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 828755800259641370) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 128655746220096) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035269) (lf 828753600028393480) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407546245347) (lf 7305703374689027883040) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7526974222789667537028) (lf 15704580202) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8043645209526441345082) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 8191020978444014092300) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 882806693175001126) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 1117015860944044118) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 7674539170375017906196) (lf 8120901705) (lf 8120901705)) (node (lf 3326231) (lf 130857454469230) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 100061329932328) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 7231754255613330292744) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 136353133035596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 7453277314084833198088) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307833233612) (lf 7674755349754201849888) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 1433735) (lf 1433735)) (node (lf 3691405347) (lf 8412616123096857378880) (lf 3691405347) (lf 3691405347)) (node (lf 101553310987325458780586000) (lf 7674539165976971395084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708339384) (lf 127554489614374) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5972877321) (lf 7379562406379015110684) (lf 5972877321) (lf 5972877321)) (node (lf 35738356211759) (lf 101164465954828) (lf 35738356211759) (lf 35738356211759)) (node (lf 999919527894007962) (lf 828753600833699860) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 127556637098054) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 1053952271081603112) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 7674512142180183867400) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 855766398478565398) (lf 130307497435301) (lf 130307497435301)) (lf 3490139))) (node (node (node (lf 581639) (lf 125353654517800) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 128658162139236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696963120) (lf 1044926384021225508) (lf 24696963120) (lf 24696963120))) (node (node (lf 9731940489) (lf 1026930675263766600) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 1008916274136924232) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151123) (lf 765688908372852748) (lf 5839151123) (lf 5839151123)) (node (lf 16510599358) (lf 101166881636400) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407194837147) (lf 8633995046589074866204) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 90168208588836) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 936830092259754004) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 123708011454623) (lf 1026943867054456872) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 8191029983444245594120) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 6051252716781923729434) (lf 135805726957799) (lf 135805726957799)) (lf 3539301))) (node (node (node (lf 106507) (lf 704523) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 127552476348424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 7305793448880598712356) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 981896874993303628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1071933684510818316) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 936856486981271620) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 8634103132980131954716) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 127556100513854) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 8191075027137100775446) (lf 123710025113761) (lf 123710025113761)) (lf 3178821)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 720650713075810312) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 127553684307994) (lf 128108608659657) (lf 128108608659657)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p33942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95a7bbc08b1eed14a6030804700f1149629485251ef51c4625385fa81571c4405550ab808e3e7a854c41d00f1429e0789081893a0322808c50315fd1c1e00790810e0d04ae09580152021429606480230259428e14982b6a14303940cf45018a0213f47bd509fa05a1bf284ec059010a1bb4842509b900e1df43bd8374a1330e6483e422f845e02aa80ec2812039425e2a58f7a8f3320843cc509581160a34064444f811a113a385c05901561c2c40f86fd00e6000480f509381da07aa229c08d08a54246032828f0191423e20484bea11706b4040908aa11b02d406382b2a11703ec1699036a107420c2295089816a0ada842c48500b20e64842508780b2421620183e68e1f1c3c055508380420322387c70f0e0201ca38ac7150155420640786eaa0ff02c406182b2a0fb184c21d507b8e1602aa80fd01f04591e1e3c3881f0efe0eda83cd0790155202e413880b0d0540d6028811a845f40d411750798e221dae3fa876aa0ef030c15b50758e361ca2814c00f015640a4374507381fa41c2097c063025d41c603181c702590d0e0d6808106851db603180fd0ed91e0e40787828f2303f4825476d837204b2396c76f0f210d0e1a181550eda1f14396506f8402086a386c70d015540ae18980ab20560552836d06106e941ae028904ca0d3150426d85510a59409e06190268e931d2440c506781fe067a832c2a706e91d864138760a0c71fd43a743ef80ce126c1cd83eea08b021c0719044a0c31d7c3ba505f851e08e282ec6b520b71b344098827104941661e785c68e93200c3a45057816202f403a505580c603f4097505389ae15da3dcc8270f712056156836c8ebf205c40a47138e2602aa37dc36d0df61d7a828c1e50719406e070901aa09f127c06446f181be1bc2826c1ff0435412e03181c505d204aa3a6c0ab20521d32824c1fd0b9e08c239dc80f0e751c064078700a06f016c05590370251411e418875e80ef011403b470590421c127bdc6830d9a3dec4045045809a027281ec8210e9940d681a873aa06707941c8473f80ba40f239bc1a302f21c0e05580930e16207c38146f1810e010c04e46ed8f2202ac37887148dcf1cdc39f86e70dda1bf43c79032a0871c3c0555033a06601ca820c0ab07ce1c3c3c5c80f0f1540fe39f87c50f1d40f60fe822ca077011c7cd4075808a01d281cc08d0932032238dc80f0e3540de38d9035901e1c3a819c00307cd406e043818f203540c63fa872aa05f108c2765025a04a1cda393c8210e4d40b640f8786a0571c9c814c8210e1905be044816ea04f02c4157471d8e3a1fd439e5025903e1bf2112c08b04493ea60468fa8a0471bb439f47e9904e1fa2810c29101c60aca80fc73f01561bb43894225852e098a10ec21d002e08920b9c08902e540760fe822a82e704140b9501b8096027203dc06100f54066032829b03fe08ea400c65f0deb1bd4400501780ce0e6c1f95015803200b410d4f8580923e12411c8230d99404e07482b2a023039c03a500f879213b2806c08902e51d7625385808df31be43ae500b8412082c3484fd9866e3f62804c2291b31401e0938bdca00b180435e50038a9207442bb5001813212027ffc6990d653f8e7f1875e9ffb13847fdc3c509d91bce40a86f30eea0db27fcc69f07c2141a7fbc4e109dd3fb636685791fda20927fac6a906061b0237bc7d10dee1de41b747719f5a00ba37dc6fb0ee13fce0eb836e9fe31dc43acc8310eb13fbe1568f809fdb209c3e54feb824e0b6a7f4c6a50db91c8e37b87229fcf01c428a8bdc9fcb014410f47678f7e1f4c3b347b790621eda7f1c83110213f860f28586901b14b434187bb102e20323d6c8310f593f7e195832d059209822d2c029005616927eec09903c6066a7edc20f053209827ecc1e10132066a284c6a30a22049c2844fd7852e097a7eac29504c13f4e31e83cf08f13f4631d844508f13f3e3598fcd8aea135e40a88170f99133e26780b509ad3f2e100825e9f930d341954fc780c203a403a4fc58202046a7c3c3a31f0d3f0e04684a10746114a7e0c0fd02353efe08d802904413ef605880b50ac93eee0e385649f7302d406281ea9f6f10046384fb580ce0fba03bc06101ce01da3c6c78d1f671fd438e4fb187e217962ed85e50d213ebe36687db102e20a27d6c203040a1a427d5c06709420fba7d4c4a308a53e9e03386bd0d4e0fda7d2c4ab01913e8e24e8fa1837a1592361c6a70d853e7e0738f9d80c201d20f9c0af017a07ba0f6c1f3016207b27cdc061084a01e27ccc6a50d813e5e2bf8f95893a13527c9c06101d201e27c8c061084601e27c7c0ed05693e360768f8b870e0ada7c4c6a50d5618127c3c08d0942112a7c1c08d073a3e0a7c2c06101d6108403b4f8388ce12642254f818d9a0db441288270ee51ade34e851d0d6d3dfe19b86d09efb150c36384330a561b343db8f7b9062208a7bcc6231eef0a641314f75840e097a7b9c6c70866186a7b8c6930d6a16b47b7c8130fb3209c3ec4f6d84e23dae3668755100620aa7b4c6c70a8610cc2974f67898a13340644f658d261a6c28b86b69ec704340b64f618d261a7435b4f5f89c613940174f5d855619927adc6c9057a0cf418b4f59840e0a541204f578a821b1c2a884db0a553d562a384609ea70aac1384f518452092a359c6930d653d3e25a84bb1621) (ReplayFast.packedGroup 6 0x463e1e484f4a31b1f043f6861ca3171654317518983ca0e2a8c3c4450a6d46163e58574a3070ebc276518182ca14e28bfc7810f4d45f60eb857ca2f70ebc2d55179823213ca8bbc5990b2e00ba8bac4e10a6d45ce0b2917189c214e28b7d06106dd45b60f181dd01910dc61558370a2d71fb43e0516986760dba8b3c3330da145961008260a2c70214041915aa2c31d7c3f5515fa0b61aca8aec6d7065506060ea81808f7741a43dd875f0d65456e2c6861ca2b3021c07080c8a2af0b348aac0150435454e7ec83370192021c0cd51518d9e11e28a7c04f013d0d161898344a13f0f9c84f8072a10306f40779080a29b166c3174ee3a2963ba42058ee2a2970ffc2028ee4a2930a4c8a3c49f0cb145160df810502d5450e2998f62a28303a47c8c0491f2144fe07f81b7030a05aa875c63921d544f60b5816f021a14da89dc2b3018e134289cc4f9025144de0e2812ca26b03c415950b98b4642e22f5c5230ac9179e2f385eb0d2144ce270853ca0ef03b483b51318d5a1b6a1d3c3a7074a1a42815c083050640aa3a6c08305060c4c3a6512f809e13d2896c29106f644921c2c3850da144ae24d83f0a2533e7c0dc80150259449e0dc812ca24b03c415b50f781da43da891c4890f2d44862bf81f0a23f014488ec7f9223700a408d5119870e03b415c511787021b4288ac2cf0261444e31d86349fe33fc41b651118c763dfa887c6510db54436074901ea2170a44159504ba09600547ce51098b2a1702883c1c505220dec1748366a20b1504377510385260aca7bdc0631ef5440606181e8a1ff03c426850fd86fe43ee1488f8ea1f3148c0ac50f786fe0ada87ac1c906cd0d2e1a580c8a1e70a440e490a69f4b07247d250f18ae612fa85ec1c500c642f2877c4a707ed3e9614f8fa4a1db129c1fa50eb8b2a18d2874c39b21cf129c7da50e588be024a871c2cf06cd3e6e0758f9aa1c3126c7da50df8bc20fda86ec0e103d10bfe07082fea1b7411c41150d987363ed286bc02d07ad42a631d90a8a1ab1e0422a83b8a1a707242b250c3a1860d9a868c39b07ed433e00f821aa19b1b4431e821ca197012c04e50c99f5a088a686cd0d026e05146e84d5d8e0201ca686cd0d027e3572863c4a907360fc2862c0471f39430e14f86daa1830b3c18250bf872a0f9a85ac49b07ed42a610d82050c69427607081930139426631d86d0a11f0ba4845c1c502613f164078fc5023616cc081869105d61aec18550878b7a087283ec0e508e6028283dc6cd0ef60dba1cfc3a1073e1a42824c1af0f2d40fe073901f808a3e727dfc8250fa215d27dbc0fd20ae04b27d8c7a310493d5607e812c85ff42d426842f785ee1a2417f4831a07e0f9a417c05d203d08be02e822e8e6f033c39b482d80ce3ec2415c48d21391b9e02f86e69053035c8474827810a41f2410c0852131207e143908a902f017c824480f80a23efa404c0672151200e24390868ff3014410d47f7881a3eda039c05900e5186e362861a8c3b1b1430e46198d8a186230bc6c50c2d14ae363852a82ab02040aa422b80ba08aa0abc08102ad0566040815887cf017c1f34437810a10da1f2c05f07c90fa602f83e884630174118422d80ba08b2094c05b025110d604284348873021421c409380fe024a3fac4b71ea9095e04182568877021421d46b58d261ad218bc6c9062d14be363852e8a5b1b1c296431b8d920c6a18cc6c906311ae634986b88b5f1a542d745ab8d2a16aa2d6c6950b5901d603180748fc7205c3f147b1902e1ec23c9c8170f251d1e40b87468e43205c39047db902e1f6a3e9c82710111e7e413879e8ea3209c3a846eb901e1baa3cbc81f20f51b9640f86e48efb207c3cb477b8efa1dea3b4c77d0ed11d5e3be87568e971df43a547338efa1cca3e8c7d30fa11efe3e987be8f671f4c3d947a38fa61e8a398c7d30e611fb640187ec8fcb200c3f2479590061e523eec8030fb91a0e41886828fcf20c43f347e190621f823b7c76f0ff11f1e3b787c68f571dbc3d547858ede1e123e2c7c50fed1f0e3fa87c28dd32084374478190421e02366c82f0d99209641686cc9013209436647c190561b32377c8290d991a0e40486828a9b1f042a6400f8dde003a375c6eb001d1ba6374800e8dcb1b94007501d80ba407282fc06520bd41a63639068a00b1a9c8024fdb81163f6a7eac08b1fa93f5e0458fd69f8b01447e24fcb81163f2a7cbc0ef1f2d112e046844a814b021c05240a1810e028211cc06504711136046844c88a30234228424180ca090211ec065047908ee032823a847f019411f42678116099a12fc08b04bd0986045826084c7022c1314f7581163dd2132c08b04c93de60458f7887e3019c1f8413380c604ca03ec06100f9027e043809e8147021c051412d80c604b203cc06100f13d8e0448f6282db02240b6416b811205aa0b8c08902e10fce03383f287eb019c1fa4fab87463eaa7c9c0471f2540ee075903a9eb301947ac50bd853e413a85dc63d0da142e62d0802ea16f11cc268475590061d5285ac4750da142ce368863d043d42c60dc813180c604c2857c0e1013b021c04e412b80c606e40954fa38afe3e8a83cc04301be3e72395c0810e55418e83c834487ef019c1fb472b82b2095c831872aa15b03bc268479d8ede1e727e3c0471f8d1c9640f87249ef706e4064474d8e9a)) (q (ReplayFast.packedGroup 6 0x2bc26a8f471bae3ce420284fb11ad499647d88b504522162931cc51027a2f4a930c13517a534a6694813b02823422694cd29026e35da38ec2310e3a04a292fc1f1066e07aa62dc06300c22f7c1698c5aa4bb216c0eb8850a48f491c7fc525b8486311a92cd2470a11232e46e81d71195495e09388d6a4ab02fc05782b6a4a70d34199838ca4a30194031835d05860c02927c859024e2132926c247048a399a925c85311c322bc11488e0a493004400f8220a48f1eb43e45245818202bc26a5243817e02bc15946e784f620ba116c6e704594906345868f042148fe0df812ca47b0e541fe83e4a4770a241164d5d897e35743d4521d8086487291cc0190042009c0168f5f09e148de25483f0a46b166c31b5233818a02d40f85231873a112a917c6ad0db948b6299900ca457402c11c4c3384d609846195229866a1b42913c52702b148960d580fb0251488e02d81b30e2548861d58690a43f0a04118521d81be01e290dc3d500a2171a90cc18d2349485e0f384cb0b0948560cd819f01fe4032909c4a50c4e0eac2265211a2da1612907cf730fdb1fb43de520d82a20c628d4c3332351482e4498219108d429603190a4a413019411d80250191481e40987d90b5520362a286c7057a054c40651ef8d561b6a85ac42b216a10ba8cec04500f5436e35486090d7942a62c685aaa0a31ab41a986dea09b0ed42d54fb18d9e414276bc6cf0336066402580a09d8b46743174df7888a11fa65cc593197137c608b819e96d3151c7d887f4969b190c2c886169187132c04c8fdd0d9e11f2455c3bd079a00ba434c04f0149092e3ef874b049520fe3ed87fe8d6f1a9435f467b8d6e21a4464886d11561a7490088c306761ad441f869d0d26022c044881310221d643e986c70cf61b145b48b43169a0b6414081fd035603ec39548c38d6e21b44559201017202b401288c2918b0f2421548c39bee213a41fcdf1118a21e441f8545118537de15482390566369474882d31dad37c62a088c3a40a230a6e2c54f0af135ae7678cf104d63b8235bc6b710d222a265cc5ff0b8132ae19d86dc91eb08642d748bd896a197245bc08d011214ea459c8b3195e115c65548b388b611746e248698d4a21b4360483d859a1a4241cd1b90aed1ade43686b710d220e441e9205116e054c04680870026022c0448df719720954048826d117a22cc8548df090731adc900886d10d220e415e86930d92021c009808911ea15140a986cd21b632e46b5876904da0c646f882d3209a37d247ac86d0d6e21a441c92051d8a47bc28b88f49d8b481419d88f5240e20447b24e698d3a1a4c364905c9cc3131c2c3486990f2223a35bc869240a1a4c36488870a821ada72ac5650dc11ade3e988130d6d393e32086dc9bdb021c044819c90f30cdc043808910f1349e69181791911225e4258219112d346634e8cc78d26417244dc255113521b6436830a981f0234044855b0a75226e0458d19113605e40be8d2691373464043808b191a05dc663487983ca066a436d201017202b40468013011600947ce823911360cdc6f7838706fa0794434886d1096086c6078219112e43ac45182550da2223c05d80ad011618f443c84d3096e0aa47624c0f811637b472783131caa303c1238e689c9f39846c382d31c9d35a62c685ac978f10cc295489b8172009411c9201107221a400980ad1f3a4814436884b110e054c44d81271101226e0448d69178e08a4038889b200a21d2903c2bd0eb2411c18c815311ea3fae3518feaa40b023404491329bdf021c044819a9bdb021c0458089196637b41358deea407004c012821aa40302dc0118132a3ff176434851fd8f821bd432e50db8d92022c044831b1696436a400c8010f81378e3e087dd0b553466043808b011232dc6f1817f1a3147ee3f68618a3f3004c8fbc025044145ae8b58618a3eb1f0437a8660a3e71b243e951e18d92478237cc69d05b61acc37c881ca3e3135423e51ef811602246fd8ecd06263bda65fc17f02ee32fa8f6c2a10cc147ae05c80ad056547a637a87c0a3cf05f466851e5852a081c11d51e3809e02828f0c2551046411c18b51df841a083c34851dd8d22083c19751db83fe08ea7a1c0f109a50fa62e783e89c8715ac2b98c789c6f390c2b485731c6d390e799856d1c6939067218f430ada3902721c5690ae6390a8ecc0ed23af06ec06451d588d61b428e9c0ed23a306f406451cf89520fd28e6c28d0565472e1468fca87c703ec0d5805b0e1a410c81b86e90e760f8c11851c99ede1ad28e3d05b1ec145861558f809acf458430c4d138cbe343637a88189a0f34346838137028a37743098da29a0f359c09f8d070c26344a6b3cd470c26359a8e2cc9d027e320a8e1c6370c76112a007c79d001d470618286c085bf03bc0708c9a85af0b5c33a82dea37f116c04951bd8a4e10d28ddc40d0812371a0aac1ab01f605528dcc7d1104946de0458297019146d631d8630a36711d48cb51b18b3a46be3578690a35b06fc0828132a33712848cd51ab83820c9414b83668573038c05042b1857202cc15851a9868e0b0c19450f3872243cc2c351a78b1616b28d2c0ff02d5468e1e284f4a3431a2c2e0519f89c213b28cec2991f95466e1d183f0a3331f0437a8664a32f039405051958a8215da8c9c4e109e5464627083cf09e5186e41187e70c35) (ReplayFast.packedGroup 6 0x103479f52879ab210346ad4bc380c2019c5e18bbd00c6342c09f8d5aa50b0fe49224bc3978610146b28bc30bf20fe4942924507fe100c6ab9287199a34da943c0651a86216e122885aa50b2f0c20284031ac6357c031857f1a2204ec6984bc380c22f0c1fc928511ba2f02942c06100c62eac9428baf027a2f02942c57f25072f042008bbea4ff0ebc2c485b10b56240a2fcc5670bf149e619b811a98b708a443245f99196316c25d85f907f20304057806109aa31da92dc5930b85495e92d8c2c908b21140ea88d2a13f030405e806109da13842b28c7d07fa319275ec60f0c1a164c2e3411f84f6015c3899023023e08aa39bc0810e6d17e625d83f91d7a10142fc86b910361f4484f857aa493162c2d5509f818202bc03184d51c7b04ec6ea45f99d7a10141ff8e3d0bf212ec1fc88cb018202bc032801f09aa3ae47978fcd1d0a09144324fcd8b7a3f9275ec8cb18b612ec1fc8ebc90af0fe406080af080a215a75ec0c1015e019c7e64e3d9c7a3af27e6c4d51e6d3af64658c5b00ce3cfa71ec40509760fe406080af10af13547a445f989760fe406080af10ae13546b045f58bf21a142fa485789760fe406080af00ce215c26a8d5890af12ec1fc83ff080a49146ab88571196183a42bc0651a86232c1e785bd1a6e091443288570d72151c7e64de787fe3bfa6e6c195013933362de9248997b32f46f3817d199932f60bf81771979366e222862e98b7146428688fc97cb0df40f84bad873210d245dc06500c230a40318bdd0d5a1b4c35586d718b622ec62c4b9397262ebc5c7817917592e4e5c98b9502fa2f925c9c17f02ee2e4a45ccc4518991e0625d88b880030034000909e8dff373409d8e3c82470ee43c086fe823f048c08f9028988b100c2048efa91770b4c45d48e18d520c0c35f48cb9196234635286bc919749e44658ff511a23af4622806500c649fc45788e11b36495c6cc527f8c06238693c88cb11c23af40328011003e3e64110926f1de239741c382491d3149be122824724de0e1c738527991a249e462248cb919649761828f98919723844688ebd188a1aa493c86bd017a02bc0f880bf0022007c7788245048e49bc110860311960adc71148e191a23af405f80bd015e01940308011003e30a47cc86a50d7a23840f88bff1196180c15b8c4304423064121925c91c3018c0308bdd1fea493c7fa806500c230a40318bdd0022007c47082211832090c621837b18b20b4c43348d180c23af462280af00ca018c008801f1f321a9435e88d11fea49fc5ee8c29249e366c1108c190486310c940c37b22063fa293fcff500ce0194031840324fa372c75b837d1e4201c4426c2d31099234605e80af03e249f405e80af03e201845ff80bf24ba12ec46882b7055a310a93ec06700c6100c6e5927b827638ea93cc4ad00ce018442d8853084e0f1425b8856a4ef49dc5e6813d17e149de0328063027e051c6b94d9b8bfa238425d8d9a9b0b13ec6c24e9380ce01940308c231caf395c1248e92a4d3019c032806108021034611526789c21592470c5fd0c0623826c0c243048a310a6bfc395076d316e03380611902173c6364c45817a316c05781f100c6018462292671b0249a409e8bdb1afe2f82934cd810d4a01845fe8d7f0d793606031813f028e35ec6bf8d80a4cf499c9348e451afe392a934c063027637546bf8ddaa4cf018463b8d7f18fd311662d80bd015e07c462280bf00c2004400f822124ce49a4937927718ee2ffc92e8243224a310a93bc245108d49be031806124db363460c813b1c1149a605e80af03e2499c008801f044249b4934926ea4eb2ec4939c139179549c612381451a6949be06080bf017a02bc030856511ba13847fd82b709a639bc1238c16a4db216c2888858a4d309141219268a4d72f4409c8bb6a4d3030405f80bd015e01842b288dd09c23fec15b84d31881499e75e8ef180ca018c0308c291c2b366409d8e1498b71a947cc806500c60184008801f06061af462d8ebd18523ae46cc8d7f0442397409d8e15070e3a64124924e9aff03040578d7e9ddb019403180611dda2f340a28d049ddb0194030813f02722eca6ebc06500c601846eb4ebd90fa39ce288888a9baf301c6d7c13f1b09316e35286bd1f320c0c62d88dd0c0236bc93248dd91ba23dc28d88d691bb144428a88dc9b3722e4114890498b73e6418180c1015e018c0308011003e316c5ee8c77249e1a9492186bd1886090c60c82211aff180c26a4c5b9f32316c0318dd50606493c1238eeb070e04ec7224c5b988a030405e85650d4a1af427084ed083e4912622cf9900ca018c008801f188a300462d8dd91d7a35fc181924f048a3d3474582210c06375a6bfcc5b00c637646228c01017a02bc0f8813b1c91316e6228c5b1b36300403180bd015e07c40a38d7e9b3701940318c5b1b3631146008f99060636bc35386bd0c02375a6d7c51111722414114885a98b7311409f8c0180ce018c0308c7d17be13ec63748b580c601845ef8303116a04f462d837d18013116031806500c2311475e8c2b027e366a622c8591f321a9436f8c451b5e02fc0578247048a0adc35286bd0022007c7768e73248a180c1104daf80c60dec42c82471de204fc6d74c458d4a1af436f8f9900c231e4922912d0c02311442c88fb055a08a446783031169375e03180670182))) (q (q (ReplayFast.packedGroup 6 0xfe41c28907250a0ffc2028bbb17862e846a74bc38a060fe42a78c6517862e848a54bbb8a9e01946a28bbb1d650bfe2828907250a153c1fc806700c60bfc6e58d0b081631945e18dc085ff14141c28907250a153c1fc806705fe352c7718bbb98ca2f0a17fc505120e4a142a783f9018202fc0578067003e04fc09d8d5b1c76319436882ff09a233dc31d826104d63b4a5d0c24710b1241e9428bbb070a14142a783f9018202fc05780610022007c6328ba118861344368863b08ea09844838ba6974314145dd83850a9e31941fc80c1017e02bc03380610022007c2688c6f187a1b4431d847504c2241c5d04c6f815e0fe406084d10a9e319403083fd178630ec03080bf0022007c368863b08ea09845cf8907a166241a632cc2b0b052eee1c285050a9e0fe4033806300c22edc5de8bb917562f0428183fd1776216c46780c1015e1354629c6d10706160a37fc0670dfe4a1c2028c398806357a37fc06700c24a0c5de43858a0a1bfc1c288b5070249521c2c6cf0a9e0fe406080bf015e13542c1838522491bfe1fc806700c21bfc45a8c39189a31441fe8bc3189530e6033806318723c1c09f8db2987322d41fc83ff080a3c045e1c85b0da122d603388b5178610142018f1297873c1c2068f0491db018440f88ed080231ea37fc5050a9e1bfc2c18bc2903f101440f4bc387f249145e18c3911ba311e031806117fe31dc5ee856d0a0623da61cc0630806101471e8e4497870fe492280671786237493e8f369787153c033806300c22fec6368e4317b213e447b48ed80c231fa40fc4031e911bfe05f80af1f1514169218bc3103e141437f840507fe018c61588ed1c6a04ec6e34c3383fa20ba476cbc3103e141420286ff1856018c4768e4b17f304ec6ed48ed9786207c28284050dfe018c00f88ed1b5a3f346c68bf9174b09bc65848ed9786207c2828405185623b409d8e2291db2f0c40f8505080a30ac778881f048e311c5e146ff8dfe10141ff83f9018202fc057801f0da2216c8a584d10c7611d41308cf304d63b4237fc40507fe100c1fc80210022007c7a48f2f1dd61b447e685b91d0a0f5c23b826f19f514165e18505103e019c03186ff11da103409f8dc891db019c94483f9017e0084008801f1e0e3cdc2048f291f9a161c7418c2b0da216e47c683d71dd211dc948473f85021cfa37fc81f00c6019c37f8dcb0a0a2f0c476857f24f51bfe40f8505178623b42bf806700c62e9437f485b818202bc42d4ba5903e102c2828bc311da15fc0338ba51c62019c031813b1b812e9605783f9018213445e1881f003e3f3423886d1174a30e442882a1048e3a4a5d2c6d1003a004493c806700c6495409f8da891db0fe406080af00ce3cf4205840d1e563ce42c18c2b11d9207e2828bc307f2019c030881f116a2e946368c6b18e2101c62e806100ce007c7e68c13017e0084008858718561b442dc8f8d07ae30f423b826f17412e9645a806107f202fc0108011003e2e9463b8c7f07f6318c7e68c190b0e30ac36885b91f1a0f5c621847704de2e9a5d2c8b500c20fe420083fd18f6318403080bf0042004400f858718561b442dc8f8d07ae310423b863b18662e92615c01d0022064408d48b580ce01846268c510802313a40fcbc30a0a22d403180610afe207c5e98c51027a2fd240fc3f9018202bc40f84d0972b0ff461e481f8a0a2f0c45a881f17292fe605780111b992e565ca80bf015e018400f8bf918561b4431d8475056609845d38907188530ae0308c1900ca30a405f8c2b1886090c623cc3910a30aac4284c39803a004493c4bf98afe019c031806117f22f6409e8bfa98570e048924bf980c601841fe8bd7027a2fe2481c2430dcd207e2398bc308e2207c48188d1061d240e8b3890312122e5600f87f8920701843688381188d207e238847308ce14145e188b50afe02f4033806500c6018400f8fcd1206459c48486d106ee0e0490c8c39187a30746218bf317a230fc5ce8be709f61234067881e96672f2c60c813d17dd242605f8061003e097c4838b9704d22e6a481cbc308e2007400886d112060cd408d490388e614145e188b5017e449400f8fcd0afe0184481825f120e018c0308ba7172a04f45c8490784d609bc60448cf8556233a482c64b0db9240e031806118862fcc09e8bd0916b0184629806100ce31bc63e83fd18ca100463c8c0100ca30ac1fc80c1017a02bc2c1851f11fa22d40f4819111db1b4442dc47109a1215e639845d174917e635692508a0b216c2fc88cb1212019c032850508061014933928d120a215c47b869b0d66204c40c87d90dea49fc35585fb1177190432e45058bf21414465890900c223dc2898c7e8a0b216c2fc88cb12121a4c5e1806300c24a3c63e8bdd1666427c275928d120a23dc27f850511761acc1d7806700ca204c40c87d90f2a49fc20885fb0d22192c15d8907101612d42c688ed079e240a946c3e111ed499e1ff840307f2030405784d51e5d216e42d80c1017a019c9478f3d24ce13b242dc5f91786019c030801f10b612b4934928f25194a4e05e80af00ce07ac0c7929184de33da42dc5f91786030405783f909aa216a947c5f911964a3c484485b80ce0194030801f1d6a216c635528f8a2623da946cc6d10b74a247e6885b251549a603380651d6e49a475a528b9d06103474052899e76) (ReplayFast.packedGroup 6 0x114c24c8480a56707443c0517987a245e2958c0ff02354abe349869514c14ab689f8582a4cf0cf493348e780ae239a471c05711c53af675e85c8a5571a4c45352238d36488a8c2c7b923094aa625d865ca54f1324064506da0da1aca952c7e70ff54a8e34e86b4a5430eac229529f86ba1ab4371529b8d56164c2fd518d894a0a6494d467d8cfa19a4335861d0fda14ba33ec823231a1edc33e529d8d5617ea94dc267005a114a94cc3c719714a5e0df810502d94a5607784d4a4870d3492152938ebe1ae2948c58b1bc520ce2fe8832a51f12ec3f487fd0cb94a360938fe6a0c3418435a47c98f6e1f22945c01904414a260db838ca50f030c0f844d789ae1ae2942c3e10ba54a0e10085c6a4ff17ec2f986011f6949f605f802ea4f7131c2c05279878e171a934c0550901499e8b78f60a31b1b148c652518ec23d6a439c05710e54916103829504cd490e37086df0d5608b291fc4190bf6181a91dc6a50dbd48b682d86b8a44f1b243628a0ca447143c8af521f83aa1e026aec0d71ab940ae0d6902a8e9b06b43a644f7892613da8ecc0e700f90d1614183449057035c4154e938d1a3a4a89cc1af244d43960d9913887d312541f44e5781a24392413c29123b120862488826902f12344104285850a205a104c2091cad31962428c64819f00ec067521985263e328f6c105247d412e074904a901303a44044fc986663f228c5c639231504360e1810c863b0a5c18e51438386450a7edc6291fb53dd614a8f749cdb39b48f680a0a40f113c22684e1073a13ca8f6c01700320984063844c8003173c000467d8cfa14ba736c0b3016a0984016844c987f12ac14c80c8982b30fc60a82471cd930fe1218245187d479e25b8574a38705b407f84f2a3731a24194517f8dc20e3432091ec8f431acc3af87a0a2971d7c35a513183ca1612892c5fd0d79438e0ff8238a19f3dac13950b7895a161a30dc6c50c3542ce276909f8d0e1af27eac34d0db93e2e1a9922e9e7b0cec9174f398432469a795c28f047d1d1610c824d234e1f643a24efb805200541104e939fb60cc272bc2e30479390e0ff823c9c7b112c8754e358b2a18e42e14e31a38618c26f5c6651b9b343435c4dc981aa00026e0c68f05f9352e07280a2845b129414c862b0cb10006000822c9a1707f490f4cf39e223c7c3098ece87c70f8c8f38dea903f1abc2c985f08fef207c63d87f718fd207e40f9288999b20fc32f410d821a48b2660c1c3234931c6348839f18df167c0174c65872e115c21a4c478bc248da5f2c2071fa92f8602a821e9743395c1238ba097bf44c41b345a18c761684221862e97af244410c892c8f0f101c22f803f090e0e545eb878724792f5e203845f007e034428883b722fe12fa376c08101f606ac81444f78102017c27b81af0dda48f25e1c07d00f602d400c8fb491ef1a642c592070d692166269842680d7173c91d405780ae23dc03583f910b2101403184031baa0ffc6e38ddb248636b45e18cb1199a09bc6c6485980c601840328bdd179a10041fe8bdb17ae2f849218bd1250a2f945ef84f7199a2f2c121885897cb018c0308bdd0afe24260a18bc8920714e422948ed83ee240a467c4ad10b7156c2c24781a37215f2381c53502d90c7618e8fca87c705fc0bb8cc080af01ac09b806b0272015a1c2c3750afa1f443bc405780d6015c0c9c11109e9015e030806b026a2ffc0328c29188e23dc08883f9017a02bc1c28c7700ae07c41be8c5905a6019403184ef0f0203de343868f0601015e47b83f900d604446238061026a2ffc1c288ed017a008400e8011003e015c1c3838303ca310c36885b91fee13bc1eb816d0d1e11dc7e490b31211015e1fc88f700c201ac0888c47026a2ffc1c28c77090e23b40328c29017e02f40578057004200440f4817501ee1b447c685b918860f5c13d80dd08aa11dc4678ba7024a01fc01d870281ef05d4243806500c230a407b80bf017a015c00f819303120cd45d38bed04be01fc01d80d1035630d414081fd20560f8c8718c58870b018405e80af17ca216c63a92450afe1b4463e8c530a0607a40c4838517d9311e0358061188e04dc09c8c50988f23dc031806117a610146dc470787321c1a5e1c0c1015e42da47bc06b11ee04dc5e14be59fee3e0a5e1c06700c605146e54bbb85560dd25d0c2451cd5033e0bf80cf0125241e09c8bd891ef01ac030806700c62f6409c8c6c91e71a1c27748dd8d1613ca45ac011219d20ce2c985c08dff206435c46e78ef60db2282c1f7045511ce12a8f5a87bb0cd40b643858a76149c47942ff85fe31342058efa85ff10141fe8c4a823f1a6c359406b8a0a153c032806300c2007c1c282ff116a1bfc035811f092623b41ee8c4318ee2f7461480dd04f60fec2818c6310663f349118c19204607dc121822b05a631642c080bd015e2f9462343dd8a9e0fe42c088dc823f019c030854f00c631ac6368bd90ad213e42c088f680d7019c031806b24d2047c2068dc91dce13e45d0411f80ce4a242a78063003e3cdc7748dcb08123ca47e6928b0b024a4c93d406b80ca018c00f8493103e0ffc20284031e5e3ae46ea8eeb1f9a06cc28180d5048e3a14419806b03ee1b9c1ee811e85ff0e141fc80c1015e018c00f890705fe0ffc2028bbb1a2236b46e38ddb1f9a3634268847317492eee28282ff0a06)) (q (ReplayFast.packedGroup 6 0x4f0a9e5c2ab055226ca9e4c1d725c74b8c36653c7855219929e2c2a90cbd4f0e25b93c1855237aa9dfc2ab100147d615591f4a77b1edc29653bb83ae20e29dcc6c70d8a2c229dbc54f067648ea9dad38d2767013c0ce53b189b6154428453af97ca4eb61738328a7570aac32f5355a6b605949aa532986ba4ca23fdc7e10ff54ea615582a913694d6e1a6935aa74f128c22653a5895a153c2ba52df8a9e4b7a9d1c29d04714e861009360a727164c2e25385866a4e129c0c1d706e914be29593810a5d4e16999815d02c24e129c6c199033a03840505385a3522f9435692fa964f1b1c3628b26a35f164c8d7537b85561bca6b3cd670d694dde31e801901360f4c95a5367855209c200dc33506560cb400d82c9264d4cee05b933aa3e3021c04680ad017647c2974c5910c864ba200dc08900364e0a2b6cf491c9615b47a65365a6e60ca2993d38d26ed46160448025262d2e162a09184911f04b417b4461866a11849bd8b848f43223c445937688c32e141e783c9066a4e1426783af08c21b442dc932726be3d22230ca4d148628dc52d931d14ba28a4219869b0a2612d43d08460a6bf12dc25d8a22a64f4c9c28c850d14954c9e518850f14494b9652a850f14812e168cf932726364d0c99c8335273a4d9c9aa9391170a4b949d053558d4a0d349a68fe90956159405b935e970b4e1c9cb84cf274a12dc5c29365272e4e8c2a893410aea10cc3e687b127254b96993833526361a949aa91c0970b29045248a15144a10cc5c292e4a747285c9d18a26a30b41a42a89184a6cb27e44f8936513dd4e965198a2313da284c25d93a3824e2d149725367899e29345218a3714b627cc5148433024e12d46e79367274304bc9cfc11709e54e7622792f389464bca9b3c4e309ca11440978dcea64f467c99352b79486297495b89f2a6af12dc9725327a6724c9c9cd9357270e4d9c993939527394e4e52489f92726136c284539da70e4e5c3f55357a72e4d5a9c0c15127014e6e9c58a5d0a22292a9b3ca6714aa28fc9b38a4aa73316443218618a6af4c7452e93570fd54e5e36386c514a54e5634e869b13dd4d56343834d26aa4d329c9ca530aa229229c8c51b0a2228929c7c2a9131d4e3605f8260a717147428b8a42a7131a4c91653878a8e150451a538589c245cc0b28561268e14f29c1c32b065a022c9b953818a9e4b329bfc08901160cb29bec4ab1f414dee36885b911a14de605680b703e237ba9bbc33526e600bc0b09316a6370cd4999816126354dd628b851f15bd4c6e19a933326360574096537385920b2c01751e78a8e479a736c3351fbe0cb40598e6d26e307c40cd535b865a0cac045868926b54b36966934ca6df0d341c5536d869a2ca29b5c4bb1eb94da60cc819d01c207c29b3c4b726cb10cc9a04a938d8e1b145494a7f8a8e150453f52b5a56a11fa9b1c47f01ca1352993c33505860d743569333065205749b1826123be4c9c965536386ba0b0c19480c70532159494f5361851a09829afc1c326754d76155836ca6b70d347ef832d26b30a6436e53578d361a74543531b85860d74356931b06014d5634786870656070c9a9c56526a312ac36e534f818e1592993c4e50d1e1a1c19a835d26660ca40e193269fb70ca47ed8690a69b0d3436f534b90461edc7b45349896e151c7df5347879e4d161ce844ca687180c85953418aa246147ab52e58a364b9299fc1e107194bee1a382c325f54cf62548fb4a677030c0e48fdea53318f494c53398c7a48a2547ca8f0a862a0299bcfad04354ca635482c3066a4ca299ac15126670b0c1ae832aa6630b0c1ae8328a65f1f4c996c77306e94cae320865e88c712dc0488462a6530cac194815d02c24c9e5f292faa64b3a1c6c585031d014c8e2a4854712bd4bce25292e0a4870ccc92192f2a6431d44409531f8d1613b2594c30b071525ee357859f0d2125ce4b98b290a8a25ea4b9c5410a9225ca98eca370a86293298dcbe506514c46345868726214c6604d83d109014c5e197832b052e098298aca4f0a82295a989d3131256151452653138a8215244945311846a17ea3f5c69322bd174e3f587e30ba54c3e27084ed1fee0e74986c05307ad0606048818092ef151c4bb530b8432263a984ca5d0a9224ca585c2c306b20ca24b0cb0b12c2151c4bd4b0b8a96152458848ed81b223b2562cb0b0a8e15244ad4945a6122b142a58944a613151c2a48940a60f152c48c4b0b9616152c4ba5305a60a28dc2a5892aa60b151c2a48924a60728e42a5892ca603138497fc05500a213ca97ec2c30d521a42941d28304c14bee09683008de71bcc35a52f985860cc28e4d1c921513ebe7d790a8a507166494152f784323dc297ac02904c14bce1a692c4a5e31aa418182f8a5d30f8428992e8a5df059c1b0853925db1a1c36f52e9a5d21aca975c7e110214ba640c87e50ba545a60e59168a5cf162c34c8f70a5cb075c3c052e38ef64192970c6a50db54b7e36d86410c2d4b7634c86b4a5b7013405252218752488296cc33305860d1c19552d7809a027a96ac1d520f54b4e24c8580a5a3039404f52cf89d205a429c52cd8d123f22965c35d25931ab436f52c78746128422652c5a3721b7a961cfaf0b594b0635385faa57f02d422952bd8a1e2c6295dc08d1ebe13b4277839d022e00ba95cc55110714ade09386f8a56b) (q (ReplayFast.packedGroup 6 0x2884156899686930d241a548e789ce113212cc25911cd243614986dc91cf24344735185894e10b2486c33505864614230933106ba48bc4868299238d239e00d88e708c24c9c99dc5170a3e2892994c4690da14c9e7fe93269fbb1a3c27648e7a4ba1ece7ee868f1ff613b447388a90f65006e19a801b0da218fc12cc461066a1b440f2858708e213b4347834d04b1481e0f2833526d9006e00d92070d1e13b435882c309de0c241648119044639ec99493ed078a21cc3d953298116021c766826d19dd29c655d812714e1481e19a93eb1fbb11847ee932710e60cd48c28461121a09641af9206a64f0f142638ffb09ea138c2c38581031e4c2e7d4847aa5cb059429e4fdd88c20cd40b2917306564c5c1978fdd1636156400f91b6a56f3b7c789865b1e354a1627183bf09d9488e30785f08037118419a86d10c7e488c12c868f09de13b48bc83bf08e2006c0c2858684b3118419a9185121a0ca48e3825905321b7434384ed22f20efc99351c7a38e481a911c461066a1b4431f835d24461a3c19084ed23aa11c42c086d9250a0c247668a671e36184c78752858d124702911c36106be118419a9185240e007c98b9223030a13d41e28872a447161c2638872a40f1eec8eec5810b0e15748b646178b1a185a841c4a52105471e00f8260a2bf049c6dc50638d5e17ca7a8c071183139b62ad9180999b190c9424b438432333258dc33502ba4cea57ed3bd1045243619a836102ba0caa448c35f26b20ca23ddc4cb098603223d9c68f28191e8628b8b1a88c31e842308a5708c21e8452f88910f661a248af47b388c222448ee87b30f42147452787bb148922563499222912324343d986c50f4211841888891112a286c98a90631321243619a816526664ca418491dd0f661e84230851d1ea250c42a38a388f6711843d0932914c11e863d98a5b26161a3c57e84ef023213b448687b305921e8428f83bb14512bf698587b315fa243416182bb13e61a74526858d0d8a1a5435988131016136c5214afda6160b0c19a816526b64ca434791810a7a0c2499d92050f660aec7a892b7067639b2486d32914ba1ece98582cb05921a3c99487b3168613bc27681190a3a243c486802f0a360eec57e4b438f664c2c9948a67058627e416586890d1e1a545a1939714a615048e34b4394ce227c45189f9066a05948c0935526b6158c5248a3d0266151c8e38309024e2d0a3d9d30b0d121ecc8afd42926951ece90387b326160b0c994915f0a824b9450b943713e1457e90387b326160b0c994942f0a3a457a903d30b05921a3c19a8165230214f42b0920702321b449b8844d00424aea9b8c3350d1e05948c0853d0ac64814344935508de02bc9b84f51866a1a3c0b2918105960b0c2b18133240a1a249aa80bf10ce21bc43e8f51024e0aac6d2531b8d8a1faa3d9d3290d2a4c2c15d82c30d8a16343d9942926354d2e19a834d26b64d349eb86dca63727ec52586a314aa154426d880b0f5e1422903c4f3033a11b490347b38d8a4c2c16186890d2a4ca445488a70f66288452a91730a9e4d5451f854727364eea637c6c50a864d2a2cec59d18dd4c2e985938b27094c2e98d8a5b270a4c6c521869b26154f7e1df84f2a70b4c6c9948a5c8f771a6c3dd8fc8a5ef163497b47bb82a21eea98dd3df0a3a4c6c9c2915f27bd50e640887ad0a11457e9ca85410d8e457a9c2d32927be50e48ee92e514a60cd41a69385065227c41298f6110261f643f4940f0c821b743559421a8422942a1cd31b287150be972942ea8734f7c99491dd25ca285c4f8942f286f3d8440c881d0dea1deca19c2ab1eba15c41ba53dfa63650cc3d9c54126521a5453389fb14964f7c2a884db0f661422a1ac1d7024e35daa19d32914aa47760b28335065613848b986d723b950c634986c5238e27d2814c485205150be34a9397238e27c237fc7dd0dfd50b6134940ea85708649fbd3f70d714c2e98586b327ef3dbc6b4515f8d2a457a7a8c2b501c603b40cd474b8fbe1d2c7a8535582ca13849fb853d22f24d52a14c33502ca4d6a666c2ad199a35a29e8c7df0fb21dec3fe836d27a2197a4ebc9c70a86275aa13c74704a1509691d93f90ac9508e093851507c2372a841c08d2105508679c898ca83f162c405541d896e1e02a0dd411100d50661559380a82f1f4ca0ac7731775504e09b8daca8231dec5dd540f8b1a18628eed1dd262d3ebe3628faea6ab11049b95329866a4d54994540da2f20efc9b9540b8976075ca04c2ab2137426c332540785563d74a02d3dd06d920fe41f8664a6570aac8b087d306761ff49958fe896571b1c3628b2aa80708a43a2540181ce067a9ffc2991fd147ee3e0858d23f54ff62c886a10c864fee11485d4a7f33fa4255923aa7ef0cd498b832f09c2477a9fac561087a14ea994d32924b94ae62a092b8a7e7128c2b253f1894a488422952a789824a9a3f6c7ed0c2d44ce0b29132a7df0e7c1eb53ed866a4fae31f86d0a7d308644d953e7874e0fda9f2c29d24554f8e2e0805504354ba634d92e8a7c3180c46853df8d8a20929eec6f50eed4f6e7a180f1018e0ad2831c6930fa61ff43b982ab198e41948cc865f1f021a740d3848b01b6191c83153d9818e0a6472a53d782ba12ac2b253d5821204ba92cd2590ae94f4e35586dca7a3190419d8fe8a79f343433253cd8a3a) (ReplayFast.packedGroup 6 0x161a384c7850e1139ce023821a852b081c14a82388267224c11f8109018604ca713c0e703e13726098812f0162005403c43a389420e8c1fb4dbb880243c233fc6390cfd36ce24b86489b63111429e4d958ab614e262dc29d047d15662ac92d30a6d30062a8919487571a2c29c853d07564e9a4dfc4a3089526f67af84ec921715143e9490180aa3b1a3b3c7670a5923f634a91fa91f31b2495948d3937a190c4df48cb8b9e3c2a45fc27b1b9122b619a832d011648a431d8fde9133096c230470f80b21c3a449d00b0479222e10483f727ce00b4177823c90ef121c27d923c90d7039c2c3484d891a0e641f2420f84c6097c107862e908b0de4368467f8b2a18c22fcc4b71fd907ce0f9887c89ff0d4c18542d7827636320f9c1f3059e222c032806310e614440938d991b720c2c4688601297907ce44580c1017a02bc0f9854f0aca232c16b81f10a22138427f85f910e6229c4358ffb0d9251cc43b44ff861222b40eb8e2a85af07cc2a788cb017a03042b2805711160b5c45788bf0a223d9440d87d109c23fec27f42d79196222c2fc8511114e3d94435881310361f448018837066e1b443ec86c925561f4c2a388770c7618f444f8893241635a20f9c1f31116144405e80af10ce414443781f103ae019c0318d7d0a0638ea0f9c1f3111602f405780630a220b5c6008dd9027639240f8837d0dbd0b66167830a85af019c0318dbb1e2e13ec78441f38d4a07cc16c81f31ce623f20f9c2d7109a22640f988cb108a1ab433f48b18d121a1c0b29181066a457233fc8bf111602f405780630cfd211642681f3119623f20f9c84d03e61a9447e467f83e20c24a1a41f38d4a213435682d70d56242c3438307117e222c2a889010a9e02fc05e806700ca018c4588db31d420b4c33f8367230221140f98e2691630194031850318b6364a44cc6a511a5213616b886f0d5a1a5c44586b3103a1dec35882d7017a02bc032806300c2075c7f981f106ea0c245fa8e111aee091c4264859857a483233fc06700c636c42818ef48baf151c3e945d58c56113227fd1e711610b760a9906885b31aac445850f11f6015c46b8687018202bc03380611ff6216402b88d7075e0f2447b88f885af21f444584ff296e153c28786970d66206440887e50eb20b64a5f86ad10ce1aac44c869705ba0b5c33f833b0dc219042ea42d98d2e1aac44c86ad10ce153c28194bb0a1e1acc408875910321f942eb833b069a21ac15e82d88baf1b8432085d689ff1ab4433887d00ce019403194bf09fe049c6ca44ff911652dca5f86ad10ce21f428786970d6620443ac94390d0213fc16e543990fa1a5ca5b888b0a1e1ab443394390d6552fe35688670d5652f644c94bb8452211aa5cc4ad084d52de35288a6a96b1ab418554b39a1a1ad2a58c2bd067a0b629b8c59300ce01949b854af91ba171aa56c3c9197152ae2f79358868b06b41a2518d8c56463282cc63d20b137de31d8df68a4b1b1c29254a98d2a20e2938c24524e1529e3539124a94b1a543e954a38a861bba6f8d1530192403404c8df0a9431a9436d829f2475527e2569406a93b12b47ae549b808a01e2a4cc65d1a1a3d92a4bc13b1b95525638a876f0c91524e35586570db94f3e9e786b4a293452437054918aba160aa47c0ef209d523636e829911220cb4085816ca823504440e548ba2de1ad2a44c5170fd5521ea4086dd0dbe0e2ca42c38929070a4c8e9548186ae0d54064547f86aa1b741498fb0a6df0ccc9b74d539aa6314409b8db8a8fb012403d4e7b8c623dd42fd4cef9dbe39ec1378ceea8f7021c046847ea70f037c050531da70e4c72a3cc5970786170293ec0b924f9236628b851f11b117b62f68690a8ef0cdc0f2819ea8eb1abc2fb54738a8e2252a38c4e109ca4032943c0b3250d51be0db900ca8db0b1c8064161805e05849c1546b9d1a31fc1228ebea8d3151c4c4546785e21a42a32c25504e1498673e8cf104da3b3a694cd2917ea49845dc546389c214f40c684f2a8c30f3c240545384d20db29a0c541268148e61e192389d8f0234a294cdf83920caa669ccd31d8e33941368e7099a7334c134826f19bd334e669826b1cc5471e0b191c6a8bf0a34131545d851a0a4c318545b851a097a18bc255062d50de2ca85c3286e516602a85c09caf00fc72b5457840209929f1c68d04064f8aa2ac1c1201945560149154a8a70e74017473788b61cdaa28d44f1a622f0409d8d10a89f51345ee81411af9513609a813717fd512e1d4844aa26f0bf489b82f882b70a6c11d410f82b606640dc810ea89310241285447a74e14f2a22c15f0a71510e2818adea8831abca178690a77b075c832524da77a30349268e52a6eb14749ba543f85fa50f608486909d9b3b7c73d82691d9950ee507825514cd50de2ca863520de170aa17c2c5286d41f6027907ca77b50bc9de5437858e00ba9b4c05710a54d6614e823a9e373b5479283131bfd3bde9ac93689bf73c4c7878ea71dee3c1c6288f1b1bf60a242e781ad105550c60b1853ca85f09241218c1ea8533154770940d848e3aaa9f6cf5f005e045c27753d78d1e0be29dece91249a30da9ddc2cd073d4e6e08081030d214e1618286bea6e317f435385f6a6db0b1c17c5359837a06629aac1fd0e994d2e25a919896e72dcc8cc4663a7ba198a8e3c4e90a71223e187888e8697))))) (q (q (q (ReplayFast.packedGroup 6 0x328c07381b92a62323c7cf80132a66031ca9acf8f070e3242a99c061212242546458285191954c632d8ca2aa53196c64d5129aa5244a4641552989f63272a55c0d700e548962008c9ca41b0bb464843a989460ea28ffc2e71921412e1cc8397192e325420b8f609867020c6194cf58486091c6508c89171e196c81d8c9a90630374144824708060002233c467241906860d08130850b328469083f92282325420e8425192e33d42e783951062450464a80e901060a2402e85cf050a12541ca82cf0256321c648904b192601f41fc842507ce54a464d5075a44a41d40aa4e2b8bbe47fa6bbc415188d318e6bb8c6308063cba6bbc3fb07fe31da559c6c5156534062b985691c152fd67158bf5027e35da5e7c13f028a051c6804bb5976a04e45e74ca5994a09b41348ca8994b32941358d8895671b1c3648ab2a93712a4a5585ef005a0fdaa0ec4a907ed0e162a48384936b39f4755824518a9246648c81d703a2244a48cc9b5039e2462085c10b02d54cbe075949a9fc703a47b0c04900f13486074807c99bb18ac23e4cb78a8e5072463c6c90d8a231a44dc4b70af9217e046808b01120cc4347853c8df70aac37d4835810e02240cb88351136217a477c63d11dd23fe7b08fe31eb5218e12a808d010e022c044809119ba32dc2198153118d0f8e1f18d2090bf218ca91885e91df0f3ca3d48eb91fe23bc2a088ea91ff150c2a388fea5ab1ac4187523588663b0a7dfc54f20a1349e2a88fbe8fdb10cc3f6852a9a47023404592348be31a2434685f09a3b152496a4d15866619ea662cd271a29330e6618ddf02fa348a65ec5490d9207549974b9d82fa33125cdccbd1a392e5e5cd9531172e09a45ce553184d609b4605521f8a92487aa97c0b9016e19ec1b3552d815a004c7ce552b811602241ae92f8aa531cb40d34c2f81160224604c33306592e6e5cd8c0904de30baa76c6ab0b3653b2166c02d00560b32a93c63d0b8153fe2c994fe91bb0f3c46e9058aa4b1b142a587d2a1e314f48788536aa47022c04690eaaa43038c04f43738d4a153c36f833b0ad60dcaa8fc5490fa5547621f8478aa37061c29e46178862185aa8cc4bb14493dbe7b791a6aa2f129429b5515931e086452b551382ca4b62a88c1e50b05543e0a98a268eff40b43bf548b8d3a522aa86c6af0601542e12a831aaa13166c31853fb84ba087a350c6a127f5541e7558dbd05a63be26b3c5910c86359aa82c1bd036e4b32a42c34d27f248ec7f4833329090c9e19391431fb55216a42936eaa07166ca80c64b0c613e0619e86c91f0153fe14a85faa9fb08646b443a9875214c422954fba73600baa7cc2131ea553de17c82fd038a50fc09654f5869a0e22a79c53d198214daa78c36d29df190465554ed8c9617c2740cc17080a3a0286bc01721ad53ae02580a4a9d3012c01781170149539e2c994e58c7a0f3c2e054e3861e53863258f8aa9bf039c0f554dd879e13b2a41c4ab2905536e32592e0a9b312ac251914c99bf070c66f52578d56192c2f94e9b9d36495c60d4e9b9d36091c1228e749d37397c1248e9a97b3016402d805f17b1535e367819aa70f00b4012801f002e0cd49b24fcf8d3615447e7404380864e1aa6ac04d232d533e02984ec978f136c5e354bb8c7a1722a58c0ff020614e265ac17f02ee32d29ebc68727ad37e604180811bf1000624a8000824700e41cb845d0246516e0668072834f069c06d8714a5a7196425586dea4c70a6413351d58d4208a4a584de589360fd237dcf5b067a1bea698ce7d1dc2090c7554d2da9021b7a695c6c50a8219f2665c58101de160a65dccbb02fa05dc6654cbb997605fc6f24d1d9a3a325a68bcd171915349600c80789a43327469081791a61346e68d81791a55347669681791a39345e68b81791a4941ce10c8a609deb08644fa4c319dea41cc6dc8c31066e1b4493182d723aa0dec13794d2a3ab3bd4a5d90731862072c19b86d10b06023ca6191d50b0e11c443c8db9093a014c1c692d307760f24078863f056602fc149828d27da168c31b52638b7e087287fc2471b3130c677a90731862535416b4db99b72498a618d4cf20e6072ca5d85830b0e3bd4618841f29ad30c6136849d00a643fc9698333023600a4a2d8db91861535e77a81cb0b0e41cca67826d01e2535c09d813d239a30d2a6bd4d7239a2f3aa6bc1471bb5533e8398ef529a6533ca6ad4bb00a64472a69d4d3028e04ec6d654d3a9a62f42a67c26f05af533c0a382d6a9a704f462154d18276368aa67cc19027a2f2a6dcc147027636e2177c23f04760bbc80554cd9b5a2f442028da8a997009c1eb54c981661342a63d39b023553167d68fe4a0e7072ca5d90730b05530e19b819aa983477c12f54bb9dea072ca5d81430b0652dca2851d5a3aa128c29a9230a97f0704192913ca97b128c91854bb9dea072ca5d8583027652dc0a38d10a977072c2c194b717822eae09e8baaa96f071c27784e5025950e610385e3047550d68ef8fd6a7771ac430745dd85c60bbc2ee8690a68b0f5c015811aa5a70e0487fc6d108e243fa1f7c41307dd4ace34e869b14e94aae05880c509a1483624c9344a3f7072c2c34f17802a3c5a8cac2bd0631457684a91a9061543c60e1816a9fe7071c09849cb8122272a67ac48b092a33d278bc02b07ad3c26016802b27753bd60e587859f0a) (ReplayFast.packedGroup 6 0x322c91e8c9b0936325c2e789da815333d4647912d192100360048c93001a324417481a0801b120c05a800919260a04645805d020a32140408277002a02ac38990430e2a40c4811878b0f3a02a465182d50942126464b8c9b0b9e0b44006806b068b33d464786ed056d0b4624180b507ce200c16842d5820a3214040827709060a04645805d015640c438a879d0152328c821878b016a03d400a80291932074c13383112272327c253849d192e326c2e78399210a0f9c168cb8f07f201e20e9cc991946120c040827700ba1c543ce90430f1618448c581d30a4e327c253849d192e326c2e7839907ce12d421b41d3890600ac00a843b08720e641cb8455192e32541eb8415194102a624180f5005212a425584a5192e327c64c852722720e6481b40098502322c02e8105190a020413b80f5005206b405482f10bce40c40048483095212ac2528715192e327c64c879d0a4e44e41cc831303a610ea004c0a90212041caa585e7206202a41788105190a06b41408c8b0212041c07a802b0052124c3f982d119321e6c1308fa9191a148c00442d1805602a43f982f1020a32140d682811916041c08484930bce1dac81880f500522cd439f8261191a1b4c18983450d22056416a82d10b12149239fc05d0c221b4c34886290e7d1fce05482f1020a32140408277035a0a04645805d0056041c08484930e2a1e742f3903101ea00a464f87f31932149c89c8313191a0984308881788760e643a747f3990a240c3cdc05d0c2218ac39fd3551919124e39f8c9f09261d3ea0e8c968e7f507464b87f3091a32622f3c0a905e2041464281ad0502322c02e80810212041c13b80ab0e7e121c2428c971932179c1d1473f8056041c08480a9020a32140d6808104ee0a04645805d05e202ac011801d09ee120c064879b193e1cf40148c9b214e03ac6478b8f048e1d3c64b848d19321fcc2e5873f191a18ac13047f38cb2189c36986908f3712242498c970e9f179ca9b923685e3007401184f7019648f4064849f193502a60828c85035a0a04645827701ea0074011802909ee328c17880cb247a032464d849b093a126464b8c9f1932173c29380a90fe61e6c6d9881703a718441308c8c815348f464d849d193e126464c8527015240c43e181570aaa05d42b381d31f72321a178cca30e9e0414642808104ee06b41408c8b00ba47fc38a879d0e261f14811802b05e2327c64485cf192e32841d183f30832326420a8c9b0a4e319464a4c898502322c13b802909ee36cc3088261191a445468542f1a3fe00ac8778c9719223fcc1408c8b0b9e01740828c85010209dc0d6871320460424083801500520b3c1788d0b046208bc3488c8d03ee33d41308c89191e16549fd91caa3ff1254248953a8e9f1aac6518105190a06b419d8281191601740408109020e09dc07a802b00521a442cd8261191a07f4189874f04ae184c64c90e1015640c40ac85231f521b8a870c02b003a008c27b8483091612542268c9b192e4a9c870474f810209dc07a874f207a40c43868159092a12442918c971f863262140d20d050140de21d83112a690a2e27b8130850300a411c4277850209dc0148239050240dc651828b23fd1e36094878d109940de1408277005240da2f6c5e90bd955365f28330aa9738ac650428199160a1c649827b191e13dc0118277050254cc5c7801d104e321c0a38c9c8503322c1448ca30502323413b80290ca20982aa4c6d50c521a4220cc41921c1551e162931112f5551614980c9056e12ac828554389ee04b2a33c2c70212519aaa0c5e1074554fe21280f100f9413e149904ea23344646484fc781d601f227bcfc7190e13dc64981c521f743ec64144f79f8e321c87d8c83038e13dc64f4fc780163f1a91ec0d701b648f2a9ed1df04cd54e62cd862b0be543e61338453062243e2a1cc0d901aa48f6643800b171d47fe8ff8c929f8f3f1c5c751298016321c87dc13d193940dea9c823a89ef327405880c31f8e2e3c0058c871f3a04f400b8c83192213dc64582ed047113de64e8fc7171e002c643813d190606fc64280b1050e32840a38b8f1f22325403e841d084a325c64d80db09ed3f1e64e91c5028e06e46434f7b874a13ca387c0d70e1d1e3e7ce8b8e8e3b03b47bd41b1890a0e5c21b4031853a12a432c400b99421c7464b8fc71946002c64e80310926121c64f8c9b084a3e5a018c0e71f22325487d8c8b1f8e328ca1c9129247a00c43c78c83204604ac16790ab0362322238ec41d23b106c60fb822b0486002e6489219191d00261898158800f06c402d82d3000e410c81b873b001608c2003c00700121c72a1ec107287940968128072aa7732641d18c96aa73178c65055379936106465055358c22099aa99c06101d20322a98c405193954a6211947ca87309dc13c827b04fe32346459439194521de32d8c8e8ddb0dec64840dd805a3ed2018d0fb191609ec073805f1f22327464a8395192242ac7cf807d191200c421281f70486326c24380dd10ee1bb43c78c85204608ac16782d3192609a41be91ab191943ee7e38ca3053a178c11d80171f3d3f1e320953119063f1ca948c8e9f8f450464a84952252327491e878f20463f1c64490fb051e54d287dcc8b0512173c0fb823119220b4c1c390fb192554a6073807d084a54a2a98c0e72a62326c212807caa63)) (q (ReplayFast.packedGroup 6 0x29020a4c6b902921c8c40d47419df23b3c1898dfc8e7f501432f472b890211f41ce84528e27079c2c3470b97ca54321eec3dd06511bb6015801902351b9e04684a323a1095e12b8ce719aa09a467046158d9e0e22309c4c70901179e0e193f28ba3070c80645cd858651b22abcd530aae34240a28bd28aaf04fc09c8bb88a7f1a1c34782fa8a4b4d643184501866e462227ecc63081231b227bc337066605aa250c59b0b2a1812249c6a9090747b417d443b81e23e5221ccdb917e90f9e321865c86ef190433f4345855a1b9a18ac24908210be6222911285e3027405980e51fa2098216fc63b08c10b56072809c85a31a3434282f8851747b497c41b5891206d43cb4285853e475a140c337071909de293901084af095c764826d1ce9095e137826b1cc908be06d912282c3021c19a816083fb038c8e64161813605820e9c43f035f18ec8a6400b80721024a554001801600020d0d00b047505660248f9c80d71074623801900f5002e0058c8700d643ea06cc4251f8d02a624383fb217d029e2ca85c680032e3c00084f7025a4712036c39b1aed01ae000954280bb03c4827400d86ee1b42004c0b51f6900060008c83225247145c7400180560034651806b0e9e00240068ca3053a322c0008299191a00540598293191e017480e82cf05150176123878e800300240068ca3053a322c02e8105190a0a7c6498299191a0c4c0fe8293191e50e400080c7010209dc07a802b0e721cec81e87272086095c0ac848d0c22029a035c00d19460424083954a801b00040048105190a0204084810704ee0034647828d051e323464580a900d60a145c78ca100da179464b406d9916017424a870d01a60682035c0a90e7200240068c8f051e322c02e8105190a0a3464681fd0002020413b91ff0e1a036464b806b050a01b45c740d98012031c01583f6815304146428009001a323c1488c93051a3234189828f191607f400080c704ee03d4015903d0e4e095c0ac86110c26029e2918453193100360068c8b19220bb4145400d99ea00ac006848b092a326c64b841919410036a1c8015001a2e3c32d8ca11f36326a006c001020a321404082770012031c01584f7001a325c2e79115045d00361fb8fb50b960fe438540018012031c0598105190a042408382770056007401180a7035e068c0d68c9f190e324c7d2800b104e0a6c6518b8f191e322c12382d1192e54c400040098046007427b800d0192002464382df01b2328c38e88768013002464b82d5193203646518281005602a424591ff21c2326c2cd841924ad02a60828c850346074c16a8c9901b2328c0548023003a13dc00680c901960a04645805d010209dc07a802b005202ac38990310f8a30cc3248c8d0c2243e20e9c009192e0b5464c85cb0745002606c8ca30152008c00e84f7001a0324065800919260a046458105190a09dc2e7849503a50b5606c8ca30152008c00e84f7001a0324065800919260a046458105190a09dc24882d5192e173c0e9c2f1190e068c0e942f18196002c16f922500022e3a16ac00d0212041c01582d187ee1aac34885db1941074e040822f059e422a06cc0a90046007427b800d0192032c0048c930502322c02e8105190a0204084810704ee03d401580290daa1b643488c9f035e036464c848f0a4e02ac38a90310f3a44e418881d304ce323461985cb0cb1074e308859b102d02a6011801d001a0024649828119160424083802b194202a464b882d083a2e3c64e8247191e209c0a38c868153008c00e84f7001a0324065800919260a04645805d020a3214040827701ea00ac0548ca30b9e33d424a8c8f2a66209c0788b8f190e326c0d18c9101561c4c415910720621f1464c831102b2148c324861108a502a60068ca10012324c0548c8d020e042471595490cb102a60158105020e04240068023003a13dc064828119163284715849301960024649805d190a020413b80f50daa1a4436c8c9f035e02ac38a90310f861e740548c9901b3189c48140a9835e2cd459b83990a4e44e421d843502ae0c5430a854b0a02155a006c00919260a04645805d020a3214040827701ea00540118b35166e02d424180a9001a323406c81d3192e0d1465190bd0956129464d8c9f193206bc2939225073202ac821871520621e2c3ce913902ae0b444268435062a17342e882f083a703641408c8b0152003464681fd090602d40048c9300ba0414642808104ee03d425384a10952327c64c8ca3035e149c30987150e561e74188882120962e3c1238c91220e323a06cc281191602a40068c8d020a321408480d9192e129c25084a9193e14fc64c8ca3035e149c30981d313b9036606c8c9b0502322c054800d191a07f4241805d020a3214040827701ea2cd459b82d5194612ac2528c9f193206bc2939225073202ac8218715105e40c43c5879d0b9a174489c8157109a10d418a82f189fa425a16ac1fd090604146428277002a01ac2e7874118661cb40d782d1193e0e642518c9881b302a40068c8d090602d40048c930502322c0828c8504ee008c24d90bd093a325c6518c9f0b9e06bc61940a98012324c1408c8b020a042491e82f11936328c24e84990a7e02a406c8b8f01aa034c64781a1a232321a06ccc85247a326c24c8c99093a327c293849b1946002c64380d9191e0684a9f85f48343) (q (ReplayFast.packedGroup 6 0x3d5c2188fd321c113760898a5b14a6150425b84dc897b15dc37c8a490d36044c52d850f0d66204c40c881b0ec21bd43e885750a9e22ec25e45778226296c524850f0d3612dc51e86b3102612ec51786f90d260f1427981110aee07444988461244e1f4a2bbc11314b62924287869b0d66206c3e885770292153c82889f88df3292434d811314b6143c2a38a3d0d66206437a8721097615c451783c509e604440a489f91f16190437c865e8293049c0a447218cca1be6154899489bb044c52d8a490a1e3f3c52944bd9f1627e4370833b069a14e442c8a0c885b292419d835321f50946199935a8463204c3b09194823f414c08f41f7885e4344216414f8c021b0a092c11314b6075c0e88a1f12620c0c19b838a824308d41084113949237c45338113145e3b2435e8603132a1ef449886f90ab604849cb8a5313f215147fa8a1f055a073c870932c824337c45338ec9022628bc36086bd059e0c148028a630d3e180c52f858b0d2a1ef449886f90a9e156c2af8a5309b620345068333069a52349698fe88227311c4fc90f9143e1ef44ca82ad1262073c03883750eea1d1c128824f03ee1ddc37a87b10e421be42a7889d1142426c32f84b1097a0a245248515029a053c09281210226410c375873b09ba3fe411850f99be23fd45334c47988e2922870d4a514bd311e870899507f237c4533812722023f9c623947d09e93b266f886a514cd1ef66f88a670d4a441c3de90f90d9e3b2287cc7bd220e1b440cd8bd32366161a3dec7bd0df2156c2af810d201a03fc27747bd932a43e450f82ad0df229242ad8a5309b6441c2a783350da2448c51e8543222a054429687bd0dea42dc33251159be2299c19a86d1224618fc87c9115132a287c15686f90ab6294c9cb86a5220e4ccc0cd8bd3270a44643018a2ea24718f412c5119947a465c2a184b516e5445615890f98df237c453386a50aba157c883889f11460cdc368947f019243e41a6828101e2161a87cc6f90aba157c44f88a31be2299c35283370da251fc06490f90ab6441c80680ff28ee03942c351079be2299c35281e5143e078c4ca82ad1492441c517807d00e214541588c42a20f438452481e5143e26541568df114ce1be436083050d7a227c45190050c06298c52f858b0d3e1a542ad855d272e294c8b684db06c63fa4320829d0cbe0c043fe82bb101544065178a630df2292487090ed284543ee4fc8f9b857a3faa764c6d121f60cdc50f8ec91be2299c37c855f1fd243841558df114ce227c45186bd0b0e12b402e909b29a601147cd4ec99d92065a87dc33b0da20cdc50f949f0b0d3b260ca8ec8a1f30cdc0f28bd3298637c453386f9113e157c2ae86a50da251fc8a990f3a32e161a870c6f9038e430e09680fd021213ba84bc33721e61402827c54502a62bf26f8c6f914921a6c2ad8a530aba157c44f88a3212e287c86185430a8a28f449883370da218f452f82590d6a204c3ec8df106aa524c8274df1866e07946f850c38df2292434d855b272e522285fc6411a25425e524869b0d6a206440e86f50ef641867ae8bbb095a47ea689cd130d691c262c9905888cf467c23391748df3227c4518ccb0b0616042568709143e41440ef89f91492049c830833b06aa0d3485e8f67141a4b8451782bd14ce147c37c5061a4761b84533864129311c262c084ad0e1216042c18ccb113e228c85e906125c2299a830c8a3113e332c2c18581217a1b6c34b9061212d42f624f8284a12f45a42c150858a2e457a384d23b0dbe1b8453386970c821c22827ca631e722652825c363245d13f627e8f36a07b138498090c8a06f332c2688580a04708142d98fe4a03b158c29d853703821a1c37150118a7614dc89e86870d164d3494f86e3235618da7d2cfa50192158c6964fa58ac2443a7b5c0910a963dac13a4f958c963dd431b4ca78d5a44da133c59b0b3e099a652c191070607b2644cc89194a329a764c4f520fa161a707c0ed03e1380612e82109b8b0d343258fe89b870bec17e829b034136ce7088d930276307a120c29b0481367e2dc86089b370ab47704c8d991a1b7a6c3c63b245135de1a68c8d2699354e2a38d27896e4662685c1d5213534261148e9099eb46643e985732659029e31c80a699cf18543184ce1866653d2651c6c9057a202a650c6410cb637143714709a96619721dbc03f076e1c240494c9f85f21a2c6d84c9d8a1e047a64dc19f032e0cd4a384c99827604f45d34c978a8214346934c9589c21114a7984f285e3165417c863d014e37dc100804d05e1324e2f18c5a99231aac2ae86550db5323e1e394ba991b0e2c1c494830db9317e630845b18bd322e4598dc29913023c6528d8704de367a643c3a71f69321614d90f4990702cc8804c47a00a4672619c0e101452fd635586de97df430c36f44998932112a247c48f23792f4e0cd804b03312ee605680b703dd2e3e12a9398966f1bbc33b85aa966b03fc0b649dd80964b424edce3f08ba333a0dbc0ff036e05b2481c0e110ef012c04f482d8aee1f24295482b818e0a4c1468e309043546452148178c76366a401c5a305f11fce61b8edd08123b623e2c7c50fe62fcc1228e0e8fe709241218bf08f8b380c5f782471c011f0e023807a8f3b45dc2e2479b896e19723c7d421149d1d261a693f8849b1ad43a4824c8ed719dc7b8474f8d36) (ReplayFast.packedGroup 6 0x17c634686890d1e17dc9f285f0a3ab18bc31a82992981298e14b8a62a3a32dd48cc43c7878e549a8e5d3fd0ff6197a258c645096219728e2c6030d7a1a142e24cc5a73613ac39045978b2e40541e185c6998716640ff85c2996732cc662417782ee05f40bc8d2e82ef00040bb8cce9967330c0bf8177196546fe3ab946480130e6c20b8008a37b3cd479f83fb1e911dfe22f803f07f60e54054877f0771465634891898a62128ca2543dd8b9a0f74806427788ae09da8b4d1691dbd410602f84952081373e3488cad89d2139c0174c8b8d36331a459c8b3191632b422f8dce9ce707fc73951699db613ec6d2515f807605f48df514f8b0e06f42c051398a86164432187ec94931b7c2c18a490b01359e34c8d66a253031422551238a8e4c1a726c13f1c990f761ee83308bab12942ea4c3f811630fa824c0812091042e0e08323021544867e893a5230d44661a68333065144568388300a213018402294faa20f3c7c4658eaa8c17182c78c50438dba520c36f4083810609e482144d581e21352880d3750a222be287dc34d050143e69ba8ae70a362c7a870c6890d1a17ca85ec6ad0ab61b7a851c3632925414e64385faa09b139408d5003a9ba1a2c82c4ff19c6a0f1c3064fdf8d8e1b245024fc58d2a47ca7d7c33d1fe247527cac6951f5d1cae367872a9ef712dc3324ae98a8a2ba27abc64b22993c9e00994ca9e2f16543484f05878e029a764c4a5089537c65e7814317551d7624d875c9b83008c08d4c638b0606e463047678ece46522bbc53f053615da0d6c1ad035636fa630cccb03d2160a62ec33d2329311e3468dc2978f295c49681d514352eb62e384150b852d4e78b84f2927f24fc0eb894e94cf484c29b4a638d121a3ca9e4a5f88664d0252dd37f1fbd294e2cd8f94949303bc85e4a3d9b0e1182517c337267d287e2a18bc6941b06f489042598b4e096200dc5a70035226e061889a932b12345d641b188ae06c2018c5ef006125ee07890a2928f166c92b49318066516a481c18f120506de0c281b6917318e48844173837e05ca456d23f0c1d228e1af948c8cfb1b1c33e48a180a23f1244fc2c7287d118e2a48462913b1a9c93f489b86aa4f6242cc139289920ce2b192ee8f7b0b144bd479387363dea3b8c0e1229d1cee3498a548bcf14d42f3472180a21dc237cc28f23a519de08d8053233d15ee14c862b22c915de3438dc089fb13f4631840508020ff463044fd89fa15dc205840718d515de793840d18b913f627e8f288a1322e478244dd8232045c2ce44d7878e11e2233c29b047d10ee0e881d7128d10b628e84d720050e163ec86930a8e413433b87d285bb07541c2411382262922092c5471135044e16e8a670d36044c52d850f0d6620743bd81252832287a16ec42d147a044c52d8125143e12dc21d84cf05ba489c0eb8b5308c207b216ec113085a10ec2678a2f14b628f425b854705ba049450f8b8726ad10ee0898a5b085a28f425b854705ba10ec4688125143e180c4ca8a5f055a1a548cc443ba72e2e248cf841f11a110b60898a5b024a287c0eb842d145e12eca04442d885a10ec52f8695132a044c230922714b6049450f8ffd14a615049e4443b897a10b40898a5b024a287c0eb8a2f0c7a0aac233854114a60f3c27086d1106613cc0c89463031a292453181951f5614e41f084810876387a233c11314b6049450f81d708cd10b621684dd1262044c52d8125143e0b740ea8549145e12ec2be87cd0f2629240898a5b145e12ec31e82dd079e20cc531899507c201c420744dd885a12f630183c72a4e1a2c7fd442d822604940f68931085a297a233c2dd097615f43e786f51eb910b634a8125143e044c52d81d50a920b745ab9416824b29240898a5b113e228c25e8a670d4a0b740928679244e52149a683030a9e27e42168509147a1ec43e6916720060b7c498412585ba12f45338a490226296c0928a3d096e10b42a785512476414452989f92116049c2338dd4885b044c52d84b70a8e0b742ba87cf0dea1f343d887cb097a299c3528a490f3619047c586dd13f20d342848a0d0cd647ca16eca490226144452d4125897a299c0898a5b024a15042a48a5312623ff419b8a2f27221b4425d863d05be283439087fd100a1d843e882dd0af6153c91d905122e20cec42c89f885bb297c25e8a671ffa28bc0898a5b27221a9445181cb05ba1b7491d93f90502158c1499533132a40f410c8f5085bb227c19d835506ae0d4c4fc919502a24fd48a941259492044c52d81250a220b742a7842d0f9615d425d8ffd145d10b616e854f1492044c52d84bd14ce049428890e10fa618f433586d1066e0f3c7fe8931106628bc801924714c50b7625e8a67024a1a9491d9051269a0cec4fc8a0d05ba1d848ca815122e10b7625e8a670d4a4d34506923b0eb610b2092ca5305ba24c419b86d10c7a43843d787cb0226296c524855109b612f453385110a1230044fc81cb06a6049216ec4dd141a044c52d8a4914a6154426d84bd14ce0b7482787b90d2a1f2c52f83cf26864e4480144dd8226296c5248a530aa2136c25e8a670d4a227c45194850e920d349a683030aca27e406181c30a22142445687b112621f3480144bd89ba138425e45338d1e1a1c9a685331f911376524869b0226296c287939714a6150426e8a3d0d663f3c40984ad0f72)))) (q (q (ReplayFast.packedGroup 6 0x4eaa169c6f705a6156c43942d385a621ce3638a2685a71bdc157834d066614cc2b08563108e229c4398dc50d4a3fa41818893026222bc196853521d6182410e8b7f16922d845b182d31dea266a457c6230da1229e008834d185e35dc670936f0d12474c12d911890e70abc1a6884710ce2e3443986390c0a3e244824873a2ce0aba433d10121f1214e1298376908f1b1408946f7855e0d343708333258a1b1436391670c462bbc259d24322e90b66222863b230e14ec7bf84e902d50abe36489fe83e7156c2c140c189661c3a05fc6f70af902be32591ee813f51bc0cf40678a8a2bf2032c60911a1018e192816e80c308d483140578d66343445e4021a87a04b200fc59b0c6e3dd4960401d98be2e7a008c02103e601940318061003a004404f811b03ca02bc93b80bf015e07cc0108011003a007c47d809f02362e640f2805706062f9c60a86030182019c030813d027e13ec5fd40c1a41622d4031806105ae35c205fc01f10e62e62057c02103e6004400e801f11f6027c08d81e51732015c18188b500c601847788be7015e180442988af24de401a057c847173207cc00f80210022007447d809f023607947788c150c0622d4030926f2416306204fc8fb00ae008400f8303015e235c5f390051dda027a057cb9911f6015c010801f06060b64433809f0c02214c15788ae813f008447d806300c251441c186d109ea2e646cf802111f6018c030945106fa07cc00f838303ca2e6436888670d7622d406080bf015e00448d1809f0dba19643118cd285b307cc27a801f11f62e6435d8021060622d405f80af00c600447768bf3182a180c8d1841f0b0e0e1c1c181e506fa1b4404f86dd25a6188c4538eed116a018c0308df105b2482c9394c1580ae008400f830324952fce00f88738c0221ca5f3c01f11ae40149324b9991a2007a47dcf99003d229e9278c8890fb0ffc758486f8b2233320a4c5170291219e010806300c2155c1c39450803f007c423483b8792029a41bc3372065007e00f81f289af309c60b824318810abe09382ae87d318f426b42d980ca01841f482d91766090c5db42d9848a092469e401f85b2007c05f80af0566008441b81e506a60a0216cc2d9003e20ec01081e500c60184185843890bb1b1c66343e980ca01846998bb1048e34d200fc0bf015e0acc00f8111114e0aa41f4851710f9007e0ba80bf015e0acc0328061003a004400f821b0552046c428cd3d176e091469a478d8a96331a396c69d279d1c7e60a8e591d2a092461242d985b21c7a157c06300c20abc5ee471f8042004403180610aae007421c81e5023500865f9802087d3018c0308c432826353a010c02110a201841f48c1924fe495462143e987d2214412392551a0d0fa60108851017e01947788e5d1f1e49fc74c402190a202fc42e8bf31f1e008468382470492375a010c0bf10ba21445f98f8f00ca018c030802117a202f65e682431795008605f885d017a2fcc6158f8f015e07a40c7806500c2008460e8b9904de375a010c0bf10ba214405e8bf318563e3c05781e9031e06140ba80211ada219c033806110de090c61e8be709f60fa41678229061a180447d43e981f606ac0308067187a214402b812920ea1e3438c871f06223054393872d02ae0fa42918c49231a2e5a437c0bf10ba21445f98f8f10de01841568c0a9857214405f806300c23bb46f88f8f1856090c93a4df1828a04fc1228d029857018c030926a97e7007c0108011044235b45f9886690bb00846b6886700c6018400f909d185637c442e509da4aa2144032806300c235d63e294d3028e04f416b8243179930ae7f28bf38c060c3a157c06500c643fc6d6402190a221bc05f80af00c6018415782a729a6008410fcbf31aea04fc7114021843e214443782a7015e02fc15780bd00c2007c0f480210ff230ac0c78d07172e09846c8c6390da1341e42880651a0e04fc73882451d31341e03280631b12237e1228d90843f214443782a7015e02fc157805700c60184008801f043e237c10c8c0b1b1204fc7384021817a02bc0f480bf055e018c0308011003e22d40108335213a097c471cb9719a604fc6444021916a219c05780bf055e030403180610042004400f830f26e21b4431e863901421134130865911c6341c5cb4d6d803e0044428806500c202bc05f82af04363a6a601c8f30d7923167068c03048a385a432c64327552186291844a810b02140408d6c90a3231402b885110c24a7c43288538c02214a5e4c1271af92316468929f10c921760318061179e2f2409c8bae90a34da4462885d0b1602fc05782b710de019c031806110a24bbca69909b0ee612b43ec917b084d231694f8057118a214c3018864918b4da4033806111894bbe437806300c20aaca698bbaa5a30cf4a298f5aa53f4b544335291a32e065a93fc06500c209241218c28a48f1a6492352578c86044a923c6431a2545be36394a29b73143c08f4867a48e21bc0318867210a21f2433c06300c236e4032806310ce21f417b8f65067645ba923cf99114d48fe0938da4972b30ec5ca8c42a47b15148f952258b36484e325929ca41b205c3459186a3ff092461451fb84ba0cba8ebc0532765451634a9290837f13847b14105a28a04148d681bf25f535de199834d26fe35da250c6ab0942192c8f790e70bf517de34c869d1345) (ReplayFast.packedGroup 6 0x4e24466ca290a8e288a461c2af271223dc57a854115d922fe57d8abf112f2bcc447c6b903ae504236acf77044a1b8a24ad3f702250e4e3258f7686d70abc35c938910261f648548af70a822bba14dc1a50612219c144c60f1e3109067c488671e31083e1668c86834b0a6c43a81a50482157c08b8289245e083c14e888e841f090414d8875034a0a24307855b0abe045c806812d0aba0c3c17b8ef91eea083c3a08a9c85130a6c43a81a50482156c2af8117201a04b408c855d02ea0c243078ef91b7a37f402d8a7101f6083c059949300f243b462a8f0b05123c7c24a836b1eb20a3c7678ee101aa40aa1b5d5071d56232c53c428985260a7414c94290e8226a2107cef11c5a0dac1588ee0834b28ac120855f0aba156c36a836301923bc436c86d70536045c80681190c1e06943478579190e161c98887bb01ca512ca6b820f0512084c92082e724c10a2651892e7145906962af855d06c603240658ef10ab61b6436b900d025a50d46fc889705e60b8487090631c5a3aac6de8f1f21da0e4c0d282891196410478548978d222d2495088c327de13b242ac2af1462288c513854327111b56120829b0232157c1848c8506ce02cc14880790c1e50a44c3429b90ea183c14d86d5245e09042ae830f05623be47708a1106d638b477884ef053a4f5a36ac8f305360c24120860f10aa3fcc36e86d50ca60a7414c95071d9e29a412a8a7a90ab0224045874111811b5612083090c1e3fcc2ae8ef11aaa36f409a8e2c853709042af855d0dae0c3c36a83630c1e0a6c0f191d9214a155a14dce2d09de1a2c64d8021243a0a6c6de46d5861e09042af855d190a422c1b380b30daa01f46de8d55026e315236ac6d90dae181427782b78d161a3c82941999bda13bc7789471033109061208bf50dbe1b8430291cf0d0e1ab41848ef91e3a3c2c15b8dbd240204c482a91ad018603140ee84f3032e41f488742b794e2140c550833d14e9090612082b7032a183c187821d0562125e7708cf104de39f215bc60f061e087473e889722e654bc47988d2853704ec62a42418da245b4307830f0482467414d86ad06c6234c05688cd10aa0adc6cd429b98aa3c745f783670d561b54063829b05220fd478f8eab28523b847858497119622fa120cded048245ce35688d394921b6a120cded061e183c368916d17de0d9c12086ab0daa02cc14d82910c763c7c03e942911a542868878ef1214203228b6c0b7018603140e081bb184a443c23a94d68483422c184916d23de1b6c30286871e3a3c7c6de84f321ae405c1208f0b1d56140c4658ae2a2db1b5414f8c2517dd45761a693532699456634491189fb754448a985870aba5322165d14302da0b2c7ed5153aa2234d42af8e7a8967156c2594cc581c6028a008c011198930fe0088c3ea27b0044a434cad802232b26bbc0111aed29260088a488e43004439050438022410a37cc0110df1137600884dca12f004484b4fa580223e92646c01119191e76008879c8dcf0044373510f802248422cec0110b3905860088160a073004481c49018022240202ec01100b944060089544850b004414250ff8022510287cc01122ed42e6008915c9a5b004469650a7802253a24dec011137942760089364a12b0044a404ec780223b1a1a4c0110691420600893ec8f7700443dd5063802250ba819c011254d401e00893729f7f00449c14f6780224aea638c01118e122ae00888aa9ebf004484a4f338022474a794c011236d209e00888269e2f00448ac4ef1802245b2776c01122a53a5600890809cf7004485340c98022032272cc0111ecd00be008802e8af300447af437386e615e271bc1d5177537c60ea90649baf0ab47bd4dcf839e0dd26b6c35d2662188c7f4411f8aa2047a467cbbb1eba072c4674d3d8ab6461a69ac01123b934366c3825891cf156c6ca88e70a75341e7d585fa999b0ab44c34c5f9b8e3cbc7998f291c6e510a624d13d0a7530ae008913100ba20da612c011018a4aac9084c15855e4e224dcc2ad1371303e467865c8ab3156c47d90370d0e15625fdc0110d5632446964bf39f7e413a5f3c59b1cf52e7e31d9500973318ec7ab4b6196c235a25c6c69b15c12dfe15689ba93830ab44e04b61a37e1f7a5a8d4ed128e3e1c5294b478d0e512c8c4910e8c6f166c3258636920b1aac4824afd8d32331a572c0a510d2012c2794873814a21a402680a68c4f0044a47897b16a10c7e00886392452548c2ca9099063e0bc217cc44505f252fc29d431f85f20f4c12e831f1b9d10ee2ad868b0d0a14dc31388d6855f21cc1578ff685a72d2434842af802221cc27082af09da014c169833502ca45cc89992bb073a0b2457e42d390e613842768053055e2d1c5b186a505a610ec5b0801109c213b4902839d088a4dcc78b930e887707b43628ae515ee10ec2888b5696c71a9447d4b4790e6138416982af168e156c736883318c12d1e0088b6310e6481427082af09da014c1ce9373168e0cd40b2917315fa4aea5a3c01110e6481427084ed00a60abc5b1839d26e6219c16986c503da2d5c49f843b088a4c3c2ca86910d5a41545a381cf14e12d8e43984e1055e4b945b0c53d02d219da5a4c011217110ee21d8af695fb00449c1832f0dae477a47dc0110ab6303c52488d78ab61b6a1afc35f116b194c36e48af8c82072c37bcbbb27ba)) (q (ReplayFast.packedGroup 6 0x24ec2a28aa286d70dac2a5854915ad1c1e25b91fc86d7253c2a3894885af16847da94ec834b1b840dd8bde833302d406281e880ef069403b834d185e066487d82d71fd201941498dc522a6118216bc1a500ee066487d936f05ae28f46c395110b0e2c6c2ae84cb21710b5e0d28077033243ec9b7834d185e0cdc1b58fdb05ae046415c94c302ba52d48ae42d789ea067c02782b8833307940cc8a3d06d506661a681e503c2076c0cc8185259a3f246048689187e1b720ccc4ef0d0e457203bc1a5066e1b4403b819900ca3fd47cc867b043a1c1c41c919d20aa261c2b682d70c0a215e0f081db06fa4fe4a4980c890733fdc27784e5013d1c1e10e8477243a13d482a901b130e15b436ac2d70c0b2ccc704813f1ae115b610c8a2a876f442c1c540cd821a033214dc37f2085066603b86a5034a066408b83b71fea20e4270856d0536530a2b6c1a500ee1a9444b81991fea20e42708065066e0edc08c86d105720a041ab856d0aca02d4050456da9b618fa1dbc0770d4a06940f281db1fea3e6441c837d09c250921d4c3a9076e116c22b8ce8876f3bf422f8cea803b007442b845708be2e8a1d4cced1e1a117477f429b821a515491d41998536069203bc1a5066e1b440cc863b076e045c57b8b9900ee1a1c27084eb10ce2b0434381e10ada0ea47cb847a8adb414436f86db0cf60df484a86550c1501de0d28199076e045c57b83370da201dc30286ad0d563e2482a886709da405c79f84711bb615b436b8b288adb15b4a218f4c8c0b06940cc83b7023243245cc807729860cdc6f7811715ee1b4431d886709da0efc235802f2016477c06681c3201a15847da86050dba0e2c1c682930cb21ef418546058db218142ce929c8c0b181467e8e8d04da3b52066ca9d0dbd01de5cc81a503320edc08b8af70232115419b86d102ea44fc03b86d50d5a1aac7c4867b20aa219c27690171bb637fc63f8f3f19fa0efc2358bd9010203ec0668033005e3d1404981f50e0d2fbe1a9952f21291b560d28199076e0464864913f1732045c57b83370da218ec43384ed08d614f436a8fa1018e12ac36e837d21ee33ba36ac6d50dbe0d5487b8cd2973306940cc83b7022e2bdc19b80872036026490e8b990d0e1a2c4338bf917de1b74881838c97df06941a9908b212a1b64253922317dd2fe643390510db634b482a865517df18145f0ce4b17f231fa5ccc3370da211dc2764af7866e1b4431d81e50942530c2349455201a2bdc2af8bf488d3156c42d846922e92bdea2a900d0186031457ac55f15db19643704ad9a8aa4034569c55f0dbd128643c809908ea44c42ae855f01924254a3f94b50a010ede27783370da21384272809f04ef11dc27a409f813e06720ccc1a503320cdc368863f0536133c0ba886715a61a1c34784e109c62d1c2758277094218141f98f491e7e3cd47a28cfd08ae0e5406883b689432d4452984a084ef219c08c8117034a0cdc368863f099e062c48180a1016202d40968c870aca02bc62f86051e92376c79f8f451bfe09dc7a64ad38332069419b86d10c7e0a6c4338119099e13b486b8f6717c22b6482a88391f123d246ed8f4515a6240c90e8e4b027631fa56cc1a506a63e2c48293590c1e4674a35898685370cdc7fb84ef09ea139427183d70536013c04f4ad399fa116c569812714e52b06a619455021a1b7a55fc6df26fa1b7227fc4ff07212a768ba94548333069419b86d1112e1a1c0cc8117023215640f28a9d2262157c36b900d1f62530c0718ed6953b4aac8cb8a79a01a530a0ccc33728ee13cc8f180b3016202d40cc4897866e1b4431f81e5112e045c08c8a9d14f2157c80690f329852a762ad88d70c4245d253cc1e522621b7c8cb94552985225e43c83370da251fc53c855d112d29e636d8c250ca2428244bc55f0331200e185883686d74c3c89941a586d63e640d29229066a28ac686863f1ada0c121b5ca11034a200c230836b11e6219c15788970d2a29e457c8af103ae1504a0b48f3888a44ca44bc89715f50dae43382af153a1a544798adb06d62be254ec2af15f62bcc56c869306d5200e4018d0d1455200e4018a7b946229c628b8a2490ab2bec28b8ae09007200c42a4a498a2e2b4a45fcaf10a2e2b72401c4e11cd90696508880314524e440d248af84aa190c9cc92a527550696157880314561a5451481d7196e288c15581a50d4a2eec3b987d314e213848bc90c9130e0ac410c8e70907313bc27681191e120f5a401ca11034a200c2af90c30aba28ac92e90db214608741588875130e34d477880c9055a086407594d31c05200e97088af0b051bfe3528a4925c1069643a81a48537475c1eb4241888a2e620d2d2af0536153c0d282af0482138443386ff15822be441c8af08dff219c2708a78848328c40d288670482069445f84ef0dfe23ca120ca31034a219c0d28309048222fc2778119022e1ae460a88130fb213b41d78f09215200bc1eb91df14e2200c089483983ae150441c48c38a823f3a1b5c1d7196d0a6e0d2886705361ab445f92af034a230c1b586ff8dfe138453c8a308dff046435684ed075e0efc83186910b1216ac37f8a3086d73fdc27a83af0db60abc1b58ac115ce2be457881d72571230e42a930f22e90dae461864b06d522fe0d28afb15e614740d288be94f30abc9c48a719452150451348f3855e) (q (ReplayFast.packedGroup 6 0xe3277fc0ff0ced3bf626284cd212a2fec2af94931cb13be624e849f0db52a2634d869d151137861e284809a2f0f2c65ac05109e907160e381c50dbd2a6634e8699153111ce0898a15140611cc4f74b9d9a2e32d45ce8de0935b1b2436289ac95171a645454ed78d164e7c87c4a8189ea478c41c4935926a15242a58a80926f448c4e38549122924d649a8547126d25e6991897898bf352c62f49778a9625da545c69b0d3a2a2a592c5430a8e2c92533c68514cd3b3e5cb8ff69d27288c2a18a268217156c0854e7b86161402085c10b0dbd0b2e19986ab069a0944259934d0dba070c1654e6d92da150c4ad4b058a8a2c12717cfe120fa51da47fc25511fd380e0f284609bfb28642a38a129bf3030c9a745cda3da17341804a678d16156c53388d69bdb1a6c34c8a469b8b15740644dc3a83a43bc36d4d878cfe43ac328844a9ae31a645804d6d8d5a44548284d07809a01440cf4cfd838e0c0267ac6ad129e1b7414e83008f3b045c08c879c999b0f0c6664cefa63e1712168c6850d1a1a2c6e180fd025a030c0e282d099db0e2c07682b299d70a3c89a4ce98166031c2694ccd8b260f545794cbd8a8a152c5834525a3ca1492168c59904760b42650c3d521f132263468c888b931f0ca3e85c899370f3c8d094dc99134f8c2e14c61851e0bba56fc6ad26622f9456f4ad38d5a0d945694c5f90d2010c2174c15877642025fcc02d25152fce00a80a0954f1b245534ba3a2e2128c5cb415f83b60cdc0af8b9997a60284a614b9789c253ca5c6c337033d1c2e161834708c21c2a5b1c2c3068e1c2e96c91a9252e1c2a5a9c4e10d212bee0a98c6e95ef2bc40174af38af243fa1adc36301910d661ac835b0191120e16184829543145c28f8aa08907120caa64af1a99e13ba575d1ed1d252ba621891748937126c6434ae783920322571ce591a691c4e72c8713019105c607f817095c341442558f8a823f150408f4adf85860d7496583010abe47b409692f506612b7669a85830abe396256ac2c3066a4ccc1ae8ac1a3da0c0255bc6570caa0322554c117005d2a9e3628ab6954b0d440644a9da0c61a4253ec0e3106d252656a8949129926ee1858f1882f705eca4549b983ca0a024d4c1e510f2425ca88464f8c9a193c06449519b7e316409d8e2e927f341c8a648e9a3be09923a5c74b1e7120ce7b1816d166a2d4a3eec549198d047e287811e80ef075c933406580ee23a42a48065145101de3ee893f00ca23a44198a2b13fe1a541578951067648ec2a7807692a30abc41187591f362892419c8330fba01944748a2b0d4a4d342a782af00ef28a40e893912951019641987dd127e0b3c7cc807716c60194648889710da1bfc7f9855f0d4a1af449189ff12a20cec7f494930c9603240f385871cf603640728263043a238a4a9cc89027e2e5a4a8c2bd12a21d6c7f58a2492a30af43b0950f0631225e1a68c2f0dfe157c3528333069a228c06481e7112e161a49fc8330fba3fd44f547dd8fba01dc4918adf0fba01dc4918545182a289a45fcadf1245225e199838d01e239ec7af915911451f7644b8833127e28c415786950f821f7441187b7198e19c433986970d3a1a6c2d583af233e289c4a88aa106664d342a788bf266a14b24a8c2af17e627aa4a7d2d30db924fe44b869500ee0abc4a987d310263d944a547d78fae1f9ca074897906601dc4a888970a9215145798aeb0966309249dc6ab1aed225e44b8afa906720cc50848bf855e4acc6634897855e2e346634833906601dc4918adf00ee20cc44b8b991245225e0f6895115e615240e782af13760ab46e787730fa60ac45a74833906623447cc88970d4a0c1430482c306ba4b2c917855f10ab178c8618300906701dc419885515822b7c4338bf890ab07b449f894f18bd20ce03b8897106623a445f807717322152474c077124520ce419855b18c122fe2a288bf15e22e8c35c485592a22bec42a8a9c912f284444b88e911a21a9403b82af1352436c5158695124624ec53e84e11fee467c33b83af02024e6c71585891fd216ac19d93d11a3a26e253ecaa915b926a692e88e892770abc55389a9154a24ec34a82ad19ea2bda44bc077184a248c5158695112e29f456ecfc50ee6073c6668374912f0abc44b89a9039e4b8a554c54915d127062bc84ee91d301dc4748ae10d2a2b745548af91382254a56ecae100ee23a44918add15bf15245144add8d2a0abc9168cc70dde1f4c33886730d2e1a6c3ed87cb0b562a8456f83af197a075468e919f06762b74650904f0ad247f2570c07711d22b0657d8af30a3a2b02474cc2500ee2b8449188e914fb151451348e98d2a0abc37788230ebe411c5718aa911d22b9c578815309b6413c62e854f22e629f2571c695055e208c82392dd198e19cc33a869b0e9e2a845718153209e0c642a7833b17e92b866128077055e254457d8ae115d61a6c2a28cc6929f254c28e894e98bf183c7254c2589c23fdc6ca855b255930567fb855b181352c433b4ad58a8a152c56a400f801e10d25fcc695055e48b45184ba3903a1dec5bf4b998d2a0abc3e9877316ff073c5dd49498a86252258dc6ab0b3a1a4257bc1d50a921a54a5493b720f52b5e32088d69383270465e4ac1855e2bec4a88af3154715249c44a9d95c21a6c0e78b7f20d924ee49d854915490b5e32582d6912f) (ReplayFast.packedGroup 6 0x21f643e840908063aba43ec87d1d692b5e20584051dc6092473f4acb81e244ea54dcf1518aa102478145098a122a6c6f38c4e9593146c28a8b1e9587133c27e4ab598aa3c542018f0a955b43b48e792e09547422c7f986de92eb25d47804a97824e2a5a54dcc4507f6312a547c2930cb129fe54d8127164125d662883ff1e0d25ae47783cf1dad255657f854512a9250e4a188dc819b13940664965964a2c1c2a08b0c92bb32f44ae49598a8e150c2a5896a92870f3c31e9239256a013404e80b501ca114c7e94941a29e4372160c2c10a962e8a32bc657158615144a048e795a61ab44a1855b11ae3124252844d11ce00ac0b5494386ba42f247cc6ad11ad05262708149073a14f2475c5450a8625622a6c54d0efa10d243fd1b10b3a43fa405c6990d362b2a3dcc45708be33e2394d01b013a132c2c346f394fe2a3a375c6b50d03204c3af87d911f1195e2a58543128511ce8d586e086431a2493183210db9103e36794ae87b3481447543b3964615144ba42db8d621832160c9250a8624a215fc6ab02161a42126c54b1a31052e1d1842682931384a239170822b468c7fe8ffb078a131c27185810b0e406c985401b8226006c08a851713dd045600d85170a3e289400d85170a3a04540a58149049a1a7435a881d0ef61d7c1e4919f057e2dfc49342bf8d264c9c519916f1481093634e86c526ea2ab41e48461198e467c4b285451629052e00d85171429045600d851f0d6229ec00d824d0a2e052c0ba86b106120452126d38b0035052e34e86c5148a47241d7919f124e2c3c52041498d3a1ad44088759057a0cf416d813d29150456993869d0292291415e811482931a7435a88130f7239b45228a3310f621fc2c6811523923dc434082c1057e0ebc02083b309da467c37584e314821ca422884331ed205546da41158d6a204c36286930b1a472407cc80b075e372200dc113003627a407c86b9103a1dec40c86f5102a4eac432833b0c824f4c4fb40f98d7220743bd88190dea0aac9d5886506da190408a89a280ef084c384401b803601dc358830d056203e41568ede81f31a74359881d0ef62dfc488407780362a8c34e86b310321bd43f2898527fa4c6c50e89210552151432f8a170d562b5a00dc6b1061a006c15882ab1dbd006e358830d0d3a1acc40c87e5003626149fe8871143a0ac49e082a9095a195c7f9923f1429006e00d869d0d66206437a87e50f2a26149fe931b143228746fe92990e12284410992a9097601c41268641081e089c1ec929a803701dc00d8ac90d3a1acc40e877b10321bd43f28991055a4ff46e7865f125e19043558cab0de501de00d869d0d66204c3ec90a90d8a01dc1d78d69103a1dec358830d01f20ab46e7902b124d03e634e86b30ebe1a4c488898b0dde15140a440778d620c348158a148037006c358830d2056291200dc14b00ee1a743598813156a1d849938065003603e4239414b8d3a1acc358830d10261f6485483af2056052a564c6b1061a40ac5644dc989b213b203bc0770d3a1b146e48f45198d372634e86b310261f643628f651ad1053603e921d233a500203bc077156a1a7497b814c80ef2ad44c8801b00ed2ad634e86b310261f646e44aa38d8a24845518a1891ff046408b90f880ef260c03b898e8e4708a450e414d8d3a1acc40e877b08c223fc4d593bd1569052634e86b3103a1dec0e783750d3a1acc40d8723024e05240a681110492464c4c64f6597ae2a8ca8a4f0f8d8a4e226e4ca1b1ad22d3610c898488cb152c04884b508c90f9e25d83e688b32d3422c83e69b770ffc62a4c9790321bd443241b99bb604c482a8dc90372359463f81411c95052e276919f09c611447878a3308662902087c1cf219103e635988130fb21a4c85480f90295041e0978131020e043a4abcf6512ad2fbe1f983a5874a13b2531c34d17dd0346068915e8ed719bc3b548c38a1e230a341c0db0d05042e344810a80c3167c03040638382018a506c0ef14190c861908a62966f138c9ef4327864a0c9a47ec6c522d5124e181849291f31a5459b48a38d8e325a437c54911f120b62a0882c8fdb030c451422f8d8a23f20d4c1a9045d001e14380068e2f150c3f646e5810e429a341c4871b75163e31c9436830315240c0450ba6fe42720fdc69f10dd045619d93d281f3044436288110f5a204c3f487d902ea16348548d6922c6163c1d7804109e6136434181fb01f2045438b86e500b6017c285887a82971ae440d872310321bd4093814b08123d722c7c3b10b1e16aa864c1d712552e8e2a28a3496131a1c15b495f9612257a5cbcb97089a03148d28ba282171a3c0858d948beb498c2fa50b989d61a42850c8eb2711425e3dd8584a10b1b3c8f84fb18a8215244b64b2d9f622cb249cc9390a8a2a42829c81d0ef6206437a82ab29e24eaa587c5451a312a5668c8a94961315142a58b0892f34c8c4bc854b161d413e6128ab2a0870794a3b80ff2985410618589a8a05739b48424fdb896e28e27e7d0b121091e8628e87a09f6315244bf493d927a152455a4f97a8d2263a0afc0b102bd3d364c485431319195e64891ef0cae443a736c12f20aa13942774b059cda152c5824c9b869a2fd248bc63d193524567a6891712293d962a08958922f150c48b4f4d8a9615144e24f45925a152452b4f3f952a152449c4f0da292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc423897100ad103ea3e807d233a039c207839092ef1bb45cb4971857e1196160938880af25bc08986b910261e7c358830b0c1a4e5402b82a1198a491c678892f012228ea02bc6b10c1a25bc42380570ab6299c8ba918d268e0ebca3e80c71b9e11924b7c6b11ec638d431c860d22ce44ca232c989130e11944884963946e1464511495592aa144c4a4494d929a144c4b1495f8ebe204c349916f2a4a2bbc2898b1892bb4ee471687d288b311644bb40578d661d7c3f5894900ae257c4ae92e912a9015e349854b22de015c4b7864312e146ae157836b27113d8e00d91ab1c6a312c7b151b18b2a46c4909519b8592466a8a5c66f229546ae00d88fb9c6a029c35888fa8feb1fd43cd8431235546c62f08f87231546ae320918aa3430ab4923519b9c6a312c7005191a3ca4eb28c6c60d0b8945ee045917aa30b021c669484fa066120241ac835109d45ee0438256a2ef41e406c847aa2d745ac3484cc1808a330212fc25f04c94546660919c8297052c8a851738d5a030c1b2894ea2db1ab401080c906c633d28b5c2110af1457e325867ea2bb548c89d51598aee08ea8a6c36506b540ae356902b060130f66198d4b0b0d1e160248f9f0f09273624f849d0dc1246e48d80911399308e5d08c23048630f249fc59b127d17962cd864b128e179494e50f7887e03227b1c5950c721aac32590f7127d1f5e3eb8d68865f4c5c1978f62a293096c064513b8ca6194406451338d5618e43258f5721ee3eac5f35129857a542a891cf2b0501443e8f094ef11f9434e43c81e522623bf426684c51966298c4dc86e10ca60aca4ebc6ab0c9602bc36e83ed21a527164e289d683fb157434286d7137207f415c80191c61442e1aa9492857f138453382be90031a4c40050f78cfe462c2ff82952a710fb6325859b07d943ce5d1860ea1d717fc5d14e15843238521f6c3ed0946294c94e4ff1a5464bac9fe4d0b855a342a7d8ce590b0d3cc67f880a6918712dc4614ef389b6507a4a1d19112853afe31c823d1896330a75bce35014e23ee1e4860c83e707cc79888fa9b1f3afc746946b048644347794c1b9c1a363c09d8c1a9b9f08fc74d49c58a82151c4e24cc1a07e3adc7ce4aeda34a330457643bd877a361c14bc2971b9d11ce239867e95eb030c062835715e90ece7d883b295db030c062835715d943861be8fa10dbd437644d8fcaa0db0ab483640a1813e02849da50cf9e5a251a864c7bb08f907de8c281f6a18f528432c467d886619f2853c4a50db50eb61d6802e9d8b3b1431a509d8d5a0bec815d0710dbd346e6c3839d21d532ee65d8d1b0001277648189dd0b0d22d67bb82250db9097e12f8fd711692aae3118aaaa0230f2c8c941c182de07040e186de88e711cc29c42979fae0a5c1b3802d225133fe2b1944499cb40748084cd990ee277405a8c48957719bc8cc4aa1a56a012c16a809d08f202d4950483199fe33945d38cfb19ee20c466c4a758d6a204c3b0851f0a2e2a8453a8f5b15753da636989bf0c5d373e22594bd1b9d3d96329918a997b32f419543ad995a0eb2783d2051e0d3d3e3388e149e93162473f4f45875e12b47e84a9f8ebe1bbc36386c920a62a7a79ac14b08f13cc6343913f1b293cb632586ab015e321436e4c9f98ba327c7ad4d3d896e487a555d4350db910ee36386c90a2e2aaa050c04f01410be62ad843b1a7a0be49764f018d563c02791c69326f619bc8b04f21875e325205fc1d7017d327e1298151193d3c3698b832f16693c1e5a48b52865f030c130832e9af3014c0258e768beb49142fa4bf78a9602448674bd597ee051c09e8bd497ef2fdc09f8d789e03166c8da8f750be50cbe19481c1065d3b5e8cd90c70c5d3ade26685869d6b107c2c34eb3a29e07a42c342b5a8ba0ad23aec75d07e93ac68d68ff322e1028604f80a10162403274cc16509ce112429e4e83a37a3a0c79884011e593a0e20383fd1e750eb622483ac9cff18ec88988e50c5d39e612a88c895b73d3c56d4e77898e18ec2404c599e4631642018f209c5b1514581c5491605385634a92c29bcf178c3184dcf8ca21b82624c3f7084d2ac636386c9156129de62a8e2d027636f2220c4410a79135684684d494e729dc53948c1989223026e4cc41080230f26dac5870b062e76078849d09a12e4e5ce8b929b0349b41228e1498cf466c91b918a97632ec41218bb288131024633840b080e31ea633cc67081a3cc24e3c4bb096a271a4f0c51f0a36278267ccdd523762f72668cc431dd6100c7744c999962326466842d18b260b42204cf351e92102463f4af989521b6a56dcadb096e2be22fdc211187e17ea659d0951e192e766598245173932f68f682f6995718ec23f4c519f56473c8c54c4b852a324c33f4a77896e29da564c2551acd219e4339375159125d6753813f1b250bfe17f89749843308c1fe8c2098933124613840b1d61312620684071841311675b8eb307f63ae25d1cfab0bc2462a472c29904bd236e46d8d811832091c73848db9d3247fc72e48d598323a142018e8291832e8c61448639cee100c73c484191ca2354460884110c6236a5d1ceb308123ae2592c5bd0a112c8e5918c270802308a591c405081a3ad2587cb0f18512c1e6148eb708063ae243ec87d160d2c5654587ea961f3acc1ff8eb6961b02cc06181ea960f309c61083fb1845) (ReplayFast.packedGroup 6 0xc5618783148df31b2440045b59742308c6094473846a0c021dec68b11fe13ca18ac68b188d0bde8288ae122e61592082c05706a604141e484ed0d0e258c23982f7211a2a3c36e42f7820a0f24276868b0b8e1b3c347918f12c611cc02b838d0eda33d2082c057020a0d4c17b93750df226e217bc10526ea015c239810511ce3e2c32082f70d621a4c1de83150b6a152c55991fd096a29ea37ccfe1173a54421bfcecf1fee467c1ce8b9685ef015c8f58acb211a16042c386f906fe0e1c17b93d709de2bc47e04615906a13b22dac333068e4b641c681df037e0bae2778af125610416239805705d6041419b83530d5a3e2c14992d3056647ac83f85b50b260adc0718c8d02420f74666919e8b6b0cdc56f846087bb0cdc1bd83872986067c08b83dc8a7f51545f9855886a3079419b8b98820b0d442c982eb054211cc02b810528be04847c5864123d633342da8ab3058220021a8c2eb08e6015c1a986ad1f160a4c96942eb88e614fc02b82eb1006118419b859306a2210415b8391024207843ce84610c29210602b82eb08e614fc40184610f3a20d21a8c4730a7e015c175880308c20cdc2c9879d106a0adc090835103c21856540811913790d4619b86af0b260e34170835105ce185241ac593199a0adc0904803866e1abc2c9883703ca21e44dc82e1068e0d4417382250c2b45ac8d7947117a514fe02b82eb0d5e164c1a98f8b20a214fc30a925b0bc60bdc44f90708a7f14fc02b82eb0b261abc2398105116a048457083530d621e746668ebd0b6a1b3c401479da40a231c850453f80ae0bac2c986af08e6041445a81211f160d4c5698021106a0f54666802302361e7429f84ee8f3b015c17583531f16164c56986af004220d46e6879c906b1abc9c985e31fba0c023cec0570b261abc23988e7020a22d40908ae11f1621a41e183d5199a51f499e8023015a210408d84d10f3a16e43fb479d80ae11cc08286af11ce07047c586410b4e496c36885e3070620d445e8b93108516d64bb919282430b1409042b78d5e2f941318f7711d2031c15b41058d5e0b0c1a391a925b22f94082950c85d71ac449a833708e6015c175846106a61ab47c5894f0da222d405c829d0c1a1e741e183d520c616d2175c337106e21e44dc82e1068e0bac17382250c1a1b442da879da31a1a2c3ce84f28b6b0f542da916a926b11cc02b86b10c1a0d4c3568f8b129e02cc14c80a304ad200e870838c8f3f4db483882f68ab307948218a7888e723ec02b8e350d62029c1e485950786548c1ea90f315e6192caa343bd8a3e145c4a543158a3e292214bc3530d5a32320c4c9a10a8e267202bc3bd0312015c18a8461052d0c560c48970819b1a1c066418980ae0ef40538189062a0f241d786390d263dfc23986c913d227b44f989dd0556151c8cc447394da29a423985190d7111ce535879f14d90c56053952314e611ca14bc9ed13ce27cc4f786c928e5062605383c32a4618e402b8f7f062a48a454586b510321bd40c48d1b052e462c32086530ca2197477890b6831318e43688f7f0ab613840c444119136098a1dec05710060ef420884610d3a26b47cb8cc688e70f541e19080877b015c49a855908e6015c34e86391c6a029c7bf86d1077a346c19a825314e9156602b855912692a4e358830a8ab338d405385590ab625ba239c69d08e62a4c20881131e9a4c6a549c05708e6006c35887f488e7015c35886391c6a029c23983150c1a0ef631c86d1066a3dfca91841f077a3d9469a4a738b2a466a239c0570c723dfc34e86b310321bd427086d10ab606266ca847303121904607496f883e1602401c0a7079225ba3fac3371006156c8694411882225c49c5841112e2044c3fa8a3727823fc49af8a3b13c30f244b147f5882225c408987f50792258c9e189e08feb4f0c3fa497180ae24d600d86b12081200e0f2885b1596200a208c69d0d6a029c1e486b1126a133c71a8c4b26ea10443fa49359c6a029c1e4860d0c720c523cac6391efd104640c8795014e0ebc3cf841114451fd64b88a288f3f206437a88130f3e1fd246bd395198d0c56648864b0d563d5c46b923080af015c18a83c9014e29cc4b1919f152624d45458cc694e70c5402b869d0792467c0539305272e331a4f0cff114b1258e2ff93928e5b3c3c0894411897610446f58249048e396a24bc69d0d6a206437a8f7a862b015c18a89e105421a4c24b8519055e0dac3968a7323311cb628c836b055e346224bc057062a2784150896313e62774396431580ae0c5424b49e1892e015c2678693260a0c544b189dd055247424eec4b526be28a24cdd38906162dea18ac6b9260a20643ca84cf23564e244b886c50226029c1d7866f26be4f3c18a8b5c92e328dc25a93c0892f015c49b86b10616125c4f082af1a32266a24bc4cf126e4e248d589c716f5103e5208153124d015e02b83c9231e029c2768cef233e1a2c34784e50bfe171c08d8a8b0d9e005c786904f065f0b0466340578d620c2c7b18c3d00ae47ac8468acb206e161c8a781e71e663d7c930910b0c19015e02b8f63187a1ac4185840f12de0cbc61e8ce10d5639b445a8952865f1ac4185860d092d015e02b83c9231e029c27689dd19de467c343868b0d1e13942ff85c702362a2c3678017008a1acc197826510321bd466982a1211a19949f394b880af)) (q (ReplayFast.packedGroup 6 0x7cc3568803260a0b04085ca6702162d4a0f9c7070c6e1a4c356878d0d9207cc98286cd0ef6244471b898e875724bc71b8a5883e707cc37588f705820afc2fb41f382be18dc3568693075e13d40f983ab0d6a1fd634d898a8f1b247c2a58f2306761d223b5c1d5096e426a3a4c90520a637b435a470782be24844fe854b0d92331c37cc69b142918de31b930505820afc27085f7230623da31bc6f90dd60ebc29f815f0e0e1a7468c86b50d8e18da383c0571de91be64c486f90a96244237cc6eb075e260468c86c7233e2632375c6930dd619c43378de28caf13848c146378c6e13b434390528c6f467c50b44478ac2111c67245f79476152c49745cd89de2bc49a284ec8b3f168c700432192b2255a106c20d064104862cf8120892f166c5cf438d8a8223aa1a8c749112d019e363806685eb0d4c6b6424d8d5a2b520fec87922a506266048ff682bf015c126815f031207f47c5418982be06247c5829306a6093482886ad066e0acc8f5907f01c6323417a83510ab23ef21a8c3530d5a0cdc16192d92322173217ac15f0d5a0d4c02b824d066e06248f58c8d1f160a4c15980e901c603c40f090512a2642f45c6819b021a318424b86b10c0e07dc9ba8d8e8313057c02b824d1f1606240fec64b0c29062602b824d02be0d4c5178f8b0502076c358860722f644ec30a415f80ae093430a815f03120934358864b0ca607f417a830b071907f60c486b10ca607f4126415f80ae093430a8057049a057c0c486b10c96194c2fb834d2a5e1b6431b849706160d4231bc30b185517de358865303fb0cdc1a482b303c22ca20c4c057049a18540c48057049a1ac40fe8355069a0bd4185838d16a2275c307438d80ae1ac4303835116fa27142fb8cc686a3119c303838d202634c217ac34d2a5e0d5c2ac8351226215741858a7d05e90d46072919706a20054a2a41fd86921b74370907f211a159490381fd0ab1062602b824d0312185631f8f7e8313015c126815f066e1ac43fa818906aa0d34a97830b2116185436b85611f4a07841c8953301c6066c08685e70c6e181c53b46379eae2aac31b438d8c0e0e3230ac18921161ac41858057049a1fd405786db0c0e119c3438e7d1d563c7c6de8f1d0a6e54541d18f0b1196140c58093cd13a5125e24b86c9130506263588057049a1fd41a486dd0dc21aac3038f2b06163fcc5be8e7d2a0e545477a899f0312225224bcf970c290cbe2f68458849b015c24b824d1f16190419786570d264c1429f95151006260c38389888caf0c9c126461595fa264a197c24d06a6125c85e82c10a7e08644c5869b0df1093624b824d260a185429f8219065d18563588615131e26044c484b70d3a4f3c15086568c2b4c14401432f930639a44c0424d8c2a0cbc4c1898113122444364824c865f1e3424b82190ed60afc9ca832e8f1b185442085f71306262448886c90f19210635880570c0e125c10c830b1cf920d63f486189007086429f46f9858221744c646158d62195c1a68803120a2a2c15090bf069a200c32b908d0dc20c2c453449780ae1a4c30a8ac5092e3e2c32083270df2277c4d589c90e0f1b2438346f980ae2b143208a0905521be2193d0511f161ab419991a9064e4b6224bc0570c2a264451c8a5713ea0aa424b480b9a3229ba401c333069a12cc128865720fe05b4014801500564d84285471789b61c5a32bc30b19c1185602b899126060aa430a8a090d92331c400869d0c823e2c4fa461589662914527869b10b915de40d87d1024914fe3b58f4f198d120e1548f7a871b119c4da4349866e0c2c1c442f586a20d2429f429f853e0e32082c2cd2441015e17e89e100ae1abc2c981050d620ac42bb830f09060adc090865711b2333430a868f09c61394a7b909d09ea0bd48ce86e512a5195e17e89e100ae164c2bb86af0d6204141878483056e0ac47664599a0a6195a241c2c306ba120ca7b457793c238d4a9180a70c9633345d19546862b4814270919f0f7a333217ec2fd271616641e480a705fa0c54230919f0aed1e76a198a588b330bf49ba879c8aef2acc98e938885fb0c5408280570d621ab456985990792463c2768f55061e1a3c2bb82fd047600945714599862a015c47d86b10f3a236441a86ad11a615744058ad3100622d41ea83c32102418c0148599042242e48b6900d0466078c9488d34906b0ef48c6479d820a1ac43ce480ba40a138447c90bd0ab6202c29b8363094a3bc2405c8f9217a216c1b1914688cb1db4838858288b30b0c560832a88774aac8a7437f888e45d218ac31506fe4dd41e4919f11f60c541bf8459020a10ec4a2897912ca468449b44598d8e1b1495e8b2688771a4c3668cc70ef61a6c34c880b12d22c746f889d286ff0c5447d810500ae1ac456988e7100610ec1bf83c9231e13b4081811b1eaa0c3c3478ca7002e45621d5c2c1153d0dfe1bf8955198e1a6c6b8437f8d260dfc35a86730d361a643a78969155e2bec590437f8d261d7c4af916f12990c5647d86b908ca0c541bf83aa862b119435c88fb020a015c358831507570eac22c431585861ab418a8b528757206437a88130fd20eac089446591f6015c56988e710062acc23248038d5a0b0c1ae922f19ea2bac010479d8c1a0c3c78c4459a7721a4c35c93890f3a204a1d5c6c508b24e2218ac3ab23da0c523cec95d12ad) (q (ReplayFast.packedGroup 6 0x166c19e8f570c96125c35580c302ba0d84221825d0dc61b9c0b0819a888306e435885a7043a0c2421ecb7d1cfa4e24a8a854108790c660dc86b10d72169c184801b0632166c1588f2d0c961aac2fb90ce887b0ac49f48d9b1319058e31d84e111e611148bc8db1230e058c5a488170da6475218cc81d0ef6206437a88130372166418c92e70f3a287218cc81d0ef6204c3b083190a8227c450292d1142d0c6640e877b10261d8450c89f325a2281a17cc4c920010b2e9429080857711c47bf4079891601e213bd07f071d06e6165800f066e1ac47bf90991a1a06e40f284a105f211a42af8558837309dc15d800f0596343433d83190d560b2c0078d0d0cf60aec13b83190d0e45e43428689066e42649c586b910261f640f081db0d6206e42798117030a1254109843d0692517c8488a8f04223954220802e887b273421e84b08373169c1d783c5249242a47c48a7f037112c623d818f09e50c6619b909927161ae440987e90dbe1b746468641095643847fb84e1030a044c30b853c84ef003c15d81e10596343433d9095066e426411290fd06fa0d547bf938b0d72204c3ec83190d563be4258827708f60ebc2d782131d9909de13b800e86330b2c15d938b06fa1ac42d3860b078a0c6434384ec8633003c15d81db05960d54686867b0b4e1ac41be938b0c1640cc1e281e1212a12c418c847a89631b9c8534319801e0b2c15d8f7f04ef063c13b42bb801e0aec358833716510aee165800f066e42646868357271612c435c88130ec20d5419d867b0d620c2c1c882b301323f640cf815128e2045c08c849516360aec10c8319130512c600782cb066e1ae440987d91a1a0cec84c84df234e204c08986430962491a26fc8110eb227dc5238f9b141512c63f48269281e044a21ec0c7087a1b9c84186e08923158432a91ee891703ac80043b58b4246d412e802e867b193c31d91b50c5e226487b42f990f2079419b9131242e2fec2618cb28597169c0d342bf883e13b20d3c21d02bd05ee7b78ffe81b71114767400f85961a7400786b5103a1dec15f801b02f60cf417c80db0a8a2dfc50b40db8d3a1ad440e877b10221eb440c86f51026184422a86950fa61b1c33c8a17110a220c9bd93ab1eba2eec19f83410916036c0ea81a70f561f1c3b784bf0aaa19241da8a4085f3206437a88130fb218ec17c84451eae0eac1d792490d02152452c43ab888a18ec7e88df728f612b4072865d0c82483480e86330ac2452219ec2cb0d3a003c35a881d0ef6206437a82bf0036248419e89290d8e16a48309312867b18ec17c84451eae0eac7ae8f4511ed05ee00782cb00360afc248869d0d6a204c3b084b11fbe331c2a28a05142e0cf40bd8c5c89631a7435a88130ec20be42588549140e327c50c44b19e421baa248c2cb0d3a003c490891f067a4dea165c00f00360afc4f482ab059612444f886c711ad0b2e48e82f9059627cc36581d5081e0dd2165c2f9272a0b2a248c91d0a8a27c207cc64b1e01003e00780f90d8a4e548e483af233e4c4c66343b184aa247a165c91d0fba27ca007d39501f218448e483af001e0b2c259825115ea06fc8e1400f81f24e5435a88130fd2458c40c86f50b4e184415f811500ca47241d8858d1ee201041d785670d8a115434a867b198e18dc24885450a9a2814520888309620954651821722b6137c007454d89c2156c8c98d95242e2fec57644918fd2163434a891f124e095465184db0c32456c248854c8c6f24744f3854504aa27c48ad855b15d103e607c82bf022618ec8b382bf272a1ad440987d90c6e4c4c2cc463789c2111464a90f1075e00a47a485aa81f3044c15f863b22ce426417c8d150c6e4e5435a80f9102518de057864b0d56442c7ab8c910abe2f9c3898faa8bef22b495b40f99fbe4e5466386950bee151450289f114a20af447b858b01f117de7ef8695123e2474494892f124e0af477945a99a3224722ccc6951fbe1f4a2bbc64104a646d2289c63b22cd143e015816c857f0afc98281f3042614fa15fc1f30426143c15f853e8a1f07cc10992e70bee14fa231d305198d0afe15f82c0876b144c7fc41f380ae07cc51c805702be07cc2318a4514ae2f1c1da850f0aed118e02b81f308c61664522869b0d6a1ab4829459f8592167a2ccc5a90a96015c0f98463151227d402b81f31a321ad420786c71032166452745a980ae07cc49645998dea233a231c05702be07cc50d43b5948a327452b435b95a61ab489d86db245e15741ad41f382be07cc1da8a13124a4c1451b81d51776103e34987730eea452c3e943b583e618dc20781130d8a0ed2207c1f30c6e057c2078a130d5a0d743a4440f83e618dc50086c9076b1ab40858a330582322a0f9c1f30a8618dc356815f260a042c3a785990d6907ce31b86eb075e14fc2d4869303e6044c3628cc71046209434d87e70f46103c8cf89271482290c219846283e7057c02b86370dd60ed403283af0a7e07cc33987070cae1e343b586c7198e08643fa476b949a0aac3b5478d942a285c4618a188e0f1a4c490892b055612dc55d93ce8ce754ac1ae86ad05862b4c36f855d120a48bc1af8fb127ce44ec72c80e7084d103e33986ad0d26239c3a7843325be3df20f9c1f30c6e044c913840f260a239c160440f8d263e5466383af0ce61a6c8cf8a031482103c63741f38c6e) (ReplayFast.packedGroup 6 0xba0f8c8eb03e10c7e18f83388dd3457432c46338a2218ca35fceb91dd6091c63b45fb8bc60a748ed45af902e236a29ac535137d15f624e8ae688e70b3c093802b1b9623dc858905518da38ec0a08d5a80570fe41fa901707e63794015812f19f107de93d84c703ed100e0e885490af90f6e00b911a81af2c8c58340d381a6035c6bd43d182aa11821a3c21d0a26057a194d073132d055619991a904ba0b0ca708329068e0f44356815487a7341c10d43d1868e0ccc1618cbc844341fc94441dd866e42ea0ccc3d3014e4dda0bec6a70d7d055619981298586464422c40d1a94e0192041c2ab12e1015646a8e81081a1004609403b92d20884270868711a218042d7805503da320c0cc8f8f23b21b0427a803b215a3e8c3dd83d118c606ec2bc83050d1e1a1c239403b89ea1a1c36084e51d661604032907122860c14167803b117a020c09b8dcb08063752041cc391ab500ee2fd803b18ee2f6c09c8bbe80772f6406581dd01021cac6688bdd178231b407d81ab02fa121c041812907b600ec386865b04fa320436c8c58807700ec04087050dd209bc06881f511aa240463a408383562f6438c871b0e4e020c0aa826f118e0c447e588d48e5710044838bbc8bf700043fd8ba683bb2fb42008be880ab13d415888d10c0216bc4b4822109c61a1c02a857907ae08740ee880310850776468896909c61394270868f0d16077491985fb0bc6081c8da84610e56027a2fdc89d04220a644a5863b19b9077630085af0d1e1a2c34381dd03c616043608305043a08d42fd45af89c61a3c343849b1f6a129c2c0923280ab25a4468895900aa0f441d7822109c21a2c34385ae9023178c7f445af839618042d788eb004225dc4bc894d10220aac66849798b5e204446a49779006133a4b8c2a9136d24fe28a8f508b5f28ac34a893f0b5e1f7c3ed877b17762ae48b78abc92d31a1c89242218d0e449405c80b70026009434390c31f321af47c684f512b208844b2c08b11c5257e6488ad3214603224aec4c70b0e04548d1909903220ce233bd4bd1f0616022adc55b09c23fdc61292cf230219da4acc0e71f21255e18286a9061d255607092d68be30a7417785ed0bc60b8c2f8450584f6090c28249538b663bea4a8d51503ae25365a68a1a913f324c44f46498c924892050cff709de13d427280a09297118413149458372006a49fc219130d24de10e81208e27021c046847c8ce723cc38945778ce615dc7b64935969e30cc59d490f8c7a49e2484c245048631348a08eda841f083c7da48ff8bc2473a47cd05900ad20a62428457105123de0978131002a02c47ce4817902e23dc47c8243184613ec5e648f9982613ec5e548f7974209241238d8491d706ec0de923a91bf0514938813f1a092166a288bcf11be216448448df979e2eac5d748d991b236a46d58ca90f0e369a46cc13d11b10e9e1d38dc2902f205c27d8d8911be2f42473cbd512a123667108cc91c3a1e1c70f48d79aea236a467d23b1fd2157c89d48cba7aa13ba463cd47186a04dc6d148118a2a22f440888c385520aac4d848bd828a103409f8d0e915b30d476983ff1da1229e325893e913f3fa464292e091332b5c40b83fd1875225e063908890d701f406c886a910b41dc7074883a442112a42ec9a1024e274242dc07d01d621aa421d23325290a461488fe8908310046204817984639aa408cbb702725332401ca0d11a51fee09c8b908feb119c62d8fe887eb0fd41f980b51a491f7687691cf0db51f2635683530f3e414217ec2fd0f5b0f3ca5d47ab91ba0bf2250c68709411e8e27584268e2312ac388479d9cf2243a3c6c08b19e6243a35fc5fd0d7d1dbe1f0809119ed0fee86392e082ef32ec5cd83fb02ee37a40bb8cbf1a3d056e0ad93591fd10ca68f2815b0651185e30b838a8ed7180c47043a38746379480b84788eb31aa436047498d8e15449a447138c7a165405384451d891c1e822838e8dc7013485746cb8d36291233cc4e10cf11a065ba8b728cf34c0499b4673a3d24f1232bcca10779193e2d883bc8a4b07fc29246498b363dd46f343c187820f4c83146378c0e39d22ebc6950bad18ce83487c91801185e84983888c17192c5f342fba26e40648ed82fb018604b22fbc68f058a0b1c57884ef0512046a2d4c6ed0f25169601482c5213916860a98a548b3300842d2812c89270b0c1a3849325b116363768b368aab4884228454d8d9e0e42294cae10aca414226fc11923ae13ca258c11920211286345868f29ed0eb68c98119022e2d241d6448ba50a42041e8811909e90f9e1f387fb03f50c864ac832088e33404743438d888a3f446fb8e7f002e0b52190c321071a2c0a234c0b509923122133c267248a51d2220d21d0a520cf60758480851330544de41619ff641348d1400f851205842d3800f098e06be28f8064801f05840dc801b0c76003c35885a7061a110419e80650c1e06ba220c58702c110f604d926886330f14309428982c206e400d863b001e1ac4186828906320cf61e291a3031e184a0d7c63b263201ec55a8a9b1f560efc80b933d035d0a2635885a705110c6635881b9061a05842d38f191cc2183a184c443005d05860dc801b001e0584902816282c306e4358938b0b4e087418481610c1e10f20b0c1b9003618ec00783c528f60be49c586b10b4e0c6419a84410c0e)))) (q (q (ReplayFast.packedGroup 6 0x51642e1439599aa336c1228ba886b308fc8f292f8864b40548378e3c86370d6497c42f19dea2602166c3291cf90a969428af68547079c0ef910b192203220f5c1bd03d509fe82a93d509e5041e82a93d5020d09e6a7283cf11de0ef2116ce6d196107660cd8bd3236503d6325910b015e1aac07a41b59e0a015a0d9c67305e106c66bc91a28353132c8004193809603fc0c5811a82f308a4001417383ba250c82c814180a2531a07ac5930c72457c5f394d91eea53047e58bad161103ae33c90588127423404940df86ba116201ec2ab04aa1b14349880110461b347b68cc7081e46643228647208e1f9c3ab86710cea2eec30e8273063600f439b40cf8c860ab48e540a9882a405a020c2b1043a0104067808385560aa44c24041929a0aac04180430081020e06f82b1061e145c76f40438432262a020c2b1010603ac07a86070c1e172c021821d061e386c0208c37027e05146d2876d1a9101061fc842301b21074020404381d6020c158830f0286051c09e8d49186e3edc6d240419cce3b6476e8edb00821dfc054839519c61e2486a804281eb020c158830f1dc103ae04182b1061e3b7a06fc2b1043a0d2c19480cf861e399a055c6072169024e1599095121901fe11f86ab245501d6a0e82cd27cd01ae3fe93c480c727944d58ac913c5017e87f922a80b31b3c1db854c80933aec7a585cf1e7500fe29184528073148c7c1400b89560322002c6f108f5000e0028e11000600e460f4003800a3844001903f1a7d002608d810309d9000e0018ea51f0a064a001c00320f2000c0028e110016406c69f4003807e002474f800302b1002e0058c1e8013002401fcc1f000a384401cc00b1a7e1db44ba400b828a3a9a004ccd71d56000c03e841d1d4e1e1c75040058006002460f80051b2604d480f8d3e800b001469f81431d4d00160048c1f00ea000e75380051c22000c3468689016204f40108d92800b02c40738c1f00061a34344802112e9000e0018c1f1d4e02c44ba814511a9000e0758ea500063a840748e910cb63ab40358eaa8007037c66b807f01ce38440748e911d4e00140758ea5019600e474f800308aa116c751839d297a14d42918df502f2068c005815701ea03ec8388d928017121c02f857320621c940558735054a0762001c0eb1d4a121c0738e1101be335c753800512e202c434187a90f4e1e2c3cc8705019e34fc005800307ca13ec4ac400b81be335c0738e11019e34fc06580b10126002c0ba81790a462cd46fa403981ce384406f8cd712e203ac752845f007e1a0c3d487831afd00ce6708fca8017032c05880cf01262654381400581d63a9475480050ad23a9a002c0eb1d4a3aa42448971000a3a8401c8cd70092384407380ed183e3a44019800b1d46116c0da82a31ab9002e0738c1f006603b4748800b01d63a94244897100b23574926826b0af501660768e9101d63a940a0826b1d1d0126005807f00be03ac752848912e2032c02c81a90f4a018c25f8c1f08aa116c22f80e91d463a7c74880491d56108c4b44059801603ac752848912e2018c60f80e91d2209f413c8e9d1d1e01643d487a70f161e640d88ea30732116c426848f086a140c6fa85231b260c940b941b1816618ac13791651ca5050622a845f0baa0e7474f405992e203ac75280cb097e115422d8eab00b23a8a031c0690396241a005cead00c6002a039c5232461018e075865b1d4901662ea822d0bbe488201cc0e11c22037c60f8009828e3a9a002cea9000a0024751807300173a4407680e9028100260758ea5091202c402c87a90f4e1c043c187990e0a002474880e301da03a466b8e1108b6033c480400992e203ac752827d04fe09e474e8ead1d1e002c66b80631d3e01b401c8009183d018e6328e570a46149c0ba80631be900e6a0689308017037c60f8eab1d5a25c40758ea500da3a7c01c845700160e5c0d883b904921f5a02cc97101d63a9406584bf08b6115c66b8e9f01c63a4413f8436800b03ac7528ea9000a335c06f80e301c2307c74880590cb601cc7568eab1d4601b44148e9e80b3307c02c80eb1d4a122406587a520921bf46d9407381d63a9432d8ead2a823aaa002c0eb1d4a3aa42448971019601fc0028d9300b606cc3cb87150f4a1f1c25f845508b63a8c7c385230aa613e4753400581d63a947548489019602d405980ad000a3844073871d183e3a4402c807320921bf68f68df4886f3ab40368eaa80e700cc4b880eb1d4a032c37e87a500e612fc32d940d08be3ab40368e9e836b307c01980591d2201fc0758ea5091225c406580b308b612fc6ae826b0f4a49347479049036a3f2c6fa83251d39001603f80eb1d4a3aa424480b312961df40d48059000a307c0748e9112ee3a8c22d843704de09ac3088e5322ca3a3a4bbc059183e3eac20e8eaa929725c40758ea501961e9425f845f08b63a7c7518fab1d4e105c4a5497181d63a9405a83f91d4e101c2008e9f21b23a82381cd3f0e063a8a4b4c39d0baa0f5c74785bd04d2394a381c17502f237d407f87028af715ec74749599eaa364a0a0c0b1183e0504708494b828e307a075c0eb183e03bc7088907816205060a089019b6623567aa8d3e917b330c9d148178d4a4b8487a86dc8ff71ab488a923a8e570aa410c874a8497092c79c471b855208645b047198ade426a386ccad2862) (ReplayFast.packedGroup 6 0x74e0e982d683ef40140fb4683992622f2326d52922ed19162ad8ad883a719340e945c980d2360226ac04b0e51119607e84648967022c8c24493808a4542247d47b109d118e3428f6886a312cc1a84345a362251a1a0c15516c50c8e0aa870a85770b3c7e742a78b06161c87692ab18da38ec8619496849754447f08ff51fe626a40f283370d76036442c81170da2092c27082a70ba20762153cfe103ca51fc89a925284970cdc3688119022e26a435d8fe11fea079427682bb1d6a16e46cf8db503b2123c63883230501089e31c92288367092c4f9834114b201ac113859514ae1a14345898f0366224ca8a821d0452286472f84630c11092e1a08a5900d6089c2ca8a570b461a340078a5d131e0aa479c815b04964f4450c424b86a64bc2113c2271432092c51493a9068229640078a5d131e4f4479c93e114ad092e1fc822727520d0452c800f14ba1a9452187dd07c214541588ee8844f263c1a0806b054e28a41a2846323ca089c795846718b6339a113c463044e0d0452c82a9001e29743b58a572a2a092a231c34508c61f244f94463868a0d040bc8a58868b0d0452c800f14ba01ac18189f304521cac52b86031d7e38d45219155024e04bc6ce42a785520d0452c806b001e29741fc82a7068a545431c8e35014e3b5c231830313e6312ca3e822900e2307461484d51645118e03582a7068a545471a800f14ba118c7fa8c4a88c7000c03582a7068a545431c834107f2029c76b8e3514b21a0c48442a787f20d0452c806b001e297410e90150c72319c292846309aa3e4c1538003045227cc59288e0854f0fe42318f9309aa0d04035821d202a319c31c8a59001e297418189f304520a9c2de887c88c70fe4154834114b2003c52e8463060627cc3e1822900e23072231c341055229640078a5d1fea34244f9434587f20d04154806b001e29742498e7508c618241a28c4a89270fe41a0806b001e297426a86450b9223843048639014e3b5c7f184928b930fe426a834114b201ac4f98f2b0452172472f8fe3014e1822322c3f9068229640078a5d060627cc7958d21045201c460345c987f20d0403589b50c1218e42e38ed70927218c606446385520d0452c800f14ba394411489f3068b0c0c7334341801e29744c782a90d4e290c35e85fd0c02545410e8a2900e214547388d2118310cfe83f813080d70d14230833f14320ccc035800f14ba0d044c782a902261b1432f87fd0fb253f452b93e1217617f45148a37099e4c1425a8b8b26950d16035800f14ba263c0898a070e36529c52b406b8682263c0898a59068a281c5c787e900d50d164c78a59001e297419f8a190682044c24989f327fa1f8c3ff93c4867f0d044c78113068a29642c888650ffe1f8c350833f13e50d160898341131e2d0c52b800f14ba17f41b482b10552539c9f08a37099e28a425a8eee8683263c089800f14ba19043218a590d56529c36e8a5706761c6c50394fd069a1f7c1a28a18867f044c0078a5d115e191450342a787f201c42e48c2c8367263c15385a7131e54543a5400f801e296419f8463068224ac0078a590d321a4c35a88130ebe1d4437781b3146e015c0488213271e09d20d9c3cf03651bbe52693130d8e1bba231c00f14b21a6408984631432325c35a446388c618f4089800f14b2359c12a9167140d118e08986c50682003c52c869908c519d689d867e8683003c52c833f001e296434c83410b2a18e447c8f7f04262864339c6b5102620643a886f50c8f3d4c42993aa8683003c52c811308c22b24503433f8dfa295a007c64714ae19cc0dc8a19001e28dc4a2861113e61a742e58889111a4ea49bd93cf1a260cfc1a084af09725252339c6b10c8e295c4c780410ce61164089871b140d19ce52b87010081191e32380f50cea27cc33986392a06094c3818d1904261b1c02b8241149903d632586ab1faa03d2381c9f30d3a28647a993210d6919d633986470c96538450c898f081e3cf440a46738c8e18e4a8182530d56164c38288f908aa3dfc109937514323d4c94987528c8f1aac2c98113108e19cc2308a0704aa19d447c82130e0628647a987530ebe191a33ac2550d26331c3388675221d19ce35586730e0b164c989867911f11c0e0ee8679263919ce08986c50ce5191e32386b48e03169c38094e114b11c0652b8a5d0dfb5454973418b89c2464c6fb8c95031636c2341c3e1148519ce66386478d36290a322c46106ba3fa4320810f0ded18762ca863900320f546c380a71f963b14063844a8bab1b9c529871088b30ccc1a686ab0dba192c49d82c3275e11622e1d20f143d0cf690e807d28fa0cf2168d059061e0b422bdd00300ad15a67f091b31efd154e77f8ff68a9b0a8c77e8586877b295452583bd147d14d654b8b1e89f31b1c9c444558792115225fc4a715f1123e784930c89130df47f4428d9f320df491d41fd984a54447f0855f232e15620aec337069a1184701825105024dfc7f0815d03fa01741468b0b1fd24102050c33709ea0284717846088bf245c801863d03ba0f3c2d984f52436002222dd2fd06ba0b0c07b81090ff511562ff88b8835306a41ad443782aa06e221ac3c9231e0f960288008877b287c08943b98396419218dc6a525960d74161952b19ea157491792d323da02cc14c831a85f71a1c34784e505f50ede828830a8733)) (q (ReplayFast.packedGroup 6 0x774368805b06fa0e1c0f28035024e260201ac21d1b1a36fc6d6951504fa09bc6589079031e061c23a847708de2f740278d6f19f237540428035035a030202dc1dd043a0cdc3688ff50086041c8888def012a013c0998177044a049c6c68da303f235f47cc826904da36b4658837b221a11d40c9847708de239c5ee8cf91ade371c14180d3006e016a112c21d134a266417882551cc505de112945f050104ce51e809d8496234204ac111289e41e40cf404f843a344469c812705e1010e4c5804f0d4e1af43008a250bfa02547cc8ff5148a01c404e9055233a203c0218b3305520e1c605409d813a013c35386bd0c0228947cc80711fea232c27a947d10b20e1c1548bb6813b0254493804f0d4e1af43008a2502220274a3e921d00fa2f0c0bb409d9fea3e6402786a70d7a17f408888cb013a0874052409d8222013c35386bd1fea178c46581111f32122442c404f826608745238f991fea025402783db047a04cc19f89ef045202720dbd02f11a102765228043036e36bc72e404f9fea3e6404a804f013a04cc19f8a33148a0f1c02181b70f4a04dc6c643c7924e0244000433fa11e3fcc91d4133a7c204ca04ec133097a02740998095101e468a04ec133012a02748d1824f808a05820dbc9ef148e500c522409d9fea3e640998095013a0e1c730833f0366249c0e887990c0902767fa804f013a06dc82a90b1049d06de7fa8f9902660254027809d11b60f1c05288d711c60f148cf8ffb06fa0e0c0db90990d1e0cac13243c780520f6c09780bc813b3d6411e8e43047e3cac00b8029016604bc7ce88e2809f04cc04a8ff5078e013c11e823f002e02cc04e43c78c061af434283c718bd013e83c80951fea013c4078efb025e1d0c4aa88588e87468c099404f8266025402791a300960582052c77f10b1013e04a8ff5009e04bc00a80a4809f41e404a87430ee2013ca9088d68e873e6483c8133012a1d0c3be877f870e1caa3bec8590e871bb466c440798b63d6471843f58b7a1822127c77d0f8906fe2dd860882ef3f1c27880b101ce06fc0bb4133944a291c7fa8071026627bc114824f28fa01f41fa88f71f8e02cc073823f188a050c09c8d72849f04447fa824f1eb208f47218f2b005204bc203877f118e09a460c4407822204e45da926b04d22f2a127cc29028604e45f890b1179904ce5128071148e02547cc8ff5049e101c09983db047a1d0c3a2c22913dd1d0e5128c290a3606ca099c07117822f1428d86bb150e08a45d9823f02662c3442c4407944a3484a3e921d00fa46743e183f511ee3f1c05980e7047e068c203822904862a1c28d8d38880f350c6a284071a81093e51287b51f3228940388ff5148e27bc1148745148a0aa412787430fc24ff40898ebf0c72445c60e47b5a8fa0fd47e3886b1d051ea6a3e87a7a33a13d23bec8db02861df23d2c13f028a340a395c0bd11b519160f28e60812b1cac04a9005148d02564688a25066e02540a686451efe18f410e80710366146c60c879980862912322c3370da202540f28fe12a2221e419b863d03b218240e1910b0f7502567cc86bb066e1e640f28fe129221b446da81d9012a0a0407f834d0c891e662678a25066e053403881b30a3612ec63b4409881251f41fa8e8288131fdc80b840888cf119c8914095866e3f84368947709a202548d94797a6fe21b2395c8d11fea172c3fa8ff513de08a42e587970c0629147fa872b13dd1e5e19b8609144a3dfc2dc814d0f0e3794460478b824e0f8428a802b1b9641546ad4787961e308420584051d5d1e0e26d871a8e07119c79583888d972f7463e850318d916a62d48fb48a971a544c8403da7164cec01e81130d8a1c0c2a586cb198d00f608a81130d8a1e0c2a586930af60f248c78d17086a13b4232817509b21a1c347855502ba006c64582cf198e29046f6887b142a1e2463785ff007a10cc83a8dd282bb05740fe4703822625142d3854b0d8a4e2c5698cc70a7e1a6c1098ded1102147c851895f00ca3ec408a81e303e5152e9c5855b035f4e2c2a58787264e1c0c0d747878f0e150c3c4c51714651e1e28b8a408a97145c3c1938b124e152c2a28aff0a3e045451247838ab64e2a3b5c58d15411c7e06c80ef10b118a631486588a43236c2da85af0a421ed4816884d0e3d02f63be88df0ed604e405e477f9b5a04dc621477d90a22ec412482471a651dd677587b91dc91c3e4d7870f0e7d0076459813f00391dae46f926a8e97178487392e085230a4c14847478552261a39bc6030d6d0dce25b8547055a375c0eb8807100a1dec3e8837322f91c3e15589ae872f23ac71341a391b2388c6d681351a9d020646c8e2280b7068c040805b1baa2f746e884850e1d016e0d1808100b604ec07d8c7718ea0e5c8144735896e342a394cc051c9a360a392c24318211c767068e170486389238dc51124b11c566b481128e233b8c5ca470b84321dcc3ba87d90e8e512447a4705832a432a1f2c3cf12860f948014703a50a18f41e784f5256a065485d414b822a0f1484c84f5098e33040a54701a5e6113237ec693096e354c33793ce8ddf002427a46a18b2a23e21acc6a9066a4b2c1ae835f25fa116c8a18358803f007c31f447380a61bb408d930d0b624e6a181c51507c20ac49e58ee883ef180c7308c8f215607da16bc98513260c0c1f084731301) (q (ReplayFast.packedGroup 6 0x3603e9491009e3e640218ff51cda1ea404e85a91b6a00ac2e6821d0d0e1384a2585af0d7a1fd4649835114a63fa431f800c813f01f4027843a813b027408c81e500fa013c6da90fb03f9027671784f480fb4f8410e80d100fa02740218ff51f32034c802802b014a1aec75a80f10b5e0e041bd8797013d03c67fa813309e9029606880a5013a161c2668ff5200a013c01586bd216a1a1c27783cb026603c42b488768267119c1ed823c81e32314618839481a302742c3849301b2300a052c3bb003202742c384cd1f3a01f4013842b09ea092c376409f813a161c266809280fb02742c3807d07de0e9204ed3e11f320e0c1c38ff50086034c802804f0056027c05280d1013a03c4368823f047a031c105863f1fee101a04ec09f013903c67fa8f99008600ac0698387014a08742d740d1805a00645fc823d1f3e16ba052c09f0f2601f6802807c813f07947cc83871fea010c06990050056124c37683db101e08f42d78e9b014210642c0407d81420fdc262858080db08fc063888a809f013c03e806d013b1e1427a408583ee18f419e406d80fa3fd47cc804f01a621641c190bb00fa3e647fa8043009e034c42c8387005602148d1806d013a24fc4f5407d9fea3e64021804f01a60214015849300fa1354801809f0d9e0e0c18c806d0da9027e02780851f32124c8018ff50086034c0159099022a01b436a8387013a27ac28a8186813b049c1548d8880fb3fd4021804f01a6021401583370c8a079436a90bb00db3bd4946856c809f02740278133066e28f40bf404f813a41e40218ff500da3fcc0d985110056027c05280d10162070c86281591f3a01f41f18017200a471448e823d125e013c80440d180da027404f80a520f2010c7fa8ff30366144446886a52a5219342f384a307c6159448e8df70a62049c089825111d20ec46d140a5837a537a04fc09d20f201b419b819d0bce1934468409d9f323fd40368ff30056027442c837d07061b4431e821d014a027c1c1837d0f2e215c3fa409f961a08fc40888d0813b010c7cc81b30a223fd40368ff3005602747de86a508be087404f8a3d10da024c46d87f5200a215c068804f1fcd027e10e8ff303d604d204ec09d0c7a07748b380db07c9027604e8a3d013d027610e80431fea01b47f981b300561bb41ed81351ffa027204fcf990366010c7fa806d1fe61a94436821d0a2200ac7bf919f1e12014c275846b0a7a1c3489f900b0daa016c77a406d80863e640158ff5013e3ac4078814d03ba087446886a5233e48ec36d806d06f6324c2d741879f3200ac7fa83872036236c14a88e2829b062404f40f1813e062483c8337147a05fc146819e813f03c419b8a3d029a41e40bf819f013e00547cf417fa33a01bc7fd414d808606cc28880f103ba08747fa8337020e00ac14686d51dea4a3402d8467200a0192078c0431f3206cc288802b1fea03c482a83db0ff2400c0998135070e2c3411c88da826b144436a8bd71dea07445e44133849e4672078c043036614447fa80f120f223dc14681330aa21a949a6892903820f8a099cd631bb204d472440f19f3203c4097c28d10b103c6847923a81a742c47f98582810b08748aa863d1efe3e6481a8ff5025e07dc3e180852175030635283a68143129c87786011f4d027601580431f323fd41c38b0d1f7208e47da85ae810b0e0c42c406fa0f240fc82b94710335016e09385c917b900d60d881148057010c01a85110366156c02180350a2206cc7fa8515130e40144c993e11322162c4c0802b122203042a5898d09b6016c40683511305016e425805a806b3fd44c08ff51f32010c015803500de232c0938085070e0e0c6d6809d196244bc857409d812209bc4c490cd1b1902166888d7d10b205fc83c822c80df0da47fa8f99008600d482a802b07b61bb43fc809d010a049c6c680d3130e0b5c8ce8bdd0b9602844c880351afa07444c3806f1fea085c42481b301e2366414a905f1b4609a46d640a1870e406c05040f19f32261c01a80431afa52440e68fb51b960f7c41788ed050e36b41bd8dbe81a740144c99055024e0f6c802823d1b32044406981270d761bb480283db0ff236346e18dcb0b9e377407880b3016202d432c813320f253ac1e28468826732c40488989078a18ec24740f1a196440c050ccb104de36b204ec111294e4f84801898707e61b9404e899d0ede268a04ec1270f16272c658405b8a9e1bfa01ac9110057010c0158511006a07940d94035808600ac28881b3066e37bc04e402b866e010c7fa803500b6529c9f08107029a261c7bf8639014204440158127134626941f083e713420794153402b97ba00ac6e583ff01a616e46e340d39bb641546b240c18d3e1a8c4d1405b806a26247fa8e6d01823e64078837b1b5a08740698d8d00b603945d2405b8182034c078833700b637bc01a813319d2134c2be849f25c104ce0608f99043a363402d837b1b5a5444a4881c91e5209a46d140f18182016c14083371bde034c01a908d1e8603c47bf88cf0c7d034e10e8d8d1fc2375425b95148183010c0938084812b407c27a404f824e0474178926d1c12407c09a804e810b3fd44c0405b9f3200d40218ff5070e07840f290b10396087402d8d8d1b5a09bc658818f23c613d202dc21d0a96049c42e899d05e22d7c65b4035866e3e640218ff5020e) (ReplayFast.packedGroup 6 0x42c4a8341f78d5a1a940fb411f8d561ab4381838b0d4a42c408f86072a0e07de4fd81b913e9047e35586ad0e061a9408f8a6502f327ec0bc8996823f047c85d83890d561ab41c581df03ca03b4381815f239a42ac07880ed0d561a14159908d202a0a4c415844f07ee1b8401e8fa31bf5047e08f83890a9e1b841498cec823f1a9408f89970d561ab435287030006047c1c581cb0d2e07dc10b822913f5047e1c581cb0d561ab438186970d4a07dc10b80030372086411481b3023e36e454890bb0de5086635681b90d2e1aac352838b039607dc0d9811f1b72276485d89c4842f1a943558a650366047c52841f78e0607dc52386c7000607e4349874513a2150482e41f9951a05e44ea41f7962e2a140bc89ce83d71b8402e858482df442c24880c882ab1ab419981550586224456f40f182de05b400a80f082bb079419b86870d1e51fc2aa815d002e2f4c13091190199076ea8f9414839b0aa42bb41c9947e024449941c38e5204f40a38be2837f2c3474a41b785821cb20d8c0f511f506b634a86cc833b0b847f441898ab64e720c3c63b022905fe2f1935882ef06e40a6c5a702931ac4020414183664e2c35c8813103220743ec86f50ef605040a69433036615040a488711bfa285c27081630226026e8c190a880eb18ec23c8481013601d20a6c1b3271605249c486c7029a223c50b414d83664e2c9c486c502261bac1d786b910263f140a088190dea05242d3814d02ee21c44fe8a131d3222c41c2806509c2464c2588117200e0b4a0bbc1b32716223a0a6c8f31fa252744fe414183664e2c35c881d0ef6206c3e888190dea05240a08921029a50cc37593890a7e0ebc3628213022605dc0f9414da62613e449441498366052428e86b8829306e47c58641102620643ec87e90dea4f1432f814929c205349738992829b084c0dc8f8b0c8206cc40987d90fd2206437a865f0292194c21b82a10f360d4c8288141029a3f142a0817f1252036c0f9417f866e0a04517909907b2002a0a6ca012222247a0a4c113285a1c520a0c1490432050437583af029905de890868b07560e320a6c1410366467c4c686c7112a262a0a4c53f028315240d94135843a34ea099c0131b8104be1a78aa4821f0e6c98640d780aa035c121824511b621042da40f18a16143c19640d18b42283a011c0250046013a04ad379177101d6046830880b718c47648634809f00bc9bc811a808706cc08781d1124100ae2c58e14803b076c140400b837a002a006c00d01a2467c7cc801d06fa01d40ed9424803b007406884ed0d0e1af4271800d009e00ac80284cf0f520252015c07501a213d408c83371bde26f400e84ed025e3fd40218107001a00ac23380f10b3e01bc02d40f180ea0034230812f00ea034427684f502320cdc6f789bd1fea03c200ec07501a213d408c84ed025e00347cc8ff5294e029c230886d137a0074078c46702ee490200ec00d025e0344053807509da4f840278f990f52138c078802b144613d415484cf233e11447fa8337020e0e1c481801d0ee9034603a88d101a216e47bf40d19fea04cc06890050fe903467fa8133009e435c06841339f3201d40278133294e4014793885700ea04cca5388d12a5204bc7fa8043066e041c006805b005504ce7cc88d12a5204bc03a8ff500860cdc083800d005602a42d78f7f070e16e402dc6d51dea5454288805a825f01d419b821d025e13b42df86d0825f087403a86870d7a16ec7bf409580ca1d2c27e407580ea02543e1804727c2203c37784ef2a52427a04ac075012a421c03a909f223e13ba04ad0b300ea3e6435d81330b6605047fa809509e24f54097413380ea203c27a40f1a94e0fcc56140d3883a2f0a052c56b08e1027ea8a81d117ad01d604a802b00863e647fa88d10d4a48ec970934d15460dec64980750b5e54a47cc809524760dec0218ff50d4a2a8c01588d125c2324c9a680750b5e027627a80450ddd01d625f85e100e902567cc800d013a13847de9281001a02742708df90d0e1af42718ff5012a438c11c809f07b613d204ac00d013a138434386bd1f7a138c27280a5008602847fa8ff30056027c04a85ae8143028487340d18fea442c11c409f80863fd47f9804f005654a404f85af0fea529c802910b21ae08e2052c21d206a16f427a409f882a439a04ecf99003e010c7fa8ff3009e00ac2768af109de1bb408d83db013a052429e84a322aa027c05287a90b9a43642d794a71d7d029680280a1047a06dc2d7409f8a7a0dec88b86211fd1027657884ef0236008c1ed84ed00863fd47f9800d009e00ac3528fbd0d7a05647e68473200a105411e80930b5d007e8a182ea801b02740068553003e027c8a1807d966a13ba00fc09d1f3200342a9807d009e00ac0218ff50b02332c2c18c53070e077c0528832801b02747cc807d00863fd4027802b001a16048b88ccb0b06314c1be8387070602942e686870d1e138c35e849b0656126430484d1093e007a052c7a91cda529c6f284d1018e08fc068400d813a3e6403e87a900863fd4736802b001a0e1c1c186d1014a529c87687f501a316bc8aa9035037e300a052cff5009e01f47cc800d013a173434386bd06fa0e0c3cb82a30c1100362c3807d2922013c26880b300863fd473687a9013a16a46da802b001a529c11f85af22aa40d460183f509e9))))) (q (q (q (ReplayFast.packedGroup 6 0x48f45044159a712146454a40df9922442c35584cb0f76157c69640db820a114a031c06301be0aec0d381f30a9e156c06d803d036610b45eb84951259018e19b86b1033e018c0f084ff145d018e0cf82bb233e0ebc10e920503e6085c2b1856101be1ac484a80c902de05641a4904b053a181c0918e9b1026018c3ec90a90225067e19b9205033e43f408f829a833f085c06f945f066e48140f982bb034e467c10e856104621ab47c58093151e038c090819f00a60b2a118c6b103e60cdc90285630ac23fcc18582eb06aa54cc21c4217a2220bca0f9c0df042e07cc11880b105b20bce15d81a684630dfc45b90951a5a1b843438cff227507ce15d821701be08c436f835705b240f40f94231842e0aec34391870211085e15d82170c2a085c7bf84e10a6e11ac8cf421781be41440dc82bb154e156c270853902a208c410b910b151600f435987eb10263cfc596893d0ec244a2118d05103720aec2ad80df154e1b848f78a89007a0cec58a86b31e7e08c449e421789c2085c06f83570a7246947fb421797ea1b7c32c8687042d0bc61e2847a81bf0d3442f853306661ac408f82eb0dba0c2c16181290bda037a175c11f19190b5e625860d0d56229a168c6b113750aee2bd93011fee467c2df8f7f22390ace356836519fa1b7a0d7c1af13090a9e2ca88f9042637b4339428d807a4e22143c1d102a618ca138c2fd0c9e23e211bc6c7220907e618381f8835f1c8c4f4417d80a24cda0b6c39920dd017e2c9816d11f2017c68b9155202a480c10d9063046a0bd202fd2d500bd05b609188190dea05b47c594e10c8200f4089865d02fa06cc410935f09761a6c0ee88bf263505f6a70812310321bd47c586410cbe0a8432e84ad007a2b841a9859311f2156c4dc90150e5a114c7e982c082db1ac400741238d6a1ae434b869b0d3200f40918a47148a05b44828c910b36156c8af817d21760c7482c417d8c96462c1a282f3110505b635c803d08aa4dd2091c5a70d6a1a6c35c803d0d32291ca708148821308740f940798c7a5182007c0410d26020c00780790366048c40988190ea21bd433284bb0fa6211c08482af04a606d41098270824706cc34986b90d6a32743378a15081e46642b9837480f3020c356869300f2414c20786b506da19bc19d8e4f277d01e62ad8693142e1b1c82d86f90d69003e0208123001e01e428f855b035e18e401a854314e20f2465c814b0f1101e60208123001e156c04182b10d5a1ae46f59053095a285c2a285431242284c1878199079e4ce431e895d087a01e43f98a108247020c35685470a82048c35c8deb103a15c425d877b177600d4509867903f9048e28c857b0cf200d2084c66f108e0ddc68940f182da4bd4078406185da0bfa02fc9e10bfe017c14380610792164ca3a85c119d61b3c35b8ee124060a5c1a540618b2617fc02f94751ce60f24214405f88aa0f242ff86c3050e017c94c92c71e22018478a85ef07d6164c35793931e0610bc22b804711e2418ca7b40618bde17fc94c83f90b4e106c20986c318aa4e4c78194d519e2048c22e942911e241fc02e405f850e17fc94c85930d5e17cc40f8061046e017c0848413272633aca6a8be51ad5017e1f585930bfe17cc94c86392a46462c1cc805f195a3e1a084c5ff1e2a0fac2c985f325324b1c0be8417021105f62ff8f1125323c0c5f2845719e605f458941098b2617fc2f986c3085e0f343c6805f115604249cd8556850f17fc78c8455007909f633f860e84db3c0c6dd8f0a84d349f411d421fa9a6087a0fcc1f914c902161278a4f294e294401a83f9155a00340428303139d021601a83f9155a290401a8071001a0fe428a83e118da3f1c6908085006a285c1568ee7096a28d2127c00d006a093c50b82ab04d212b42c381cb17761c2c4c64269942e0aac44386a511a6157c861803507f209a4a0381cb0676161c7f4897b1f8e534a134d409142d093e50b80350497502c0d9422d801a49720afc34d02bd07f616888dc82f71a2488c889b0d560d3432c86e119be39520afc3330f2a26e40f293a1270e0f4a0a0c15507a20c9a01ac22d144e29544c68035142e0ab40a08a3502be06cc3a78d13279e19042568a55061e290428b88870b023b7c2c3855d104e0aec91789f082bf285c15686fc828300d452a814102be3274520415f942e26340eb881d0ef6419450b414194aa263401a8a170e9e1ad440e877b077239840d9403594aa1cec0af81410e9e1ad44098a410fb2145c0bd8009878a468c01a800882f726340ee8a4f0f1e06e4a1594e1022505060d9851d0d72204c0a08a4f0c7a07748b393130495057e52a898d146a057c9e681b282bf29540af8213110e29042a68d170a2e29440bd8a4f231e10d48359041049a07f2125d1f3140908f62ca835884731a9436f85a502b61e7a116ca2727c240140068a17131a0ab43c793d1142d066602b819912d623e20edc1d503b508961fc9024843313dc08f42178ac2545c37041f78d5a1a94185411f8d4a1ab418581f7023e156c35586ad0e060e2c1c480ed0d4a1a1434386d10566423431e829319d22c3410b815f0b7e13b210bca65042e40542dd83f7220d085e31c863d04321134a8d8216843308641e185c4843316e4276421794ca18e431e83f7089a441c51f85b9075107de0fb86ab0d5a1c0c1c586a50c0e) (ReplayFast.packedGroup 6 0x45ec194913b19aa039c0f0891b1d36479412b4033801a00f401984cf0b2a18e40098a6515b6183471a85c10a4a405c02486510b2a18e41cc8e35064a086c7bf83db1fed00ce04f80b301da02e47c5867f01b60c2c019883a81b73fa41be87368173027c0f080b50162165431c80b9069a1b6441d901522aa3b14225816b22e102e62ca86390172180c91d86a5191246542c740b981721b4c01e809f01723ef433c8eb68173004c05c409faa46004c04f865322ba002c47580b9a0a2018e5328ebf00c5027e01e8639013e3dfc2238a630dc236442b1925e813f462c33f889b0dce490c86e883a807b548c00981e706b63afc01e93e114ca018e1858178807b077c0f3915d2a460d6c2ad8639108a1b7437088cf08c60b5ca3c4031894a036a009c063002600f40ee8031013e18f438488f90f560f3c3b5409f8062004c01e81dd010f455481a89428063004c01e80310d62548c07a80871f16194c798915523b60bd434783c102fa13ca043c0870a2600f2043c013010e06c2049c6c71215021e00980870b2a00f4018801703ba0f3ca6384f4810f00f40099523010e0f3c65a8578810f004c2ca803122ae1a4201ec0310026018c02b8087017200f431c85951d8a2d1c0828fad04be361a01ec087017219ec04f801300ae00c4031803d066e07943688d0702ba3eb4049403d807a018c0438ab301720b049ca87ea8173004c02f835315c2021c02b803100c602e44a7861d064902e67c5905106a602e414e901522aa445434792ff20c5027e03180870026015c86e90151b0e2acc04f83210519027e031801300ae021c86e8031066e480c07c8353013e0a5a07cc0630026015c04390dd202a361c7bf85bb007a0b42049cf7f0af216fc2db84f3273620f2043c0311aee05045494031812603e4009808700ae00c43558063066e1e540af8d0715ea48548cb82b922621b5c4dc40938026021c02b90150026021c02b86890d0e018c97f81370126361c01e81b68127004c043805700c63f2ca2b820111ca0d5431c8092826f41bc88c40f98026021c02b803103ca03e42df8687223e13ca084c6ed247103e601886ad03be04c4009808700ae07940f386ab0d0a455486284350d620c2c30683991b7a315408d81371aa9021e00980310d561a140ee8087079e18f435885c10b8e1b8c309860c810f1ab401880132176345431e81dd0d561a14358808701f217042e3860d0c260c2c38340f9879e004a043c35506ae1b5c84b403180261aac018806311f6405404390dd1b0e1a1ca6e4087802600c4355868906660d347e488fb22aa088410c4031807a1a5c01888470fd500c600980632626077498e4013806206e4043801300c62cac01e93152711004e00983372132069a06fd3510dbd024e23186e0810f004c43c8063034e00740438355069a1eec2ac913101323712043c6b1002600c473d401d86ae41fc00e403180260cdc03186ad15c20d4c8288f8b010e21e40f289b902aa00c40d3833720fe024c776809920ce1742043cf8b06a61ab400980631efe021c1e88f79013f2afc7c58353066e37bc140907f2202038c1ee408780260d4c356833700c62afc1c54013810e027c009810901be048c3af806307f200d434980f1846e06ca06fd4e10295027e06f809f0cf6004c0d3854d0295037e043809f0026018c4eb81b900c60ecc00983f9006a1b1c54c8cc6810f037c07881b900c60ecc043801307f200d4363803d162903c606f808700c60bda06fc013022a069a043c09f00c6004c06f8353037203c408a8b051512021a078c03d01be0d4c07840df80c6004c1fc80350d8e1a4c5fa80df0abe00f4078812310264c4c3e940f180c6004c1fc80350d8e06e454483b30fd5037e35586dd17ea442c0318013034e037c55b80f11f623ef2078c6ab0dba19545fa806305463e8206fc1332345027e0098063068e09440d3809f166a468a04fc34704a20d341998220810f2ac4663403185260a7a009c031002606e454c806500c61a4c35a88190ebe1f94043809f12fa25b44b381fb22de25fc289895a813f021c018801303722a6435a881300c61a4c0d3851316561f4c2a28a4e810f018c00981b900622a640ac86b480274eec35890510026021c06f81bf10ce0874725809f1d19037e0d3858d00ca4eec0188ae107e2037ca3e8e8281bf01949dd8ae100620fc43fb40878026018c05b852880274eec04380250026088c8f5917a810f00c43568ad31f1641449dd8065034e102442d857f0f76194c01e859917c100c6355806301e20d04a7088b5277600c4009808723d647dc12b403180620a8c0d380df0b0d03c6018910b00c603e4325816f06660d3464d8a5b0abe03c20b7c063037203e43258b2b0c8205bc0e0819f1015070668c89f8833f1a4c12a88fd0ce200f43f5416f80c606e449c869d02dd03e60dc86ab2776018c36e834d151203e40b7c03d0d6605660b788128063018c01881b9033e0d3455883b302b2019207cc0f916a1067e03286ab006206e403183b30dba192c595815880631aac9dd806500c60da41a990511f1653842a7819f08b2070410b80312a1a083428f81f2842f018c9dd8459033e4144a70835322160da4032851f0a9e1aac0e0826703e70b3c7928ddb1bfe3c6c76a80fb140e0a0c2168342833f414457080631f7505be3498a4f125a)) (q (ReplayFast.packedGroup 6 0x40e94c83c509da0bec80140ab9ffa04241e280ab253218f479a40b98c7a165a055c0b90156040a084c0b9015641e403c81039f16010205cc087078a468c7fd84e30172011483c8f9d257e11ea05ccffb09c602ac1e2842f084e180487792e08157021c1e280ab1ff61aa434793f105e241e480283a7084d02ae1e284f5017202ac0438115078a0bdc94c86af0bb217841918f77043a048494284272a5a442205cd1a30172012c356830f008207f494c82fb266d02ae0558087078a040c2148fc307d20102081d079017301e402040ab810e045405580b920ae14a205cc3c5085d02ae1e284f3166e1a1c34784e527e20bc483c8429283a17bc17a40878c76378483c80ab078a18ec23c844323463fec34587a3010e46d2055d1a31ff618ec6f0804b078a11e4316862b28f6110c21f90790af23cd4103889d29c61282043c137085d021694283c50155016ea9191f880af015c3e180f9010a042402b805b07aa32d202dc0f900ae021c03e85950c7202e4081805b2a4608044e04103810a447c02b40b9810e021499d9305099e1ac40ac899a810f021402b80f90d62021c1e788b90c1a0f3c45c90eb0205021607c807d0f2a03e403e808500ae1ac4032830d0172133c08f88b909ea46740ae8508823f133c1868065078616f408f82010f86163c33f8ab5094a3ed208fc3d5043502e607c807d010a015c05c83c307aa086c07c80570c721654100805b8ab6016a05cc0f900fa18e42ca808500ae1ac445c80b9002e00a401682010406183413e805b0bbe3c1a05cc0f900fa22e40ae86390b2a548c04283ad023e1a1c271805b017253fc368833511c9047e02b92ff0435021607c86b1023e03e403e827921d603e4042922482bb43ac628405781f2015c38482db0f59040e032830b05fd021631c868302b900d60b7817902da003401a8065010a05ec566851b020602144d9803500ca01c45688ac707c21ea46368c7f07e602a41d2417b810a26cc01a806500e2040c56887a9158e14541f0875d18d9040e042816d02fa040c567408582fa05b4527817b010a092a0ccc3c307aa418a0bec24f02d905e692e816c810b02140b6ca5502da05e400d8123103a1dec40c86f5142e044c9ae886527560cec528864127a505e60d48a55035e05e40be8199042627c434e8672835f05b4020417982da010452a812310321bd44098751035205e402b82130c8d05e652a816d02f206a60b68a1682f3010409188190dea204c3a88647042605e201ac3f9006901261858048833f1304a8e4191896a01920bec03502fa295428f892902de285c0e7874f02de285c836898c82fb02140d9816f142e24a401a84bb1a1626320bdd3e100c905e602f8f3082df00340b6c01314a905ae158834b060e338a0afc60d29c9057614a9508826f12a486f412981da07ba081c6a92249033e081906480cb04dc03294a7019e28b2085c6a506ba0c6c11c823d0251040ea528772819f057c508810b026e01944c382ad02be033c15782b12656057436883cf067a13b427a900316ee2cbc0819035028e06445a7410b8216057c067816b055e4cac09b416b826e01944c382ad0d4a172c0ae866b10ea288c1b981b30ab61b44569803510b6234c861854f0aba44e4089859506b60d6405982b106723bc410f410b93d6057c09b85cb130e1fd411483050005033e0ae80cf0da20cdc08540cf80ca033c09b815d0da21aa4508810b066a27fc45781130b2a05ac2ad867920b223320b5c87500ca057401a8e930a820f3c0d481b28217248c45f85450ab600d2067c9eb130e1d1c09b815d0da201943528a11019e3ebc08989ff066a042c491831f0a8a00d20aec15d026e019431e816b0c86529c516416b82be28441558a230c2205ac09b816d067648ec2a7816f08c205640d989230cc20754a0d416f8ab600d451284db0e2e19a47be416d82be1cfc508416b80ca04dc31e863902be1a9445a8a1113fe044c5118255055605ac0c4855b006a0ac491a410b826e1a941b5810b129105760ae811282d70abc26781b3119a27745b68d2682bf003409b415d8c7201920acd35f036504de0328a31026e004c089801b14220aac923805f145904de0328a31026e048c40c86f510261d443508213130e053e9e2885326cd04de518814f026d052e0a588f8829f165447c92b30297084c33941379422004c518411f8c1a09e207cc0130291036e5458673035d02e631c85950d6223ec306816c80ff0b248fd407d8026006a005c00b24a501269b7800b869a30bc19980490ab607940f3807d269a1b743f6800a80fb01240f295050d0e1a247e4855b00f9012601984612a0a0d341998617161a3ee4019800d009214cc08f86dd129e0c2c161832e80930d34199817b157d00f64e38986806700cc355910b0b3602bca70864b0dba0d341be8049016a00f40a7807f041e4b0203fca53231201fa024c6ab0c961b741be8379069a348c057859b2216175489e403d80661aac32586dd06fa0de41a68d23015e442c74a82a30a9e072c009803d03c225840d98a3f141e12dc3648b791fd900f6355864b0dba0d3469180af002644f41f684cf15b6219c78940338066003401e80490026027e10e82cc809300340198606807b00340198607001a00f47c5830a807b00cc10e86530ca200341859051037a3c5c01983870026) (q (ReplayFast.packedGroup 6 0x260c364801b28e6262a042c0851321006e00d80f900260274054c0090c7a1ac41e78ebd0882019402f83a30c1a0c3c136409d8036048c3af8693036626248b7802681330cd4035401b8026261400d81490c72015ca568a8b0b2a052a045d1930069021e11b8034810b004c0a640838a6e00d203ad171006901ae368933106ba09345f28623245d01869848933141e50ec423811300d600d420880d1225234ac3b48433035a1b3451f8a61169605c44a140559c823d02026c3690081008e116806111a2008c054804b873610543a5402395a6430c02a808300463fa491d8f9911a20184a94804d001a15fc90c80750096178c8f288e280973e640068ad3010607a405680231fd2234490c923b0afe012c0309529009a1a9418080d70bee0192041c04b00463fa491d8f9911a20184a948ad3009a1a9402a857f2432078c041830111b6035c03280bd203625942fb40839fd24fe42f1808480ab012c0118fe91f3223440309529009a00342c3897b11ae216427585f08097008c7f48f9911a20184a94804d001a1a94025885909d617c418082c50586097c2c3907d12f6238a025c0231fd200340e586410dee2612011cf9911a20184a948ad3009a00342ad80350d8e1a9419d908f06c60d7404192e10aba012c301841f0562008c2a5858703963c5c471808b116a34d4043891520f62612011cf9911a20184025800d0562423c1739529009a0fe42ad86b10ace008c33b85208097020c970835d1f320b84173836311a20184847833b009a003435280652a522b4c2ad82b10132012c28a8a15118637242069406809754a403280550aba33442598d3500963c5c13788308097012c42c4099856201941cf952920fa3e0c7d18859043e012c27588c3242a1a4428a86cf0b6212cc864930c810700347cc82e711a20184847833b2a52013432086d901061604256897b013216bc50a82a90cc6205204cc6d90b02127c4688f9905c20d8c030908f15a61a9404e94a70dd216c404c409d893e182442585d9229a026685c871e81071b64030896f11a101867cc800d060a23443528061010602743ee408380c240147ee80c080c3020c00682b11f320c145698099009a234435286b10ace02ac03080650c06401426384cd098a0214066904b0ca616640c48520819b019426284cd15a6159c85290390a41027664885e1033a321a042c15b04664822030cf99001a0c1446883f9010a018417382e3013a18240538cf4810713b427a84e308ca026400686a50562212c37f80a10156200c041821e8133026481f84f4813323442c38425265e13d2026c8d1043a16f402680cd015642ac2c3404d91a240ec006821d05624f8403285bd202a529c8958711009a16ec8aa92030ab61bfc2af855d1f46230c09680990896134405980db25061454456826b1931036e4688f99043a16cc2dd94a7001a3b1408583048133156c26592b5013219d2026c8d1043a16f49f094a7009a487455680ab232e039485d870509e90336a5393e1155902ae27e842700c9027635288551fd102660648f2927fd02163c388db0b6a226456b83fd0e4901d64a0858680df0e7c986404b826611cc3dd8586804f156c01a40098012008e0068ffb0d0e01bc8e04009804603e400440238c7a008c1e284ed23461bbc345921a8013009c01180091ffa00d40d98933141e0a1c5254027830e468c18c804b02c2008e0048023098e3f844ae4023878a13d403783c5004e18ec7bf830d05f2008c0128119022e2d240cf802d04fe0ad403a804125323afc1fb834b22d207e203acffd006a01bc0bb80850f4201d2042c0270c763dfc037830d0046009494c82711d7e084c001c0db000501d63498a890d661d7c0784027804600b403783c504fe3ff4013863d03ba4ad41839079031e10e2013c06f1ffa002401183c500fa13b43438027031e026445a827f006a00c403a830b00b101d6957830d00ea50ec6d040758a6a08dc3d889fb2762292a018cf7f0081009e343802d004a00247fe806f078a4ad401382f11f5200c436d40278d9e1a1c0048ffd099213040668fa3157e0a1436d4023878a008ca3d848a80470464004806f0d9e122c013867b0045018e2a081b28013002451e8009066a0f1499391a3098e39dc08b8075032601fa004c06f001201f431d83c509da1a1c347835f00c632ac24783610dba1b7c31591430661018e1e284ed09ca1a2c8d1863b28f6012c16a86f1076a192c79a4009801202140378a612532018a042c00907ca2982004c00901560f1404e85a7010902ae7fe89730d2a169c01a86c7078a02ac31d8f570862209427687bf09b214bc02040ab878a169c27691a30d1e0f6c020911922160982037cffd020601bc0209005021202ac081806f00823fec272868f23460f6c09984c90982056c020914d0ff5040e0378102821301bc0848103a7c20c3c0814109815601bc26384c109920f148d181091ff504567058ddf0a4e3812084c1191f3a13640208035147a07c406686cf032a51ec23f914d0862509491d854f038e087415886d5043e54544a888c30a2220b2066c6d1265211d406694d680df02ac26384c109920f147fa810909da468c7fe8687023e0f4419b806f06a6045208fc4ed0d0e0274099812f022b0874294905100262afc0e383290da904268018d170436455416281ff05e9) (ReplayFast.packedGroup 6 0x18dc886809e8193181c0978134813f003483f801f025e027c69d83871eaa306a002c0050155016619b81e506160162042c4a3031d007e00f80850192161407484cb0986038c531827681d30214064858502fa4aac071c08501921614088817d003e41440988fc71a51032608884f503be079c042811102fa007c7b090510262155a02cc3910da2038c02c4085803e04440429477106e408428040858aba157c00f817d022202147f987a90aad021600f817d022205541a98f8b0d5a00343e485a90b4a0a7411d817f29c217a42fa8021010a0a8c064838f01d234a200fc17d001a04440c081e703ca0df41c181df02d203c40cf8189095630fc27a84ef003e0cb47b086870d161a3c01088c706160c0414e80c9241253840914189801a0eda0c0c11109ea161c2c18f85296e21620bec17d022213bc345868709ea0f2c0c081e703be00847ce8556830313bc27284f50b06161c21090711a5105f608884ef09ca13d40be85830b0e41c4210885882fb0024088918f07061b44019863e82d30df4006922f0615030e91d93f9129e030c2f5416787760efc267413b802613ba094c1c30e52377409d8c8081a312742f540978a82150c06840938026020a015c02b004e02b40e780ad01265052015c1b3015a04a40ea81b1018200ac0ed836902061b1c3628113031205f431d816902ce020c155868b02f2444c317829904ba44ec313802f012e11f2015c0ad0366075406b81810e621de4015412983660da40a881b50d8e1b1408982ab0312035c0a784b702522dd46a58b3c831305f40c441b5815a06cc0ea951f0ee600aa0d8c0ad02161b248f986cd0ee61ccc36483110366075400180d706e20aac5fb8313030104166488f57020a2182032c40100c906be2028064835b102c032407180e201920d4c4bb00c9069e1fe8064833f1454032419d87c201920c9c50d00c9063e291844e8317148c80640358a7200d20c4c53b0069061e29e803482fb111401a416782ce00d20bdc449006905a60b4803482cb059401a417989ce00d20bbc4e9006905b6300874a814b072c052416b8d9e07620b1c2990c510536011839681d7008c0f8409b8d56182a03bc1d50bf100ae83280a88007000c0d98103013601dc015409b821615040b180348057000c06086c901d600ac04d803481d701f4957402b836600ac03284bb114603c2015c14900060304364802b02be16544878213039a02a2015c0c10d9200ac054407780060304364859b00ee4a6495780a9025e073203bc003092e094c06086c90366019425d8077019a0aac9b591990ffa4abc3a894f90e1101de00180770366002403280c101d603d403e40eb89761b249579199055202a204dc241031605241d783cf228a057a03bc63b1efe042a001c0c10d9206cc089816b0c82190c0a486ab00ee3e2c36e80bd06760af418b8763208e1f6c0018823021615040ee803502be138404d40038d564abc0ee859301d6000a03bc16b0226190c0a481b3019a05b406682ab023e0304364800900ca12ec03b8f5b017a0adc0a6919880ef1d943b48755035a3d4c03b815e82db044c0b586430292047c06081b30a82002401a806502da05ec9b5416b823e044c06086c9036605dc0bc854102d600d20bdc7fd24a202f20bbc6c9036605dc0bcc00900ca12ec8fe865d0cd220d43fe417782160774004815f00ca4a3ca07416b8226030406688af029205ac0204127823e044c06b817102ee06cc25b8179024e00d20bcc1711ee610cc3f787e90c361efc3fe866b0a5619842a782ab20a203320bbc6ad0ab600d40788f730b861fc42a7877b0dbe414419d935d019905c62a18547006a156c0d9416f896e035a0b6c61109c21ef4132811f0c823e2c06682ab05620c3c760414d85622d92093c6ad0c22138447481b30182047c3628127029a19047c580cd0556075c1ba87730fa60c3c5b3414d845e0c540af41278c2205245c792570fd21ff49e280a8820f192c3558fd480d7150c33e400f866a033406b81030ab601ac01a810701e202f41868bbb0d8e150c093836d03962d046d2833b1046409c3db81eb0a9e05340078db48253409c056814f019a0754662812927b6333a085c10b0ab600d42a280ac82d71aac33c870882c354544a68d1d17ad01860308c73091a31aa030c487090a31a2001c00300c1057e0018a6082b7000c0b5409f8006027a0a7c0030391053600183bc8297000c52e414980062992097c0030651048e001879c823f000ca1d410b80064c22084c0030695040e00188a881f3000c45240f18006292a06dc0031505035e0018a3e81a3000c58840cd80062882060c003141d02f600189fa815b000c49940a98006265a04ec003134d021e00187b2810b000c04487411191015e8e380348027138401a400f866a2b741af825b2371000e35880130082015c0078003054e2872001c6b100ae004c020800f11f6084c00192dd102620643a886f5029d01f62ca805f8012057a02bc05f00ae1ac40d3804080bf002402b800f0d62183c0e9405780be015c22a800e80374bfc99b40038006003e3588013001e01f2001c0f9010a006c34985950006021c02b400381f206d410985950c72021400d869308aa1494001808782460b0c356875f16a6021a001c0f900261ac41838002810b021404e800900ae004c054409d9312)))) (q (q (ReplayFast.packedGroup 6 0x45f405f87cf06761bd445d86dc80cb000c01181b3039e01dc004806500f214445198735131501e634a854916ae34f4067898880ef000c01181b32722000c01181b3039e06a416e82ad131601dc4c9406b8006003450a8023036607b40e8851116ae01ac0068003143a285401181b30a2207b403b800916aa32dc509407780062ab40ce8e3a80d700340018a15004606cc28881d1200a06a44c2807117fe3f1c7224067a00a000a032c00300124f8451c87351321017e0068a150b5e261202cc0650b690036006800280af4d8c2674055830a07b2026c003001a07b4026800316ae2d5400682ab05524ea44898549196e1e044d7800903510136154891880931a542a585af1489010628885511c9100e606d86d480670fdc055402f822a029402a8e8b0a4e37ca00ec4cf0155006e01180038036000c066400b81120232001c00b0006007437a802f079e00cc1098709014e05244328112803b1ddc00e8b7f015900ce155802f0eaa1bd413a8f5d011e12b403c40319f56024a001c00b0036000c060402f8082006e00d800b005e044c019815f006209641288c9b02163e548a1918280671aac2c98172806300bc005812f0012006c35588b5043a183c08f8e64805f002c004801b03a603d4307402b80261c840454027802640ba00fc4e309d9006e00f800b0c7a017c00483cf0d161a1400d8ebc803f05240af858b013e002c004812f0b5a1f643fe80a9020e4f1a001c01f0006057a00ec0872451003e071818702ee00ba005c0f1003a003c2b3800b0a2200ac06b8097015a0a1c201886f03a2004c3e580270da2053c5728b3907062cfa015c0d700621ff43ad802b003a0cdc0078511003a159c0058097024a479c0e5854f20a202f415e8feb067645fa018c01d004e3dfa015c01d1efe1f2c013c00f0a8e002c3f487610d920c442eb87d302be19a433686390226047c18b80310c310076007802b003a003c06b80f10aa214448f3401d801e035c00980270862020c2a7801d0f96479c28880f0803b004c00e800f01ae002c36485d7201e057a013c01d001e035c013800a80571f543bd80cd02124e02013c0130d92009c8c18b68804f004c80792ae803b003c06b84b70ace002c36484cf020603340788193003a004c01384311f5600ac3e5812523ce07542a780ad00ea015c27683af16d22e04281839d255e2d141ea91ad0cae0272015c4b70a8e2e1c3e94027801e002c2b380d701e200740098193099e12dc36480830a9e2e1c9a4401d832612dc3a48a5f0aa2136c9a08667255e044c8f384310c721f347ab87b102920674283400f801e00740a580cd004e044c06b843300160c4408f81710d921bec05e86ad15a622d40198b6b024e0324042802b20962f7a019c61b22c200c619d802a803b003c00e81b28057190432180770db900760058113004e095406b801d015a054c035401d8226002c12a80270622079400e80a9055200ac3f8875704e6023c09a402b804e044c06b8433001609541888b8f1ee6052432086ab19224f4c45a818f1d960dec761401f809a0332007c00f0066002c18880d702e206cc013801f013e1aac325890523de538419d80f10a9e02f408284db0ece1b3c0a88153015a01640cd401f803e009c06b81710066002c3ca80ad029e054c0c180f10e5e136c3db852d0a9e160a007c00b01ae040c0b881b3019a0aac026815f0562003c18380bd16de3e02007c00b0622364419c835b03c602cc569800f0c723ec4306815d0c91003e31c8595004e38d445c8ec500e600e4063855d0ca206942c2400b8182035c00581410091002e00582b10056003c1878b6e801f04c401385430062044c36286cd0ef6003a015c00b005602a4158830716e2042c5b787c10dea010403f8067029e056a033c6f1014621a496d80b312c608fc926402b8016042c02082b106ba01f406680f1015203e4056814f042a059403381b30056075449a406782ca042c013922f2592136c320854f00ce19a459d871702a9019e7f78bf723ea019c7be84b9095e1d320b2c6c5167a0556439811280fb002c03e82b116b62d647b580ac80fb0ac400592db015a053c59d807c80170a840058108826b530c821818a826300c423040df81be17aa091c1af1c7100d601a8186820f06a40d940dba722545205ccc730a4e31e204dce471c7e149c6f440918352197203ec0910562042459e8f6a809b169c02640778d560522001c0030a9e03c403b80af00f901de004811300ee052434f819d24ae2e3c2c885d280ef002438480a904260aa406d40038c7a0c44001807702924a646488709015202e410982a91f6a026c08980dba8ca1d4c038942680ef172c1888003004e002407884db0d3e06740cf85070f5e1fa45c7807d022500c6113803080570334056802b0a9e01da04ec6ad1539025e0b781b2806b4e9c01a407f83221992018c041006206cc078810700fe154401883d1012e041c0b7407f80621184081807e812f1444018809708c215d43e786f50246027438d878309b201fc046c08d030d027606d84830139048e0a88b8502c9041e0188a3c812f118404b83d900fd00c619a8031010e4fac0208107013d03a62528860810f18ec043407f866a059400984df066a0594071807f15524e32071c17902f6061a064c4a5031d027e00f812f0152181c10e80c90552) (ReplayFast.packedGroup 6 0x13ac046804380422162013c069043a009401480170b3a03e407a83930421004607080ef01ce004401180ab004e1ef4060402789d600ea011c0b501b9004602380790036022c07780e701da072c05a80b1005a00a4012801707e2182405590f90b7a030404e84eb027617ac01080bf015a190419d82e70366017c1b787770dea0242003c07500b2236a000c00100ee00448ce81f7004600dc04f810b00aa13ac03587bd0bba010c32088ff1c56012c08082e5004e001c2a591fd02e22622003c01100ee00048ce8023021607dc04f805509d601ac01b87bd0bba010c47f8e2b02020b940298ec7004e3c9c17085cb00ea41fc88080cb00e231dc6358c2717b6315c03084fb000d01d635f85b5035e135a013c2a523d6009c425404380ee00040088023006e07dc00d809f00aa13ac2ee87bd00a6042c041928500ea010c94e809500d901d62ed90d901762bca021c077000200448ce81f7004600dc00d810b00aa020c94284eb0f7a014c03a929d0086025608b84dd009e1b3c389408380de043c34682e32539015603b81f700aa027a011c0110002020c8ce80228107000403b801103ee006c04f807d8006182203acbfd02463912001c09f09d600dc02985b90b620f0c3688691298e0634162906305c23d9c0c395230005009e35f85af0b6a1e640134055a33a0152035c5bd2989015605584ed00d6138c089404b96622e240d78b82804f06bc60b402380d602aa008c02700020024008903f203e415c83c8587016a012c02a801309d6138c2f58861004601d409e8e391c6613ec4ed89c280eb3cbc79b8cfb1e8e3d04281845d13850156008902f008d012e000801120f23edc886807f1b5632bc137821d1b15008e008841d008d004600480110002008c03a8bda804700440138001004631dc025813d17f9012e613801b023a31dc03b806d194a015406a8175023203245f5803703ee0a2407d81ab059e17dc07181f5060231040dd827b04561ce439e87271f66055c87285eb18f1009e008800100fa009c00d800900ea2f6c025808317f901d603b905501fa0b947aa91ed20e207dc0628beb00ea02e49108860803f0fdc868801e810704f463b404b984e01fc03b8ca5012a035401b81f701c617dc63d8c410096090c9f38c170f465312013c07f043a01f403b8001006e3edca96901f016a40fc2c3804520ae4434004807f012e0a240168047049a009c817841d28e217ac430809b0106049499240978b0e1bbc02184230e39020e08f87991cdd01f603b80010046407c05a80b320ae40fc2c3807d05ce019c17780130bd602b2011c001002201dc0198c7b012e012c0118077041200446208c7705da2f6c04180c727ce31ac27d811e810701dc000823b05de00b404140038186000a006c00d02c1049e1488002824b00344a8411f801a230a08ac00d250d02860508002809f0034027411382da000a04ac00d0129042ea538002821300340a68002820f00343874043801a010a082c7010005040e22d80028077000c006803a81d7000c00680ea81f3000c006889e81eb003440b800281e3003442140e3801a221206dc3fb0005035e475800281ab003491940cf801a3bda066d3f9000503260069378818308b400140bfa5c2000a05ec89d000502b691d80028153436c00140a59fd2000a051c00d0671027e35e8002812f1aec001408f8d52000a046c6a70005022e3528002811300345094087801a2482042c00d06cd01b600681ec80d317f4001404b8c02000a01bc00d060900663608002802300640088eef0067003415840198006004400080770c02006403e803705da012c0068069112e0a3c630823b09d600b4019404b9dd604fc6d54037801a0ac474b402380da1e8c44940198022006412280030c060034158821d1cdd006600186010c06004400c8993132220fc8d34019801a000c3018011003226dc158868121363bac0e5856f0b0e545200cc00d00221a541588b751dd600340018023130a06cc38c932a802300640008011001a01dc02590c1006d012e742804b027e1db46c54037848e035401b82250a09012e74281471c0d0046001800d27c201a400080771fca47e45fc8efb040a255c39080110f4610bc3008dc28033006400193e104390066000804b04923a2472d8085005a0eec00c40858006180403b86bb1d0a021444982ed027e362a025c0010096011a042c0690107370c3d1404b8006180403b86bb00d2021402584ed0156138c6e1404b801a014c1dd84eb0342020c05981171d66012a042ceb9028e04fc709876d1b2d020e80582688097003448c8fc103da391409f8d7a808f23440014019800601a403b82491d12396c35d86010476082405580c727cd000600188d1000213d42118bbf09de13946af80191a5e04fc8938d0e8033000427a8423177e051c6af40019ac2357c00080191ab206bca948bbe8033000480b80031ac2012c000cd5f1aae06b45df807b003235346af8d57035a2efc90e8001008e09bc69b4019801a355c6b08d5f035a2efc0d38d591012006444b8fb480ff4f84001407d801a0c1403b4055801a015203ccf99000501de0018f130eb201dc6a890551b6e04f409f8c4f207e38a203bc143028a04e47148c4f025636da018d0e9006101ae80b8bee80cb00340018023036601ac0f68065200a4e442a486a50352)) (q (ReplayFast.packedGroup 5 0x3c00e8047011e0054163939b01fa254c37783010b6254a419d835d0a961b544d6800c801f0074023808f004a3d5400c801309da2bc4005802d005e0eec2fb809d06020b4c2d1835d022e03fc007862501461b42017c60900624892016c0470026023c276800b0b62066485c401980f200947aa80470036023c008835d0032138c2759471005602fc3208137005a44b401788a100a2016c840913b043a01fc002402f808e0364256801d014e0124363801b00c647f2016c047017e04dc00d80ab0f5241e4084802100fe0024074821d005a0494a8a8041023e0202016c02f036500ae2f580d1014200a605a901f0155006603c808f004a00441708f5502220074023801b0d2213b42f285b12a5202a415f8001003202fc2f5908d01aa009e10f865b0251006603c8047011e009400882e1003a179427686910b6202a415f95292046168c1d08af11eaa044400d861f0da2329400c90810066235c42540198152002400d8001036612dc00c402580f20074023801b011e02dc0e283650566029407b85f70c9601f4276401d80f2011c00d808f05ce0334052817f053a178c2fd900b129e007401284eb0026029c00880a90162415c3d1800909a5009603c808f008e0b9c052817f201602b40128099021a178c14e894f0416081c066801b027613d406780110d9e035c31a819708da01ca012c079008e0b9c052817f07b613d4a94801b00da0bb442c402380f2023c17481c5002100860939012803b01e4173949b0149004600d8010803301944924017817e127c06d401181be02b2002c00528fa1e9c002c047003603040478005005a00a401280170c120f3c801802b002e001430483cf016a00b41f880ab01ca400c10084f50066004405885eb00f202b43c8821f023e067c64c86cb04d6534470c40178182005c0128029016a00b400283f1099e02ac86b90f920c6023c00880b12172010a002c08d003200141628036800b011c034821d0042007431d80b3000a098c0238121004d0016010801d0066008c36780250052005c2ce808d002200b48038fbf0d22001426582df228602b2002c0b50b0e03cc16f846f08ee3ed40024023809600760238069005a005c1eb801b00460072025c08d003200dc010804700d218ec1ae80b10166021413189368043030411a8017005a009483180b100520084096950c8043012c00d84cf0042030411a802d016a009401480170b3a02f402586d9011a418c34880e5016a00b4009847f015e00fa010c04b004a00a400b859d011a00b40609063008e1a4405884eb00421c7a025c0c1002e00b40129063005216740468011016a02c47da80ab0d22) (q (ReplayFast.packedGroup 4 0x23c16394670601001e000801d011e1a3418080230275000e00e8047011e0b0c1ae8103019a0294180868b1c56058c1454001803a011c00d800f001a026408c811700021a3c27184eb00260acc015818b017e04dc00180670caa01ec055803f01e205ac02b400381b6005c0144001801a02640078047011e13b4474952900d6002c01180010da2065401988e28003003c0008003001218fa000c0030016011c04784ed00d6003408b81190036182400087bd077e122c842804e800301e402395290222007400d808f099e000401e806f021e0b84003907f0021000e03c84ed0036023c0858002801713b400681170232044400e801b0016005481582c50bee418c245816702b2000200ac079001600b4023808f09da54a41d7800d022e046404c800f0222006c17082e90d220e7c43f85890152002415f8105006a0004049913f0db206cc01382a1002a4e043b987d90b563f6a00ac4b70111003600d806d003a011c047800d003200549cd80fd12a61bbca94803311ad006600681330dda006c036801d008e046c81a8053008a2bc434780130566008c01588d7017e017409b80aa801b01e4376801b00da003c00e8047001a046c81a8053008a2bc43478013056640ac011802b017e04dc055912d002e087c034806700720132006c01b00da) (ReplayFast.packedGroup 3 0x182003406b801b01aa000c8518f17000200ec27740038016000c000801d008e006c0068109022a035407180eb01ae3c5c09d84f509de138c2728007003e20e409685eb0d161b3c05f80db210e1904395800500122374054400580360cec3638003003a218431a81071fae150c0d98005096e01fc02491fc801b0004023813b09ea008ca948858801701e40008047003601b400382e910b254a483c80d90042002c0d1806512220ab4043400b80f2001c174801b00da000442c80d3008d001e003800b015a000400e907101ee13ba005c079003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33942 : (runProg 6 (evenMask 217) (s33942,get4 s33942 0) p33942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h52 h56 h64 h76 h84 h86 h90 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33942 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5329 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z6790,Z1823,Z1823⟩,⟨Z2700,Z7398,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),(R Z6880 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),Z7547,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R Z5720 u107 107),Z1393,Z1393⟩,⟨Z2206,Z7038,Z2206,Z2206⟩,⟨Z3353,(R (R Z7744 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1643,Z6633,Z1643,Z1643⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7200 u52 52),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5350 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,Z6810,Z1857,Z1857⟩,⟨Z2748,Z7439,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4299 u26 26) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1182,(R Z5523 u107 107),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z6899 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7590 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4939 u26 26) u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1484,(R Z5807 u107 107),Z1484,Z1484⟩,⟨(R Z2263 u42 42),(R Z7064 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3434,(R Z7778 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z705,(R Z5095 u84 84),Z705,Z705⟩,⟨(R u65 Z1695 65),Z6724,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z7228 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R (R Z5382 u26 26) u90 90) u107 107),Z969,Z969⟩,⟨Z1902,Z6834,Z1902,Z1902⟩,⟨Z2825,(R Z7475 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4376,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),Z5596,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2057,(R Z6928 u108 108),Z2057,Z2057⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7633 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4980,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1559,(R Z6193 u28 28),Z1559,Z1559⟩,⟨(R u62 Z2351 62),Z7099,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3506,(R Z7833 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R Z5136 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z6744 u108 108),Z1744,Z1744⟩,⟨(R Z2607 u122 122),Z7265,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u86 86),(R (R Z5406 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1945 u54 54),Z6858,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7503,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4494,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1368,(R Z5674 u107 107),Z1368,Z1368⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6980 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7695 u28 28) u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,Z5010,Z631,Z631⟩,⟨(R u127 Z1595 127),(R Z6395 u52 52),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),(R Z7165 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3591⟩,⟨⟨Z798,(R Z5176 u84 84),Z798,Z798⟩,⟨Z1773,(R Z6762 u52 52),Z1773,Z1773⟩,⟨Z2645,Z7294,Z2645,Z2645⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5334 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6794,Z1831,Z1831⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7407 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4285 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5475 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6887,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7559 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5728,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2212,(R Z7043 u28 28),Z2212,Z2212⟩,⟨Z3380,(R Z7751 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z681,(R (R (R Z5077 u26 26) u84 84) u90 90),Z681,Z681⟩,⟨(R Z1654 u128 128),(R Z6675 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5356 u26 26) u90 90),Z926,Z926⟩,⟨Z1867,(R Z6814 u108 108),Z1867,Z1867⟩,⟨Z2758,(R Z7448 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4308 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u22 Z1195 22) 56),Z5530,(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R u71 Z2022 71),Z6906,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,(R (R Z4944 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1495 u125 125),Z5821,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2313,(R Z7072 u28 28),Z2313,Z2313⟩,⟨Z3445,(R Z7799 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z5103 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6729 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z7241,Z2570,Z2570⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R (R (R Z5386 u26 26) u90 90) u107 107),Z982,Z982⟩,⟨Z1914,Z6838,Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R Z7483 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4416,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5619 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z6935,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7641 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4991,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1581,(R Z6227 u52 52),Z1581,Z1581⟩,⟨(R u62 Z2364 62),(R Z7118 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3512,(R (R Z7844 u52 52) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R Z5142 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1752 106),Z6749,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2612 u122 122),Z7273,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4256 u26 26) u90 90),Z141,Z141⟩,⟨(R u22 Z1077 22),Z5419,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1953,Z6863,Z1953,Z1953⟩,⟨(R u57 Z2935 57),Z7513,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4508,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,Z5680,Z1373,Z1373⟩,⟨(R u121 Z2128 121),(R Z6993 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7714 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z5024 u107 107),Z644,Z644⟩,⟨Z1606,(R Z6455 u28 28),Z1606,Z1606⟩,⟨Z2459,Z7175,Z2459,Z2459⟩,Z3596⟩,⟨⟨(R Z805 u76 76),(R (R Z5314 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,Z6772,Z1790,Z1790⟩,⟨Z2652,Z7302,Z2652,Z2652⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5340 u26 26) u90 90),Z859,Z859⟩,⟨(R Z1844 u52 52),Z6798,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2719,(R Z7413 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4289 u26 26) u90 90),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1163 71),Z5482,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6891 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7578 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,(R (R (R Z4905 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u12 Z2249 12),(R Z7049 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,(R (R Z7757 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z690,(R (R (R Z5082 u26 26) u84 84) u90 90),Z690,Z690⟩,⟨(R Z1658 u128 128),Z6714,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2518 57),Z7216,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z943,(R (R Z5361 u26 26) u90 90),Z943,Z943⟩,⟨Z1871,(R Z6819 u28 28),Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z7461,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4326,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5560,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2036 56),(R Z6913 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3071,Z7607,Z3071,Z3071⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4948 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),Z6011,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,(R Z7078 u108 108),Z2332,Z2332⟩,⟨Z3456,(R Z7810 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5118 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,Z6734,Z1715,Z1715⟩,⟨Z2589,(R Z7248 u28 28),Z2589,Z2589⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5392 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1922,(R (R Z6844 u28 28) u108 108),Z1922,Z1922⟩,⟨(R u127 Z2865 127),Z7490,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4442,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,Z5627,Z1352,Z1352⟩,⟨(R Z2079 u120 120),(R Z6942 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z7663 u108 108),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨Z1585,Z6307,Z1585,Z1585⟩,⟨Z2402,(R Z7132 u28 28),Z2402,Z2402⟩,Z3528⟩,⟨⟨(R u12 Z771 12),(R (R Z5158 u84 84) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u106 Z1756 106),Z6753,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2633,(R Z7279 u108 108),Z2633,Z2633⟩,Z3762⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4264 u26 26) u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5431,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨Z1962,(R Z6867 u52 52),Z1962,Z1962⟩,⟨(R u57 Z2939 57),(R Z7518 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4548,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1377,Z5685,Z1377,Z1377⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R Z6999 u28 28) u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3328,(R Z7727 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z650,Z5032,Z650,Z650⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6495 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2469,Z7188,Z2469,Z2469⟩,Z3614⟩,⟨⟨(R Z809 u76 76),(R (R Z5319 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,Z6780,Z1814,Z1814⟩,⟨Z2660,(R Z7310 u28 28),Z2660,Z2660⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z877 22),(R (R Z5345 u26 26) u90 90),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1850,(R Z6802 u108 108),Z1850,Z1850⟩,⟨(R Z2741 u54 54),(R Z7430 u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z288,(R (R Z4294 u26 26) u90 90),Z288,Z288⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7584 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4914 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1470 u30 30),(R Z5792 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2259,Z7056,Z2259,Z2259⟩,⟨Z3424,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z701 u110 110),(R Z5088 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1672 1),Z6718,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z7223 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4060 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z5367 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,Z6830,Z1895,Z1895⟩,⟨(R u126 Z2803 126),Z7469,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4342,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z5587,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2046 56),(R Z6922 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7623 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4960,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6041,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7091 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3500,Z7824,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),(R Z5131 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,(R Z6738 u28 28),Z1735,Z1735⟩,⟨Z2598,(R (R Z7253 u28 28) u108 108),Z2598,Z2598⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R (R Z5398 u26 26) u90 90),Z1060,Z1060⟩,⟨Z1926,(R Z6852 u108 108),Z1926,Z1926⟩,⟨(R Z2874 u120 120),Z7495,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4480 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z5657,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R Z6967 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3257 127),(R Z7689 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z625,Z5005,Z625,Z625⟩,⟨Z1590,Z6357,Z1590,Z1590⟩,⟨Z2429,Z7153,Z2429,Z2429⟩,Z3572⟩,⟨⟨Z782,(R Z5166 u84 84),Z782,Z782⟩,⟨Z1765,Z6757,Z1765,Z1765⟩,⟨Z2640,(R Z7287 u108 108),Z2640,Z2640⟩,Z3776⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4272 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),Z5449,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6875,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2943 57),(R Z7526 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4598 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨Z2196,(R Z7023 u108 108),Z2196,Z2196⟩,⟨Z3339,(R (R Z7739 u28 28) u52 52),Z3339,Z3339⟩⟩,⟨⟨Z654,Z5038,Z654,Z654⟩,⟨Z1635,(R Z6549 u28 28),Z1635,Z1635⟩,⟨(R Z2478 u64 64),Z7193,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3618⟩,⟨⟨(R u1 Z817 1),(R (R Z5323 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6785,Z1818,Z1818⟩,⟨Z2664,(R Z7341 u52 52),Z2664,Z2664⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z6791 u52 52),Z1825,Z1825⟩,⟨Z2706,Z7400,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4281 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,⟨(R u57 Z2948 57),(R Z7548 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z5725,Z1427,Z1427⟩,⟨Z2207,Z7039,Z2207,Z2207⟩,⟨Z3372,(R (R Z7746 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1644,Z6635,Z1644,Z1644⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7201,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5352 u26 26) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1860,Z6811,Z1860,Z1860⟩,⟨Z2749,(R Z7440 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4300 u26 26) u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1183 22),Z5524,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7591 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4940 u26 26) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1485,Z5817,Z1485,Z1485⟩,⟨Z2295,Z7068,Z2295,Z2295⟩,⟨Z3437,(R Z7787 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z707 7),(R Z5097 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6725,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z7234 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R (R Z5383 u26 26) u90 90) u107 107),Z971,Z971⟩,⟨Z1903,(R Z6835 u108 108),Z1903,Z1903⟩,⟨(R u56 Z2826 56),Z7476,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4392,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5600,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z6932,Z2058,Z2058⟩,⟨(R (R Z3121 u108 108) u122 122),Z7637,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z559 12),Z4983,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1574,(R Z6195 u28 28),Z1574,Z1574⟩,⟨(R u62 Z2356 62),Z7102,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3508,(R Z7837 u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5139 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1746 106),Z6745,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2608 u122 122),Z7266,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u86 86),(R (R Z5408 u26 26) u90 90),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R Z1948 u54 54),(R Z6859 u108 108),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7508 u108 108),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4498,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R Z5675 u107 107),Z1369,Z1369⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6982 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7705,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z5021 u107 107),Z632,Z632⟩,⟨(R u127 Z1597 127),(R Z6443 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2443 127),(R Z7167 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3593⟩,⟨⟨Z799,(R Z5178 u84 84),Z799,Z799⟩,⟨Z1779,Z6763,Z1779,Z1779⟩,⟨Z2646,Z7295,Z2646,Z2646⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5335 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6795,Z1833,Z1833⟩,⟨(R Z2716 u84 84),Z7408,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4286 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5476 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6888,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7561 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5732,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2213,Z7046,Z2213,Z2213⟩,⟨Z3382,(R (R Z7752 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z683,Z683⟩,⟨(R Z1655 u128 128),(R Z6681 u52 52),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2509 57),Z7210,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R (R Z5357 u26 26) u90 90),Z938,Z938⟩,⟨(R Z1868 u108 108),Z6815,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2761,(R (R Z7449 u28 28) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),Z4316,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z5551 u107 107),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R u71 Z2023 71),Z6909,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7595 u28 28) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4945 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u125 125),Z5824,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2316,Z7074,Z2316,Z2316⟩,⟨Z3446,Z7800,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z5109 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7243,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z6840 u28 28),Z1919,Z1919⟩,⟨(R u127 Z2862 127),(R (R Z7484 u52 52) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z334,Z4422,Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5620 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6938,Z2071,Z2071⟩,⟨(R u62 Z3182 62),(R Z7646 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4993 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1582,Z6245,Z1582,Z1582⟩,⟨(R u62 Z2368 62),Z7121,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3515,(R Z7848 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z758,(R Z5143 u84 84),Z758,Z758⟩,⟨(R u106 Z1753 106),Z6750,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2613,(R Z7274 u108 108),Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4258 u26 26) u90 90),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u22 Z1079 22),Z5420,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1956,Z6864,Z1956,Z1956⟩,⟨(R u57 Z2936 57),Z7515,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4524,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,Z5681,Z1374,Z1374⟩,⟨(R u106 Z2171 106),(R Z6995 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,(R Z7723 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z646,Z5029,Z646,Z646⟩,⟨Z1614,Z6469,Z1614,Z1614⟩,⟨Z2461,(R Z7178 u28 28),Z2461,Z2461⟩,Z3610⟩,⟨⟨(R Z806 u76 76),(R (R Z5315 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,Z6774,Z1794,Z1794⟩,⟨Z2656,(R Z7303 u108 108),Z2656,Z2656⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5341 u26 26) u90 90),Z864,Z864⟩,⟨Z1845,Z6799,Z1845,Z1845⟩,⟨Z2735,Z7418,Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4290 u26 26) u90 90),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5484,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7581,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4908 u84 84),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1461,Z5748,Z1461,Z1461⟩,⟨Z2250,Z7052,Z2250,Z2250⟩,⟨Z3388,(R (R Z7759 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z692,(R (R (R Z5083 u26 26) u84 84) u90 90),Z692,Z692⟩,⟨Z1659,Z6715,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7217 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3939 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R (R Z5364 u26 26) u90 90) u107 107),Z954,Z954⟩,⟨Z1879,Z6824,Z1879,Z1879⟩,⟨(R Z2769 u125 125),Z7463,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4328,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5562,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2038 56),Z6918,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7608 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4950 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1530 126),(R Z6015 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩,⟨Z3458,(R Z7812 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z5119 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z6735,Z1718,Z1718⟩,⟨Z2590,(R Z7250 u28 28),Z2590,Z2590⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5393 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1923,(R Z6845 u28 28),Z1923,Z1923⟩,⟨(R u127 Z2866 127),(R Z7491 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4462,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R Z5654 u107 107),Z1358,Z1358⟩,⟨(R Z2080 u120 120),(R Z6955 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 Z3254 127),(R Z7669 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨(R u127 Z1586 127),Z6331,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2423,(R (R Z7133 u28 28) u108 108),Z2423,Z2423⟩,Z3530⟩,⟨⟨Z773,(R (R Z5160 u84 84) u107 107),Z773,Z773⟩,⟨Z1757,(R Z6754 u28 28),Z1757,Z1757⟩,⟨(R Z2634 u52 52),(R Z7281 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R (R Z4266 u26 26) u90 90),Z164,Z164⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z5443,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨Z1963,Z6869,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7519,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,(R Z4590 u107 107),Z386,Z386⟩,⟨Z1378,Z5687,Z1378,Z1378⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7012 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,(R (R Z7728 u52 52) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z651,Z5034,Z651,Z651⟩,⟨(R (R Z1631 u28 28) u64 64),Z6513,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2472,Z7189,Z2472,Z2472⟩,Z3615⟩,⟨⟨(R Z810 u76 76),(R (R Z5320 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1815 u107 107),Z6782,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2661,(R Z7316 u108 108),Z2661,Z2661⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5346 u26 26) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1851,(R Z6804 u52 52),Z1851,Z1851⟩,⟨(R Z2743 u54 54),(R Z7434 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z291,(R (R Z4296 u26 26) u90 90),Z291,Z291⟩,⟨(R u71 Z1172 71),Z5499,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6896,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z7586 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4919 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5796 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u12 Z2260 12),Z7060,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3425,(R (R Z7765 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z702 u110 110),(R Z5090 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),Z6719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7224,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5368 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6831,Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z7470 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5589 u107 107),Z1235,Z1235⟩,⟨(R u56 Z2047 56),Z6924,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3106,(R Z7625 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z551 12),Z4967,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,Z6057,Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7093 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3501,(R Z7825 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),(R Z5132 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1740 106),Z6740,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2599,(R Z7254 u28 28),Z2599,Z2599⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R Z5399 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1928,Z6853,Z1928,Z1928⟩,⟨(R u56 Z2888 56),Z7496,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4484,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5661,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2095 57),(R Z6969 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7690 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,Z5006,Z626,Z626⟩,⟨Z1591,Z6359,Z1591,Z1591⟩,⟨(R u127 Z2430 127),(R Z7154 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3574⟩,⟨⟨Z787,(R Z5167 u84 84),Z787,Z787⟩,⟨Z1767,Z6759,Z1767,Z1767⟩,⟨Z2642,(R (R Z7288 u52 52) u108 108),Z2642,Z2642⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4277 u26 26) u90 90) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),(R Z6876 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2944 57),(R (R Z7527 u28 28) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4602 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5696,Z1390,Z1390⟩,⟨Z2198,(R Z7027 u108 108),Z2198,Z2198⟩,⟨Z3341,(R Z7741 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z656,Z5040,Z656,Z656⟩,⟨Z1637,(R Z6551 u28 28),Z1637,Z1637⟩,⟨(R Z2479 u64 64),Z7197,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3619⟩,⟨⟨(R u1 Z819 1),(R (R Z5325 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1819,Z6786,Z1819,Z1819⟩,⟨Z2665,(R (R Z7358 u28 28) u108 108),Z2665,Z2665⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3831,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R Z5332 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z6792,Z1827,Z1827⟩,⟨(R Z2713 u120 120),Z7405,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5473 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6885,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7557 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5726,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2209,Z7040,Z2209,Z2209⟩,⟨Z3373,(R Z7749 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z679,(R (R (R Z5075 u26 26) u84 84) u90 90),Z679,Z679⟩,⟨Z1646,Z6653,Z1646,Z1646⟩,⟨(R (R Z2504 u110 110) u128 128),Z7202,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1863,Z6812,Z1863,Z1863⟩,⟨Z2751,(R Z7442 u52 52),Z2751,Z2751⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4305 u26 26) u90 90),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u56 Z1191 56),Z5525,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2019 71),Z6903,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7592 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4941 u26 26) u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,Z5818,Z1487,Z1487⟩,⟨Z2304,Z7069,Z2304,Z2304⟩,⟨Z3441,(R (R Z7792 u52 52) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z5098 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6726,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z7238 u28 28),Z2556,Z2556⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R (R (R Z5384 u26 26) u90 90) u107 107),Z973,Z973⟩,⟨Z1905,Z6836,Z1905,Z1905⟩,⟨(R u56 Z2828 56),(R Z7479 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4396,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5601,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z6933,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7638,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4984,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1579 u63 63),Z6213,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2358 62),(R Z7103 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R (R Z7838 u52 52) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z748 71),(R Z5140 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1749 106),(R Z6746 u52 52),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2610 u122 122),Z7267,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u86 86),(R (R Z5410 u26 26) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1950 u54 54),Z6860,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7510 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4500,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R Z5676 u107 107),Z1370,Z1370⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6988 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3317,(R Z7708 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z5022 u107 107),Z635,Z635⟩,⟨(R u127 Z1598 127),Z6449,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2449 u107 107),(R (R Z7168 u52 52) u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3594⟩,⟨⟨Z800,(R Z5179 u84 84),Z800,Z800⟩,⟨Z1787,Z6764,Z1787,Z1787⟩,⟨Z2647,Z7299,Z2647,Z2647⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z5336 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z6796 u28 28),Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7409 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5479 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6889,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z7562 u52 52) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5733,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2247,Z7047,Z2247,Z2247⟩,⟨Z3384,(R Z7754 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z684,(R (R (R Z5080 u26 26) u84 84) u90 90),Z684,Z684⟩,⟨(R Z1656 u128 128),(R (R Z6695 u52 52) u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),(R Z7211 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z5358 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1869 u108 108),(R Z6816 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R (R Z7451 u28 28) u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),Z4318,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1200 56),(R Z5552 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2030,Z6911,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7596 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4946 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u125 125),Z5839,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2318,Z7075,Z2318,Z2318⟩,⟨Z3447,(R Z7801 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z5111 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6732,Z1706,Z1706⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7244 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5390 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1920,(R Z6841 u28 28),Z1920,Z1920⟩,⟨Z2863,(R Z7485 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z335 7),Z4424,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5625,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2074,Z6939,Z2074,Z2074⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z7648 u28 28) u108 108),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4994,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u127 Z1583 127),(R Z6255 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2370 u42 42),Z7123,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3519,(R (R Z7849 u52 52) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z759 12),(R Z5146 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1754,Z6751,Z1754,Z1754⟩,⟨Z2629,(R Z7276 u52 52),Z2629,Z2629⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4260 u26 26) u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u22 Z1082 22),Z5424,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1957,(R Z6865 u108 108),Z1957,Z1957⟩,⟨(R u57 Z2937 57),Z7516,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4526,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z5682,Z1375,Z1375⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6996 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3326,Z7724,Z3326,Z3326⟩⟩,⟨⟨Z647,Z5030,Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6473,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z7182,Z2463,Z2463⟩,Z3611⟩,⟨⟨(R Z807 u76 76),(R (R Z5316 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1797,(R Z6775 u108 108),Z1797,Z1797⟩,⟨Z2657,Z7308,Z2657,Z2657⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z865 22),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u22 Z865 22),(R u22 Z865 22)⟩,⟨Z1847,Z6800,Z1847,Z1847⟩,⟨Z2738,(R Z7419 u108 108),Z2738,Z2738⟩⟩,⟨⟨Z284,(R (R Z4291 u26 26) u90 90),Z284,Z284⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7582,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4910 u84 84),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨Z1464,(R Z5789 u107 107),Z1464,Z1464⟩,⟨(R u12 Z2251 12),Z7054,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3390,(R (R Z7761 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z695,(R (R (R Z5084 u26 26) u84 84) u90 90),Z695,Z695⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7220,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R Z5365 u26 26) u90 90),Z958,Z958⟩,⟨Z1893,(R Z6825 u108 108),Z1893,Z1893⟩,⟨(R Z2770 u125 125),(R Z7464 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z5566,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u56 Z2042 56),Z6919,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7613,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4955,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1536 126),Z6029,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,Z7084,Z2336,Z2336⟩,⟨Z3469,(R (R Z7813 u52 52) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),(R Z5120 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z6736,Z1724,Z1724⟩,⟨Z2592,(R Z7251 u28 28),Z2592,Z2592⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1032 22),(R (R Z5395 u26 26) u90 90),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1924,(R (R Z6846 u28 28) u52 52),Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z7492,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4472,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,Z5655,Z1359,Z1359⟩,⟨(R Z2081 u120 120),(R Z6957 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 Z3255 127),(R (R Z7683 u52 52) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z620,(R Z5003 u107 107),Z620,Z620⟩,⟨(R u127 Z1588 127),(R Z6333 u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2425 u63 63),(R (R Z7135 u28 28) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3531⟩,⟨⟨Z774,(R (R Z5163 u84 84) u107 107),Z774,Z774⟩,⟨(R u106 Z1758 106),Z6755,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2635 u52 52),(R Z7283 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4268 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R Z5445 u107 107),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z1966,(R Z6870 u108 108),Z1966,Z1966⟩,⟨(R u57 Z2941 57),(R Z7520 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨Z1384,Z5688,Z1384,Z1384⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7017,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3335,(R Z7734 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6515,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z7191,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨Z811,(R (R Z5321 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1816 u107 107),(R Z6783 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2662,(R Z7322 u28 28),Z2662,Z2662⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5347 u26 26) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1854,Z6807,Z1854,Z1854⟩,⟨(R Z2744 u54 54),Z7436,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4297 u26 26) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1174 71),Z5509,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R Z6897 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R (R Z4937 u26 26) u90 90),Z493,Z493⟩,⟨Z1475,(R Z5797 u107 107),Z1475,Z1475⟩,⟨(R u12 Z2261 12),Z7061,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3427,(R (R Z7766 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z703 u110 110),(R Z5091 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),Z6720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7225 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5369 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z6832,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z7472 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5590,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2049 56),Z6925,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7627 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4973,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,Z6059,Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),Z7096,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3503,(R Z7827 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R Z5133 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z6741,Z1741,Z1741⟩,⟨Z2602,(R (R Z7255 u28 28) u52 52),Z2602,Z2602⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R Z5401 u26 26) u90 90),Z1067,Z1067⟩,⟨Z1931,Z6856,Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7497 u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4486,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R Z5672 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2097 57),Z6976,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7692 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,Z5007,Z628,Z628⟩,⟨(R u127 Z1592 127),Z6383,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2435 127),(R Z7159 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3579⟩,⟨⟨Z788,(R Z5168 u84 84),Z788,Z788⟩,⟨Z1768,(R Z6760 u108 108),Z1768,Z1768⟩,⟨Z2643,(R Z7289 u108 108),Z2643,Z2643⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5452,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),(R Z6878 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4614 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5703,Z1391,Z1391⟩,⟨Z2200,(R (R Z7032 u52 52) u108 108),Z2200,Z2200⟩,⟨Z3351,(R Z7742 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z657,Z5042,Z657,Z657⟩,⟨Z1638,(R (R Z6563 u28 28) u52 52),Z1638,Z1638⟩,⟨(R Z2480 u64 64),(R Z7198 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R (R Z5327 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z6788,Z1820,Z1820⟩,⟨Z2694,(R (R Z7360 u28 28) u52 52),Z2694,Z2694⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z5333 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z6793,Z1829,Z1829⟩,⟨(R (R Z2714 u84 84) u120 120),Z7406,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5474 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6886,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7558,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4658,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5727,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2210,Z7041,Z2210,Z2210⟩,⟨Z3375,(R (R Z7750 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z680,(R (R (R Z5076 u26 26) u84 84) u90 90),Z680,Z680⟩,⟨Z1649,(R Z6673 u108 108),Z1649,Z1649⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7203,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5355 u26 26) u90 90),Z917,Z917⟩,⟨(R Z1866 u108 108),Z6813,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2757,(R Z7446 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4306 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u22 Z1193 22),Z5526,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u71 Z2021 71),Z6905,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R (R Z7593 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,Z5819,Z1490,Z1490⟩,⟨Z2310,Z7070,Z2310,Z2310⟩,⟨Z3443,Z7798,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R Z5100 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z6727 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7240,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R (R (R Z5385 u26 26) u90 90) u107 107),Z976,Z976⟩,⟨Z1911,(R Z6837 u52 52),Z1911,Z1911⟩,⟨(R u56 Z2829 56),Z7480,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4408,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5617 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,Z6934,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7639 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4987,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1580,(R Z6219 u108 108),Z1580,Z1580⟩,⟨(R u62 Z2362 62),(R Z7114 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3510,(R Z7843 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z749 71),(R Z5141 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z6748,Z1750,Z1750⟩,⟨(R Z2611 u122 122),(R Z7268 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R (R Z5413 u26 26) u90 90),Z1075,Z1075⟩,⟨Z1951,(R Z6861 u52 52),Z1951,Z1951⟩,⟨(R u57 Z2933 57),(R Z7512 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4506,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z5678 u107 107),Z1372,Z1372⟩,⟨(R u121 Z2126 121),(R Z6990 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩,⟨⟨Z641,(R Z5023 u107 107),Z641,Z641⟩,⟨Z1600,(R Z6453 u28 28),Z1600,Z1600⟩,⟨Z2454,(R Z7169 u108 108),Z2454,Z2454⟩,Z3595⟩,⟨⟨Z804,(R (R Z5313 u26 26) u90 90),Z804,Z804⟩,⟨Z1788,Z6768,Z1788,Z1788⟩,⟨Z2651,Z7300,Z2651,Z2651⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5338 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u52 52),Z6797,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7412,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4288 u26 26) u90 90),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5481,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5734,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z7048,Z2248,Z2248⟩,⟨Z3385,(R (R Z7755 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z689,(R (R (R Z5081 u26 26) u84 84) u90 90),Z689,Z689⟩,⟨(R Z1657 u128 128),Z6713,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2515 57),(R Z7213 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R (R Z5359 u26 26) u90 90),Z942,Z942⟩,⟨(R Z1870 u108 108),Z6818,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2766 u125 125),(R Z7457 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5554 u107 107),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u56 Z2033 56),Z6912,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3059 121),Z7605,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4947 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1498 u125 125),Z5985,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2320,Z7077,Z2320,Z2320⟩,⟨Z3451,(R Z7808 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z5116 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6733,Z1712,Z1712⟩,⟨(R (R Z2586 u52 52) u54 54),Z7245,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4136 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5391 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1921,(R Z6843 u28 28),Z1921,Z1921⟩,⟨Z2864,Z7489,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z336 7),(R Z4434 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5626,Z1341,Z1341⟩,⟨(R Z2077 u120 120),Z6941,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4995,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1584,Z6305,Z1584,Z1584⟩,⟨Z2401,(R Z7124 u108 108),Z2401,Z2401⟩,Z3522⟩,⟨⟨(R u12 Z770 12),(R (R Z5157 u84 84) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1755 106),Z6752,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2632,Z7278,Z2632,Z2632⟩,Z3761⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4262 u26 26) u90 90),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u22 Z1088 22),Z5425,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1960,Z6866,Z1960,Z1960⟩,⟨(R u57 Z2938 57),Z7517,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4528,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,Z5683,Z1376,Z1376⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6997 u28 28) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3327,(R Z7725 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z649,Z5031,Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6493 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z7184 u108 108),Z2467,Z2467⟩,Z3613⟩,⟨⟨Z808,(R (R (R Z5318 u26 26) u90 90) u107 107),Z808,Z808⟩,⟨(R Z1813 u107 107),Z6779,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z7309,Z2658,Z2658⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z871 22),(R (R Z5344 u26 26) u90 90),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1848,Z6801,Z1848,Z1848⟩,⟨(R Z2740 u54 54),(R Z7421 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z286,(R (R Z4292 u26 26) u90 90),Z286,Z286⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7583,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z473 106),(R Z4913 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1469 u30 30),(R Z5791 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u12 Z2252 12),Z7055,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3412,(R (R Z7763 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),Z6717,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7222,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4058 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R (R Z5366 u26 26) u90 90),Z961,Z961⟩,⟨Z1894,(R Z6829 u28 28),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z7465,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5573,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),Z6920,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7614 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4959,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1542 126),Z6031,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7090,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3498,(R Z7823 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),(R Z5121 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u42 42),Z6737,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2593,(R Z7252 u28 28),Z2593,Z2593⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4146 u84 84),Z88,Z88⟩,⟨Z1049,(R (R Z5397 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z7494,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4478 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1362 u28 28),Z5656,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2082 u120 120),(R Z6961 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3256 127),(R Z7688 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z621,Z5004,Z621,Z621⟩,⟨(R u127 Z1589 127),(R Z6335 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2427 u63 63),Z7147,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3534⟩,⟨⟨(R u12 Z777 12),(R Z5165 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1761,Z6756,Z1761,Z1761⟩,⟨(R Z2638 u52 52),Z7284,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4270 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨Z1969,(R Z6874 u108 108),Z1969,Z1969⟩,⟨(R u57 Z2942 57),(R Z7524 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4594 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z5689,Z1388,Z1388⟩,⟨Z2194,(R Z7018 u108 108),Z2194,Z2194⟩,⟨Z3337,(R (R Z7737 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨Z1633,(R Z6517 u108 108),Z1633,Z1633⟩,⟨(R Z2477 u64 64),(R Z7192 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3617⟩,⟨⟨(R u1 Z814 1),(R (R Z5322 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z6784,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,(R Z7333 u28 28),Z2663,Z2663⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5348 u26 26) u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1856,(R Z6808 u28 28),Z1856,Z1856⟩,⟨Z2746,Z7437,Z2746,Z2746⟩⟩,⟨⟨Z295,(R (R Z4298 u26 26) u90 90),Z295,Z295⟩,⟨(R u71 Z1175 71),Z5513,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z7589 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4938 u26 26) u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1478,(R Z5800 u107 107),Z1478,Z1478⟩,⟨(R u12 Z2262 12),Z7063,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3430,(R (R Z7768 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5093 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),Z6723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5371 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z6833,Z1900,Z1900⟩,⟨(R (R Z2821 u86 86) u120 120),Z7474,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1250 57),Z5592,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2052,Z6927,Z2052,Z2052⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7628 u52 52) u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4979,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1558,(R Z6061 u28 28),Z1558,Z1558⟩,⟨(R Z2347 u125 125),(R Z7097 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R (R Z7828 u52 52) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z5134 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1743 106),Z6743,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2605,(R Z7261 u108 108),Z2605,Z2605⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u86 86),(R (R Z5404 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7499 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4490,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),(R Z5673 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2099 57),(R Z6978 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7693 u28 28) u108 108),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z5008,Z629,Z629⟩,⟨(R u127 Z1594 127),(R Z6387 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),(R Z7163 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3589⟩,⟨⟨Z794,(R Z5172 u84 84),Z794,Z794⟩,⟨Z1770,Z6761,Z1770,Z1770⟩,⟨Z2644,Z7293,Z2644,Z2644⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R (R Z6879 u52 52) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z7539,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5717 u107 107),Z1392,Z1392⟩,⟨Z2204,(R Z7033 u108 108),Z2204,Z2204⟩,⟨Z3352,(R Z7743 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z663,Z5043,Z663,Z663⟩,⟨Z1640,(R Z6595 u52 52),Z1640,Z1640⟩,⟨Z2489,Z7199,Z2489,Z2489⟩,Z3632⟩,⟨⟨(R u65 Z840 65),(R (R Z5328 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z6789 u108 108),Z1822,Z1822⟩,⟨Z2695,(R (R Z7393 u52 52) u108 108),Z2695,Z2695⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33942 ok33942)
