import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s24313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109956934729752) (lf 57349) (lf 57349)) (node (lf 94569476931722) (lf 1026937270387376212) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 999880488116797460) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 1400971) (lf 8486403079600620503068) (lf 1400971) (lf 1400971)) (node (lf 169328146415636) (lf 6051198663690790535176) (lf 169328146415636) (lf 169328146415636)) (node (lf 2089183) (lf 1071957877524906022) (lf 2089183) (lf 2089183)) (lf 3490135)) (node (node (lf 83418980732527781374738436) (lf 1116987273641639980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575609) (lf 828759097586614280) (lf 12953575609) (lf 12953575609)) (lf 1941613) (lf 126453166161944)) (node (node (lf 14966579351) (lf 125351037157434) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 7453223273088327909388) (lf 57730333745221) (lf 57730333745221)) (lf 7986667575) (lf 9329000534))) (node (node (node (lf 1335435) (lf 139646433148952) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1035953265735155812) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429617172) (lf 891813891356016662) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3391789)) (node (node (lf 1187975) (lf 1026906484061798428) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 6493929528659879837704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 855785096081817648) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 84023517546408279781031942) (lf 7379562420672666271798) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161633475) (lf 7453340364479616499720) (lf 14161633475) (lf 14161633475)) (lf 16040911055) (lf 819749699509993516)) (node (node (lf 12013854883) (lf 8412616123096857378880) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 6051207677487115059220) (lf 114912455598217) (lf 114912455598217)) (lf 136905573990584) (lf 864776894657298456))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 1103472078591655956) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7969741127546529169444) (lf 1777753) (lf 1777753)) (lf 3473723)) (node (node (lf 5435957261) (lf 9371765739143089799212) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 7453178234893030866952) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099008066820014244) (lf 972886383511928902) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424633)) (node (node (lf 10404224882845128286218) (lf 8486457137089800208438) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 954873085387358340) (lf 909801898499457032) (lf 954873085387358340) (lf 954873085387358340)) (lf 974947) (lf 100064887128118)) (node (node (lf 125355869642884) (lf 9150611986836148224064) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436383245) (lf 7674584206371291693076) (lf 5436383245) (lf 5436383245)) (lf 140204310388959) (lf 1035922479140667416))) (node (node (node (lf 1122313) (lf 1026906483658801180) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 134703462809670) (lf 4362477613) (lf 4362477613)) (node (lf 16711885001) (lf 891802893152731172) (lf 16711885001) (lf 16711885001)) (lf 3342663)) (node (node (lf 5570207763) (lf 7822320301741961707564) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117023) (lf 7010510420318724866056) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108012517094375590) (lf 8191291225207982391364) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408255)) (node (node (lf 846763051944411276) (lf 1026926274868150330) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177416278150) (lf 7231790286609372577804) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1859795) (lf 954873081494143048)) (node (node (lf 7046750217) (lf 8486529204579442917448) (lf 7046750217) (lf 7046750217)) (node (lf 14966989007) (lf 792714905257377812) (lf 14966989007) (lf 14966989007)) (lf 3227913) (lf 116553870163992)))) (node (node (node (node (lf 548883) (lf 1117002666804314136) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 9150621005030519259220) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 6272631657866327261206) (lf 14295916691) (lf 14295916691)) (lf 3490073)) (node (node (lf 1946296333) (lf 954848888681562140) (lf 1946296333) (lf 1946296333)) (node (lf 11437512784544503578662) (lf 7010429355525432049672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587295) (lf 7453376409769309945894) (lf 17114587295) (lf 17114587295)) (lf 3211615)) (node (node (lf 954848892909928580) (lf 9150611975841031946284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559217) (lf 792708308187611144) (lf 12953559217) (lf 12953559217)) (lf 893029) (lf 139647037456408)) (node (node (lf 1286289) (lf 139646433148986) (lf 1286289) (lf 1286289)) (node (lf 48933703852041) (lf 828755799320117260) (lf 48933703852041) (lf 48933703852041)) (lf 17114783975) (lf 1035953267949748324))) (node (node (node (lf 1597603) (lf 1144039658134208536) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 1144039658134257764) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098997070630109332) (lf 8191210135125922136086) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3391797)) (node (node (lf 1302667) (lf 9371981903129110954012) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 7453160220494521352200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 7969876242132420296752) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 100065692762246) (lf 8486367065097252634678) (lf 100065692762246) (lf 100065692762246)) (node (lf 6778593349) (lf 7453367386077380771848) (lf 6778593349) (lf 6778593349)) (lf 140203773452495) (lf 954857688331354156)) (node (node (lf 1351717) (lf 954868679890862144) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 828744804740546580) (lf 936859236700815496) (lf 936859236700815496)) (lf 893021) (lf 1026906483658555416))) (node (node (node (lf 11074183301) (lf 7379517370382741323804) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 134702523793446) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 7969759141945038684196) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 9731940489) (lf 1026915279751823404) (lf 9731940489) (lf 9731940489)) (node (lf 105565801250972) (lf 6272631650169745866760) (lf 105565801250972) (lf 105565801250972)) (node (lf 57731273252903) (lf 972891881070067792) (lf 57731273252903) (lf 57731273252903)) (lf 3539321)) (node (node (lf 711654513434574986) (lf 1026920777310191670) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276696404100) (lf 8191327221019652587528) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1007667) (lf 109960491499578)) (node (node (lf 127005875298467) (lf 9372062987713613070400) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285802430476) (lf 828753600833699860) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 140204243140798) (lf 100059450884120))) (node (node (node (lf 79174032212100) (lf 1144000075715264540) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879686289) (lf 5682227753418909384712) (lf 11879686289) (lf 11879686289)) (node (lf 14899888330) (lf 828759099599880230) (lf 14899888330) (lf 14899888330)) (lf 3195211)) (node (node (lf 12013707411) (lf 900814490588217388) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 7674593206973476683784) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274597) (lf 8781560015069509140550) (lf 7047274597) (lf 7047274597)) (lf 85771235328024)) (node (node (lf 6375596059) (lf 109956934729786) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 7969660049559096819724) (lf 48933166964805) (lf 48933166964805)) (lf 2040053) (lf 1026930675532202056)) (node (node (lf 7046832137) (lf 1035937872572366920) (lf 7046832137) (lf 7046832137)) (node (lf 16040714443) (lf 972878684514615316) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 7114014744)))) (node (node (node (node (lf 1204357) (lf 1035944469373550616) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 9372062998708729348180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972369429) (lf 7231871356900223533078) (lf 48933972369429) (lf 48933972369429)) (lf 3440925)) (node (node (lf 6346382602072256233604) (lf 9150539909450900865052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 7674512142180183867400) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777873) (lf 8781559997477323096102) (lf 1777873) (lf 1777873)) (lf 3514795)) (node (node (lf 116558702747780) (lf 1116987273641803820) (lf 116558702747780) (lf 116558702747780)) (node (lf 5570601027) (lf 909828288926007304) (lf 5570601027) (lf 5570601027)) (lf 1941677) (lf 85771235573788)) (node (node (lf 1335331) (lf 1144039658134208570) (lf 1335331) (lf 1335331)) (node (lf 99135754527523827993837576) (lf 7969786150348663422988) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1693419988264484952) (lf 1117019160754192486))) (node (node (node (lf 4630585349) (lf 139646433312792) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1144050653250650218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 972859989864153110) (lf 52232775721031) (lf 52232775721031)) (lf 3522869)) (node (node (lf 1433735) (lf 819749694074175532) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 675614717875765256) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134550210374361710628) (lf 909831590682116158) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309935)) (node (node (lf 48929945346069) (lf 900819986804178998) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853827) (lf 882780300735184904) (lf 117111478853827) (lf 117111478853827)) (lf 16040730801) (lf 1116987274916986924)) (node (node (lf 827429) (lf 9150539929242110165056) (lf 827429) (lf 827429)) (node (lf 12175328513094792527882) (lf 675621314945531924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941693) (lf 1144000075715018776))) (node (node (node (lf 73735) (lf 8486322014807327686684) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 134704134553680) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 7453277329477995986980) (lf 48933972287513) (lf 48933972287513)) (lf 3522881)) (node (node (lf 1187977) (lf 1144008871808286764) (lf 1187977) (lf 1187977)) (node (lf 69823350956087) (lf 7305649318299359805448) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 1071978769453793374) (lf 131407143526599) (lf 131407143526599)) (lf 3391869)) (node (node (lf 1279072873654468620) (lf 1144014369366655030) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 98531217785703672605851654) (lf 5534689831825006821388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13651140118577370775602) (lf 126453166161978)) (node (node (lf 1035927981061849222) (lf 954873079279550536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7969741118750436147220) (lf 7449747535) (lf 7449747535)) (lf 3260675) (lf 100061329932312))) (node (node (node (lf 109960827576452) (lf 8412580074508629049372) (lf 109960827576452) (lf 109960827576452)) (node (lf 450611) (lf 6493884492663606050824) (lf 450611) (lf 450611)) (node (lf 122059885199514) (lf 855785095410728998) (lf 122059885199514) (lf 122059885199514)) (lf 3457357)) (node (node (lf 14161207443) (lf 8412670155297269645356) (lf 14161207443) (lf 14161207443)) (node (lf 1144019320927797406) (lf 8781397851398063046664) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8121032805) (lf 8191327255104513048646) (lf 8121032805) (lf 8121032805)) (lf 9328607256)) (node (node (lf 1302683) (lf 1117002666804314170) (lf 1302683) (lf 1302683)) (node (lf 57729796874311) (lf 6051207673089068548108) (lf 57729796874311) (lf 57729796874311)) (lf 8121147495) (lf 116557561380948)) (node (node (lf 58826892337187) (lf 1144024264971468872) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 7674728321559367811092) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 954868679756480536)))) (node (node (node (node (lf 1204359) (lf 125351037157400) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 126450951569494) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544200349672429731908) (lf 6494019608349008805910) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3457321)) (node (node (lf 774704907278172292) (lf 85769021210652) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 5682272789415183171592) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 855785095679164458) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 47830836387863) (lf 900819985864540214) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161584323) (lf 101164197412872) (lf 14161584323) (lf 14161584323)) (lf 13503516619794991923246) (lf 85771235967004)) (node (node (lf 11476967587) (lf 139646433312826) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 101164465848332) (lf 119311039013063) (lf 119311039013063)) (lf 136905775325369) (lf 1144050654123114616))) (node (node (node (lf 4630814725) (lf 7822194192156302082076) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1103500665089097736) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 8191210137324945391642) (lf 65426780905495) (lf 65426780905495)) (lf 3522871)) (node (node (lf 1695919) (lf 819749695953223724) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 6272586614173472079880) (lf 16644571321) (lf 16644571321)) (node (lf 1099008066820260036) (lf 891820490707484740) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391859)) (node (node (lf 1261056275853246472) (lf 9150485880549023481910) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111478853765) (lf 8191246156226359771144) (lf 117111478853765) (lf 117111478853765)) (lf 130857723101360) (lf 954863185621057590)) (node (node (lf 94569074278532) (lf 105560230510656) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241738821) (lf 828752501322055700) (lf 6241738821) (lf 6241738821)) (lf 14093884496544902529118) (lf 900814488306286616))) (node (node (node (lf 1122439) (lf 864776894657544220) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 1103490773510832196) (lf 16040452263) (lf 16040452263)) (node (lf 103972048106303450790821912) (lf 855785095276511268) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211591)) (node (node (lf 1712273) (lf 8412580083304722071596) (lf 1712273) (lf 1712273)) (node (lf 96114251522628260181950494) (lf 738665112659066888) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 7969885260326791331908) (lf 131407143297191) (lf 131407143297191)) (lf 3506557)) (node (node (lf 103914386186389) (lf 9150620988537844842550) (lf 103914386186389) (lf 103914386186389)) (node (lf 127007486189767) (lf 6272559594774731063308) (lf 127007486189767) (lf 127007486189767)) (lf 2007219) (lf 1026926277485690944)) (node (node (lf 2617548809) (lf 1035937872303800392) (lf 2617548809) (lf 2617548809)) (node (lf 7449731143) (lf 828759098391920660) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 1116992771199516696))) (node (node (node (lf 352267) (lf 9371810766343270563868) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 7453115184498247565320) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 1946361877) (lf 9371900847131911159852) (lf 1946361877) (lf 1946361877)) (node (lf 21475369008) (lf 7231889363602151653384) (lf 21475369008) (lf 21475369008)) (node (lf 61030076604459) (lf 972891875701358672) (lf 61030076604459) (lf 61030076604459)) (lf 116557561364504)) (node (node (lf 10671579287) (lf 1035944469373550650) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 828744804203675660) (lf 57729259986953) (lf 57729259986953)) (lf 8523800663) (lf 1144030862913814612)) (node (node (lf 90067113590792198824411146) (lf 116555346788436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 8191246162823429537812) (lf 1712335) (lf 1712335)) (lf 3277077) (lf 105560230330392))))) (node (node (node (node (node (lf 155653) (lf 1026930672914726936) (lf 155653) (lf 155653)) (node (lf 95668988559498) (lf 9150611997831264501844) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839167571) (lf 7010456384819777716246) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 1663115) (lf 900805694495195164) (lf 1663115) (lf 1663115)) (node (lf 20669825044) (lf 6124985639985762959368) (lf 20669825044) (lf 20669825044)) (node (lf 1826975) (lf 7305793449980110340134) (lf 1826975) (lf 1826975)) (lf 3178841)) (node (node (lf 117108525670547) (lf 1144008871808516140) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575601) (lf 7010555456314998652936) (lf 12953575601) (lf 12953575601)) (lf 7315742821) (lf 9329000472)) (node (node (lf 14966841503) (lf 126450683002938) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 7969732107153134878732) (lf 48933166948361) (lf 48933166948361)) (lf 17114800375) (lf 136348502523990))) (node (node (node (lf 1597579) (lf 1035953265466703896) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 9150621013826612281444) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 936849887629803542) (lf 117112149942421) (lf 117112149942421)) (lf 3440941)) (node (node (lf 1302673) (lf 9150611967044938924060) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 828744803935240200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 101166881767472) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 100615985488019) (lf 7822284278442500816950) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235375299) (lf 855758702970912776) (lf 15235375299) (lf 15235375299)) (lf 16040911023) (lf 94567328596012)) (node (node (lf 15235080355) (lf 8486403099391829803072) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 6124994653782087483412) (lf 119310502109321) (lf 119310502109321)) (lf 1040507) (lf 900805692213133336))) (node (node (node (lf 10000375941) (lf 9371720694350722990108) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 134702523645972) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603593) (lf 747687705076613156) (lf 48934106603593) (lf 48934106603593)) (lf 3522875)) (node (node (lf 3288473609) (lf 900814488306401324) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 7674539163777948139528) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 999907981276201030) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 10404224882845061103626) (lf 954863183674900534) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026930679425286276) (lf 7969930263337716285448) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 974931) (lf 1116992772475125814)) (node (node (lf 1368103) (lf 9371972915721065496640) (lf 1368103) (lf 1368103)) (node (lf 6241787917) (lf 7969732111551181389844) (lf 6241787917) (lf 6241787917)) (lf 140203773386943) (lf 94565113888792))) (node (node (node (lf 1677860873) (lf 1035913683047759900) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 134704670769240) (lf 11879702701) (lf 11879702701)) (node (lf 136354006204616) (lf 7674755351953225105444) (lf 136354006204616) (lf 136354006204616)) (lf 3408201)) (node (node (lf 1812127763) (lf 900814489246040108) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 7231871349203642138632) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108016365720617126) (lf 936856481612562500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441023)) (node (node (lf 1302559) (lf 105560230330426) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 7305577262904345001996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859763) (lf 109960223178824)) (node (node (lf 3288637449) (lf 1026930673317609544) (lf 3288637449) (lf 3288637449)) (node (lf 16040730831) (lf 882806691967041556) (lf 16040730831) (lf 16040730831)) (lf 3260681) (lf 5771837464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144024264971190296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 9371981933915436531796) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 6493992586751244533782) (lf 1728707) (lf 1728707)) (lf 3162395)) (node (node (lf 1946263557) (lf 8412670146501176623132) (lf 1946263557) (lf 1946263557)) (node (lf 11437512784544503578646) (lf 7231790284410349322248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054545) (lf 7674737338654227218470) (lf 14967054545) (lf 14967054545)) (lf 3244383)) (node (node (lf 116558702747794) (lf 9371972904725949218860) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526449) (lf 855785093397463048) (lf 12953526449) (lf 12953526449)) (lf 7315693613) (lf 139647305891864)) (node (node (lf 1581213) (lf 1035953265466703930) (lf 1581213) (lf 1581213)) (node (lf 57729796874249) (lf 7453250294686092181516) (lf 57729796874249) (lf 57729796874249)) (lf 17114783927) (lf 1117018061242564708))) (node (node (node (lf 7158066364012550996100) (lf 1117019159478976536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9372063007504822370404) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 7969903249436533407766) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3424565)) (node (node (lf 1433739) (lf 1116978477548781596) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 7674521149379438624776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 7969885249331675054128) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 100066162565254) (lf 864791191127326774) (lf 100066162565254) (lf 100066162565254)) (node (lf 55531042054213) (lf 7674728314962298044424) (lf 55531042054213) (lf 55531042054213)) (lf 1144045712428351662) (lf 94567328825388)) (node (node (lf 6778298403) (lf 8412670166292385923136) (lf 6778298403) (lf 6778298403)) (node (lf 972891882211819656) (lf 7010438369321756573716) (lf 972891882211819656) (lf 972891882211819656)) (lf 208915397443676) (lf 1035913683047514136))) (node (node (node (lf 13221666949) (lf 7822239228152575868956) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 134703329247300) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 828759099465662500) (lf 48934106505241) (lf 48934106505241)) (lf 3375425)) (node (node (lf 1187981) (lf 1035922479140782124) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 6493992579054663139336) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 999913478834339920) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 1286173) (lf 1035927976699150390) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 972852293282758664) (lf 1630279) (lf 1630279)) (lf 811091) (lf 116557561364538)) (node (node (lf 127005875364007) (lf 954873077937373256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 7010510426915794632724) (lf 1695823) (lf 1695823)) (lf 140203706269886) (lf 864791188308672536))) (node (node (node (lf 900799099506311300) (lf 7379562406379015110684) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460881) (lf 6051162634893771505672) (lf 12953460881) (lf 12953460881)) (node (lf 14899888282) (lf 7305703377987562766374) (lf 14899888282) (lf 14899888282)) (lf 3260747)) (node (node (lf 14161191059) (lf 9150485875051465343020) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 7969741112153366380552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8121032807) (lf 7969930297422576746566) (lf 8121032807) (lf 8121032807)) (lf 94567328481304)) (node (node (lf 4228112407) (lf 1026930672914726970) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 8191020978444014092300) (lf 57729259987013) (lf 57729259987013)) (lf 2007269) (lf 1117002667811340360)) (node (node (lf 1333122666856742920) (lf 9150620998433449492552) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14966972615) (lf 999900282278887444) (lf 14966972615) (lf 14966972615)) (lf 3211535) (lf 136347495383064)))) (node (node (node (node (lf 1335429) (lf 116555346771992) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 1035953265466703958) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995624981) (lf 7674593214670058078230) (lf 51132995624981) (lf 51132995624981)) (lf 3490077)) (node (node (lf 702640716170477700) (lf 9371900838335818137628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015777091751) (lf 7969660047360073564168) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899937488) (lf 7969930279830390702118) (lf 14899937488) (lf 14899937488)) (lf 3375461)) (node (node (lf 1237015) (lf 1144008871808679980) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 936849886690279432) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 900805696709787676)) (node (node (lf 2885984291) (lf 126450951569466) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 855785093665898508) (lf 114912455614661) (lf 114912455614661)) (lf 206716307161192) (lf 1144040758518464614))) (node (node (node (lf 1409392645) (lf 1144050653250650136) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 134702523547656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 6493992588950267789338) (lf 52232775720983) (lf 52232775720983)) (lf 3359031)) (node (node (lf 1695879) (lf 7084369473998944649260) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 8781325793804024987656) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134568224772871192612) (lf 936853188446388286) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3342703)) (node (node (lf 48929945346057) (lf 8412616117599299239990) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907571876035) (lf 7453376393276635529224) (lf 125907571876035) (lf 125907571876035)) (lf 15906513073) (lf 1144008872681259052)) (node (node (lf 6778363941) (lf 9371900858127027437632) (lf 6778363941) (lf 6778363941)) (node (lf 113263322349706) (lf 6125057704176870785044) (lf 113263322349706) (lf 113263322349706)) (lf 16376496316) (lf 819749693805658136))) (node (node (node (lf 188423) (lf 819740901202378780) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 134704671424600) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 7674638258362913259556) (lf 66526426865689) (lf 66526426865689)) (lf 3547567)) (node (node (lf 11879456905) (lf 7379562415175108132908) (lf 11879456905) (lf 11879456905)) (node (lf 34638576148527) (lf 7453223270889304653832) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143526567) (lf 130854232637544) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 10537361557) (lf 8486529194683838267446) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821732469624815622) (lf 5682263784414951669772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023669) (lf 9329000506)) (node (node (lf 1035927981531652230) (lf 9150539933640156676168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 747678908983590932) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 1026920777309929496))) (node (node (node (lf 1138699) (lf 8486367050803601473564) (lf 1138699) (lf 1138699)) (node (lf 483379) (lf 828739306377019400) (lf 483379) (lf 483379)) (node (lf 761941) (lf 882806693175001126) (lf 761941) (lf 761941)) (lf 3342673)) (node (node (lf 12013756563) (lf 8486457131592242069548) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 6494019600652427411464) (lf 1581121) (lf 1581121)) (node (lf 7047258185) (lf 972886378143219782) (lf 7047258185) (lf 7047258185)) (lf 109960223064088)) (node (node (lf 1302679) (lf 1144024264971190330) (lf 1302679) (lf 1302679)) (node (lf 44535120453641) (lf 6124994649384040972300) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 1035944471588290644)) (node (node (lf 58827831877675) (lf 9372062992111659581512) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 882786897804951572) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326223) (lf 105558888153112)))) (node (node (node (node (lf 1335431) (lf 126450683002904) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1117019159478976598) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429731860) (lf 828755799991205910) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3195179)) (node (node (lf 647199) (lf 1116978477548617756) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 6051207670890045292552) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181492323) (lf 1071957877793341482) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 47832447000599) (lf 954863182198292534) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624729795) (lf 1071957875511640072) (lf 13624729795) (lf 13624729795)) (lf 13503584176538181550126) (lf 1116978478555529244)) (node (node (lf 12013838499) (lf 1144050653250650170) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 1071957875780075532) (lf 114912455614601) (lf 114912455614601)) (lf 136905708437720) (lf 774704900767711256))) (node (node (node (lf 9463472261) (lf 774704903586414620) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1103463281961631756) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 6494001601647080685604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359035)) (node (node (lf 7600842271574581133446) (lf 8412535047308448284716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 6493947543058389352456) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260004) (lf 936856486981271620) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3252619)) (node (node (lf 1269787) (lf 9371846809433940754486) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 891787499989942280) (lf 125907571875973) (lf 125907571875973)) (lf 15973613744) (lf 954863185889493046)) (node (node (lf 125355869642914) (lf 1116998268757917760) (lf 125355869642914) (lf 125355869642914)) (node (lf 5033730061) (lf 7010501419716539875348) (lf 5033730061) (lf 5033730061)) (lf 14093884496544902529086) (lf 954857684640038936))) (node (node (node (lf 1237127) (lf 900805692213379100) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 1103500669115629636) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 101166076461092) (lf 14564368585) (lf 14564368585)) (lf 3227975)) (node (node (lf 14027202705) (lf 8486367059599694495788) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 6272640657369000624136) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846534) (lf 8191246189211708604484) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539325)) (node (node (lf 10537312397) (lf 9372062982216054931510) (lf 10537312397) (lf 10537312397)) (node (lf 927851487757353094) (lf 6493920523659648335884) (lf 927851487757353094) (lf 927851487757353094)) (lf 2023651) (lf 1035933476740448320)) (node (node (lf 7046750245) (lf 109958277021768) (lf 7046750245) (lf 7046750245)) (node (lf 7449862223) (lf 7010555462912068419604) (lf 7449862223) (lf 7449862223)) (lf 3383707) (lf 1144014369366392856))) (node (node (node (lf 614411) (lf 7822320292945868685340) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 8190984947447971807240) (lf 12282388627) (lf 12282388627)) (node (lf 1576312102153994270) (lf 972878685722574886) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490133)) (node (node (lf 46731190542357) (lf 1026915279752052780) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691421873) (lf 7305676339897124077576) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261609034) (lf 999917871512141912) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9060401176)) (node (node (lf 12819095707) (lf 116555346772026) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 7969669056758351577100) (lf 48933703852101) (lf 48933703852101)) (lf 8523800631) (lf 125353654517846)) (node (node (lf 90068884478223274941366282) (lf 1117009263874195540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712329) (lf 891794097059708948) (lf 1712329) (lf 1712329)) (lf 3162391) (lf 1116998268757737496))))) (node (node (node (node (node (lf 548869) (lf 1035937872303685656) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 9371972926716181774420) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 8191048005539336503318) (lf 1745107) (lf 1745107)) (lf 3408153)) (node (node (lf 1155085) (lf 9150485866255372320796) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 6493920521460625080328) (lf 1499191) (lf 1499191)) (node (lf 17114587343) (lf 7674728331454972461094) (lf 17114587343) (lf 17114587343)) (lf 3277145)) (node (node (lf 117108525670533) (lf 8486529189186280128556) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 7305703361494888349704) (lf 106115557171377) (lf 106115557171377)) (lf 893035) (lf 136348502523928)) (node (node (lf 1302685) (lf 7114244154) (lf 1302685) (lf 1302685)) (node (lf 57729259970569) (lf 738667311682322444) (lf 57729259970569) (lf 57729259970569)) (lf 16712130791) (lf 136348770959446))) (node (node (node (lf 1335443) (lf 125351439925272) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 9371981942711529554020) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 972878684648833046) (lf 119311307415701) (lf 119311307415701)) (lf 3457325)) (node (node (lf 1433745) (lf 9371972895929856196636) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 7231799291609604079624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 1071957878195994672) (lf 15504007331) (lf 15504007331)) (lf 3309929)) (node (node (lf 819742003734659206) (lf 864791189785149494) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 8781505937789120135176) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 900814492534374444)) (node (node (lf 15235113123) (lf 9150485886046581620800) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 6272568606372032331796) (lf 119311039013001) (lf 119311039013001)) (lf 1007723) (lf 954848888546885656))) (node (node (node (lf 11074117765) (lf 819740897981153308) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 134702523662358) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 6494019616045590200356) (lf 66526426882133) (lf 66526426882133)) (lf 3211583)) (node (node (lf 5435957257) (lf 954857684640153644) (lf 5435957257) (lf 5435957257)) (node (lf 12953559197) (lf 8191047997842755108872) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616135) (lf 108864000032838) (lf 61029942616135) (lf 61029942616135)) (lf 3473785)) (node (node (lf 10537361555) (lf 9150539923744552026166) (lf 10537361555) (lf 10537361555)) (node (lf 8412670170696942895236) (lf 8191291192222633558024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974899) (lf 1144014370239397942)) (node (node (lf 6912663591) (lf 9150620994035402981440) (lf 6912663591) (lf 6912663591)) (node (lf 6241689613) (lf 738671709728833556) (lf 6241689613) (lf 6241689613)) (lf 140204243271902) (lf 1116987273641295896))) (node (node (node (lf 4899151881) (lf 85769020981276) (lf 4899151881) (lf 4899151881)) (node (lf 12953460911) (lf 5460866824533992112136) (lf 12953460911) (lf 12953460911)) (node (lf 14967005387) (lf 972867686445547556) (lf 14967005387) (lf 14967005387)) (lf 3457353)) (node (node (lf 10134659219) (lf 8412616112101741101100) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 7305658325498614562824) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500755045) (lf 972885278631592004) (lf 66527500755045) (lf 66527500755045)) (lf 3539327)) (node (node (lf 2080595991) (lf 1116998268757737530) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 7453151215494289850380) (lf 1646665) (lf 1646665)) (lf 1728691) (lf 109960491614280)) (node (node (lf 7046832165) (lf 9150611991234194735176) (lf 7046832165) (lf 7046832165)) (node (lf 13893198023) (lf 891813891221798932) (lf 13893198023) (lf 13893198023)) (lf 3326217) (lf 125351036928024)))) (node (node (node (node (lf 1106053) (lf 116554004594712) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1117009263874359380) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 828752501456273430) (lf 1728659) (lf 1728659)) (lf 3195163)) (node (node (lf 3020136461) (lf 8486457122796149047324) (lf 3020136461) (lf 3020136461)) (node (lf 11437512780695877238806) (lf 7305577260705321746440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827033) (lf 7969885243834116915238) (lf 1827033) (lf 1827033)) (lf 3277151)) (node (node (lf 116558232961156) (lf 9150620983040286703660) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 882806691161735176) (lf 869299194305118384) (lf 869299194305118384)) (lf 892973) (lf 774704907143184412)) (node (node (lf 1581201) (lf 125351439925306) (lf 1581201) (lf 1581201)) (node (lf 57730333745161) (lf 7674611223571009454092) (lf 57730333745161) (lf 57730333745161)) (lf 16577781943) (lf 1144039659006836836))) (node (node (node (lf 872488965) (lf 1144040757645852696) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1117019159479009382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098995421161226388) (lf 7969930271034297679894) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473717)) (node (node (lf 1695883) (lf 1144000075715657756) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 7969669054559328321544) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134568226422340206660) (lf 891809490222497840) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457387)) (node (node (lf 819742003734659206) (lf 9150449851752004452406) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6778691653) (lf 7969876220142187741192) (lf 6778691653) (lf 6778691653)) (lf 16040960209) (lf 1035922481624170540)) (node (node (lf 368677) (lf 8486457142587358347328) (lf 368677) (lf 368677)) (node (lf 972891882211803272) (lf 7305586274501646270484) (lf 972891882211803272) (lf 972891882211803272)) (lf 2007277) (lf 85769020735512))) (node (node (node (lf 13221798021) (lf 819740899860201500) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 134703463465030) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 7010555471708161441828) (lf 66526426882073) (lf 66526426882073)) (lf 3408193)) (node (node (lf 11879456909) (lf 94565114003500) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244535) (lf 828752500516749320) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 114361558171728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 15944730714125) (lf 100062672371766) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 999873891047030792) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 9328836666)) (node (node (lf 819750800901554310) (lf 8412670170690432434248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 7231871355800711905300) (lf 5436465223) (lf 5436465223)) (lf 1148553160883421374) (lf 900819985864507416))) (node (node (node (lf 900799099506311300) (lf 7822284264148849655836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 6124949611188743929864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899822746) (lf 7969786164642314584102) (lf 14899822746) (lf 14899822746)) (lf 3293515)) (node (node (lf 10403111059) (lf 9371846803936382615596) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 8191102041038283653128) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047274569) (lf 8191291226307494019142) (lf 7047274569) (lf 7047274569)) (lf 100064618266648)) (node (node (lf 6375596055) (lf 1035937872303685690) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 666609717644263436) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 1117002668079775816)) (node (node (lf 1333122667527831560) (lf 9371981927318366765128) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 16040714439) (lf 101165002719252) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 139646432919576)))) (node (node (node (node (lf 1597573) (lf 1117009263874179096) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786243596) (lf 125351439925334) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133264076821) (lf 7969741119849947774998) (lf 51133264076821) (lf 51133264076821)) (lf 3227943)) (node (node (lf 774698310208405636) (lf 1026906483659030556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 8191020976244990836744) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 972868785957175334) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 30238247673875) (lf 9372062976718496792620) (lf 30238247673875) (lf 30238247673875)) (node (lf 13356277955) (lf 972878683709308936) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 954848892238331932)) (node (node (lf 2886000675) (lf 1117019159478976570) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 891813890684928012) (lf 119310502125765) (lf 119310502125765)) (lf 206716307161176) (lf 136348770959466))) (node (node (node (lf 2483200005) (lf 6715389547731715719196) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1103489669972656136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 828753601236353050) (lf 48934106488855) (lf 48934106488855)) (lf 3408183)) (node (node (lf 1433759) (lf 7379517379178834346028) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 6051225685288554807304) (lf 16644513974) (lf 16644513974)) (node (lf 13134568226422339960868) (lf 104465953521726) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3482023)) (node (node (lf 48929945329673) (lf 8486403093894271664182) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 7674737322161552801800) (lf 125908377182403) (lf 125908377182403)) (lf 15973843152) (lf 100064886734902)) (node (node (lf 125905692565667) (lf 1026926274868330560) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436432453) (lf 6272631656766815633428) (lf 5436432453) (lf 5436432453)) (lf 2089087) (lf 94561892663320))) (node (node (node (lf 319495) (lf 9150404801462079504412) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 134705074077790) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 7969786163542802956324) (lf 66526426767385) (lf 66526426767385)) (lf 3195205)) (node (node (lf 14026940553) (lf 7822284272944942678060) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705591) (lf 7969732104954111623176) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941383) (lf 7453367415764194721854) (lf 135805726941383) (lf 135805726941383)) (lf 3441021)) (node (node (lf 10537361549) (lf 1026920777712959542) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768226848774) (lf 6051198665889813790732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007267) (lf 136348770959418)) (node (node (lf 8486322024707295297670) (lf 9371900862525073948744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 6494019607249497178132) (lf 6375989323) (lf 6375989323)) (lf 3449251) (lf 1035927976698888216))) (node (node (node (lf 106507) (lf 864776897476165660) (lf 106507) (lf 106507)) (node (lf 417827) (lf 7010393326728413020168) (lf 417827) (lf 417827)) (node (lf 6241820701) (lf 891813892429758502) (lf 6241820701) (lf 6241820701)) (lf 3375445)) (node (node (lf 14161240211) (lf 954857686116761644) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 828755799051681800) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032777) (lf 999907975907491910) (lf 8121032777) (lf 8121032777)) (lf 109960491499544)) (node (node (lf 1564831) (lf 116554004594746) (lf 1564831) (lf 1564831)) (node (lf 57730333745223) (lf 6272568601973985820684) (lf 57730333745223) (lf 57730333745223)) (lf 8121147447) (lf 116557561544788)) (node (node (lf 58827831894059) (lf 1026937269984608340) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448521) (lf 7674737328758622568468) (lf 14027448521) (lf 14027448521)) (lf 3178773) (lf 1026926274868150296)))) (node (node (node (node (lf 1597575) (lf 7114244120) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 1144040757645852758) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544182333624451366932) (lf 828759098526138390) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3309867)) (node (node (lf 81605370723245044590002182) (lf 1144000075715493916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 6124994647185017716744) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 7674701312056231444522) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 84022336846697872777953286) (lf 1026920777309962294) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 7231979435594699227144) (lf 14161600707) (lf 14161600707)) (lf 110621361574202983892762670) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 7822320312737077985344) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 936825695286984716) (lf 119310502125705) (lf 119310502125705)) (lf 136905708437688) (lf 819740897712504856))) (node (node (node (lf 10000343173) (lf 8412490002516081475612) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 738667312957390860) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 828753601907441700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803)) (node (node (lf 1140957193) (lf 8486322023603420708908) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 828747002958528520) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099004218327990436) (lf 107764488405060) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375481)) (node (node (lf 85231410240267290920763402) (lf 954863182332723254) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 8781541966586139164680) (lf 125908377182341) (lf 125908377182341)) (lf 15839396016) (lf 100064886964278)) (node (node (lf 125355399856260) (lf 8486529200181396406336) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241738765) (lf 7231862348601457147924) (lf 6241738765) (lf 6241738765)) (lf 14093884496544902398014) (lf 94563771711512))) (node (node (node (lf 1368199) (lf 954848888547131420) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 134703328591940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711885013) (lf 1071957877390688292) (lf 16711885013) (lf 16711885013)) (lf 3260743)) (node (node (lf 1543675923) (lf 864785693569187884) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117047) (lf 6494001586253917896712) (lf 140200686117047) (lf 140200686117047)) (node (lf 1108016365720846502) (lf 891820485338775620) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359103)) (node (node (lf 12684861589) (lf 900825483422728250) (lf 12684861589) (lf 12684861589)) (node (lf 8486430125394151096454) (lf 828743704692031500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023635) (lf 1116998270033264704)) (node (node (lf 3288653833) (lf 1117002666804428872) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 7305703368091958116372) (lf 14027448523) (lf 14027448523)) (lf 3178761) (lf 105557411708952))) (node (node (node (lf 1155211) (lf 900805693153017884) (lf 1155211) (lf 1155211)) (node (lf 20669939748) (lf 630578721601978376) (lf 20669939748) (lf 20669939748)) (node (lf 12913288357382309134366) (lf 999900283486847014) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3539285)) (node (node (lf 5704458261) (lf 1035922479141011500) (lf 5704458261) (lf 5704458261)) (node (lf 12953575613) (lf 7453250292487068925960) (lf 12953575613) (lf 12953575613)) (lf 109412288176133265261609002) (lf 9328836632)) (node (node (lf 14966579355) (lf 1117009263874179130) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 6493992581253686394892) (lf 57729796874309) (lf 57729796874309)) (lf 7986798679) (lf 126452897726550)) (node (node (lf 783720904639398026) (lf 1144030862041071700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399313) (lf 936830093333495828) (lf 14027399313) (lf 14027399313)) (lf 3211543) (lf 1144019866924613656))))) (node (node (node (node (node (lf 286739) (lf 109958276907032) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 1035944469642133588) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 6125057705276382412822) (lf 14295916739) (lf 14295916739)) (lf 3424537)) (node (node (lf 24740957921293) (lf 9371846795140289593372) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307581975) (lf 828743704423596040) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587295) (lf 7969876236634862157862) (lf 17114587295) (lf 17114587295)) (lf 3342681)) (node (node (lf 85771907383428) (lf 1026915280154820652) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559225) (lf 7969786148149640167432) (lf 12953559225) (lf 12953559225)) (lf 7315742765) (lf 136348770959384)) (node (node (lf 1581215) (lf 136347495612474) (lf 1581215) (lf 1581215)) (node (lf 57730333810761) (lf 828753600296828940) (lf 57730333810761) (lf 57730333810761)) (lf 16712130743) (lf 139647305891926))) (node (node (node (lf 1597587) (lf 1117018059967332376) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 1117018059967381604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098997070630109380) (lf 1071957876451164182) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3375413)) (node (node (lf 1695889) (lf 9150620974244193681436) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 7305586267904576503816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 7305793455477668479024) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 86871553228934) (lf 8412580088802280210486) (lf 86871553228934) (lf 86871553228934)) (node (lf 5704851525) (lf 7305793433487435923464) (lf 5704851525) (lf 5704851525)) (lf 17114718383) (lf 900814492802809900)) (node (node (lf 8338730055520019054755) (lf 9371846814931498893376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882211819716) (lf 6493929535256949604372) (lf 972891882211819716) (lf 972891882211819716)) (lf 1007675) (lf 85767678558232))) (node (node (node (lf 13221601413) (lf 7084369465202851627036) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 134702523777060) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 7453250307880231714852) (lf 48934106603545) (lf 48934106603545)) (lf 3277119)) (node (node (lf 5436219409) (lf 94563771826220) (lf 5436219409) (lf 5436219409)) (node (lf 12684992669) (lf 6125057697579801018376) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 1071965575314260038) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 10671579283) (lf 9371900852629469298742) (lf 10671579283) (lf 10671579283)) (node (lf 1026937276495052932) (lf 936823496263729160) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1007699) (lf 109960223064122)) (node (node (lf 88859811120685952352403462) (lf 1116998268758081600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285399777292) (lf 6494001592850987663380) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 140204243271870) (lf 1144008871808172056))) (node (node (node (lf 79791760533807327459983364) (lf 1116978477548388380) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 5534653800828964536328) (lf 12953460909) (lf 12953460909)) (node (lf 14966939803) (lf 828755801064947750) (lf 14966939803) (lf 14966939803)) (lf 3490121)) (node (node (lf 10403094675) (lf 8486403088396713525292) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 7453232278088559411208) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273498697) (lf 909835983359918150) (lf 57731273498697) (lf 57731273498697)) (lf 9060401163)) (node (node (lf 4228112411) (lf 954873077803057210) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7674512144379207122956) (lf 44535120453701) (lf 44535120453701)) (lf 1108019663920054450) (lf 1026930675263766600)) (node (node (lf 7046733833) (lf 9371972920119112007752) (lf 7046733833) (lf 7046733833)) (node (lf 14966972619) (lf 936849887495585812) (lf 14966972619) (lf 14966972619)) (lf 3195149) (lf 126450682773528)))) (node (node (node (node (lf 1138821) (lf 1026937269984591896) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 1144030862041235540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 828753600967917590) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 80999653353768227677749252) (lf 954848890023739420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091763) (lf 7453151213295266594824) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827025) (lf 891803992664358950) (lf 1827025) (lf 1827025)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 9371981911925203976236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (lf 1941733) (lf 819740903416971292)) (node (node (lf 105563720745104) (lf 1117018059967332410) (lf 105563720745104) (lf 105563720745104)) (node (lf 99135754527527676485877828) (lf 7969759128750899150860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2039929) (lf 126453166194790))) (node (node (node (lf 1409359877) (lf 136347495776280) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 9372063008604333998182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070629994644) (lf 936831192845123606) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3506485)) (node (node (lf 1302663) (lf 9372062967922403770396) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 8191029983444245594120) (lf 12886417590) (lf 12886417590)) (node (lf 13134568226422340206628) (lf 891817192172601406) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3285391)) (node (node (lf 13745439023113) (lf 7822320307239519846454) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 8191237149027105013768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960177) (lf 94567328989228)) (node (node (lf 6778363941) (lf 954868681233039424) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 7969669061156398088212) (lf 1663051) (lf 1663051)) (lf 2007229) (lf 1116978477548142616))) (node (node (node (lf 1105927) (lf 8412535038512355262492) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 134703731900490) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 7305703376888051138596) (lf 66526426865737) (lf 66526426865737)) (lf 3440961)) (node (node (lf 14026940557) (lf 1116987273641410604) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956091) (lf 7010501413119470108680) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 118759604682840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485)) (node (node (lf 1279072873654468628) (lf 1116992771199778870) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 98530627489893313900199942) (lf 1071931485487693832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 125353654517818)) (node (node (lf 1035923583015338118) (lf 8486457146985404858440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 7674593213570546450452) (lf 6376005711) (lf 6376005711)) (lf 3195139) (lf 954863182198259736))) (node (node (node (lf 109960827576454) (lf 864776896133988380) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 6272523563778688778248) (lf 1466419) (lf 1466419)) (node (lf 14094516378) (lf 792724800862027814) (lf 14094516378) (lf 14094516378)) (lf 3342667)) (node (node (lf 12013723795) (lf 954857684774584364) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588483047582) (lf 747672311913824264) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66527500738633) (lf 936857581124190278) (lf 66527500738633) (lf 66527500738633)) (lf 100064886702104)) (node (node (lf 6375858207) (lf 109958276907066) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 8781316788803793485836) (lf 48933703852103) (lf 48933703852103)) (lf 8523817079) (lf 116557292945492)) (node (node (lf 1400875) (lf 1117002666804592712) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 7969849205141493235732) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 900825483422728216)))) (node (node (node (node (lf 1138823) (lf 1144030862041055256) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 1144039658134208598) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 747680008495218710) (lf 48933972254741) (lf 48933972254741)) (lf 3408169)) (node (node (lf 774704907479523466) (lf 1035913683047989276) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107859607) (lf 666607518621007880) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 7969786166841337839658) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 30238650343447) (lf 864791188308705334) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624713411) (lf 999900281473581064) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 85771235803164)) (node (node (lf 11208532131) (lf 136347495776314) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 936849886958714892) (lf 110514274869385) (lf 110514274869385)) (lf 206716307046488) (lf 139647305891946))) (node (node (node (lf 4630683653) (lf 7379472334386467536924) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1103490769484300296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 891813891624452122) (lf 52232641372183) (lf 52232641372183)) (lf 3424567)) (node (node (lf 1695903) (lf 7822239236948668891180) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 6125012661583527231496) (lf 136352328261814) (lf 136352328261814)) (node (lf 125909316706469) (lf 1071961177267748926) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 1261021641035644936) (lf 900819988146356278) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 125908377215173) (lf 7969885227341442498568) (lf 125908377215173) (lf 125908377215173)) (lf 15973843120) (lf 900819990092513334)) (node (node (lf 125905692565637) (lf 1035933474257289280) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436432397) (lf 6493992585651732906004) (lf 5436432397) (lf 5436432397)) (lf 69826438225983) (lf 864785690750451736))) (node (node (node (lf 581639) (lf 9371765730346996776988) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 16443179112) (lf 12819226791) (lf 12819226791)) (node (lf 12691760790363645214744) (lf 792723701350400036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162439)) (node (node (lf 1450129) (lf 864785692227010604) (lf 1450129) (lf 1450129)) (node (lf 96114251527134608856825886) (lf 8191093033839028895752) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 135805726941351) (lf 7674737355146901635140) (lf 135805726941351) (lf 135805726941351)) (lf 3473789)) (node (node (lf 12684861595) (lf 9371972910223507357750) (lf 12684861595) (lf 12684861595)) (node (lf 98531217821735768159698950) (lf 6124985642184786214924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007251) (lf 139647305891898)) (node (node (lf 3288653861) (lf 1026930672914841672) (lf 3288653861) (lf 3288653861)) (node (lf 6375989319) (lf 828755799856988180) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 100062672109592))) (node (node (node (lf 221195) (lf 9150449837458353291292) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 7305541231908302716936) (lf 3959873587) (lf 3959873587)) (node (lf 761885) (lf 909828290939273254) (lf 761885) (lf 761885)) (lf 3391829)) (node (node (lf 1220629) (lf 9150539918246993887276) (lf 1220629) (lf 1220629)) (node (lf 21475369022) (lf 7010528434717234380808) (lf 21475369022) (lf 21475369022)) (node (lf 13282196222757368004680) (lf 1071965570348154950) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 116557292929048)) (node (node (lf 1826975) (lf 1026937269984591930) (lf 1826975) (lf 1826975)) (node (lf 48933166964745) (lf 6493929530858903093260) (lf 48933166964745) (lf 48933166964745)) (lf 8523800679) (lf 1117009265149542484)) (node (node (lf 58827831861283) (lf 1035944469373567060) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448521) (lf 7969885233938512265236) (lf 14027448521) (lf 14027448521)) (lf 3195157) (lf 1035933474257109016)))) (node (node (node (node (lf 1204363) (lf 136347495612440) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 1144050653250650198) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544200348022960848916) (lf 7969786155846221561878) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326251)) (node (node (lf 1187979) (lf 8486529180390187106332) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 6272568599774962565128) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789635) (lf 891806191687614506) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 84023517438318590189256710) (lf 1116992771199549494) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235342531) (lf 7305766411889671651336) (lf 15235342531) (lf 15235342531)) (lf 17114718439) (lf 1144000076588236828)) (node (node (lf 11476983971) (lf 900825484362317888) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 5682272796012252938260) (lf 119311039013061) (lf 119311039013061)) (lf 1121531563521802424) (lf 85765799510040))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 134702523580428) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 7305658340891777351716) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440955)) (node (node (lf 3288473613) (lf 819749697295401004) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 7231817306008113594376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074083391570215076) (lf 936857586492899398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 10404098780955983101962) (lf 8412670160794827784246) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026937276696404162) (lf 8191264170624869285896) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1007735) (lf 1035927979182309430)) (node (node (lf 1026915284114751620) (lf 1026926275271098432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241787973) (lf 7305649324896429572116) (lf 6241787973) (lf 6241787973)) (lf 14093884496544365527102) (lf 1026915279751708696))) (node (node (node (lf 1630343) (lf 85767678803996) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 1103500669249847366) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 882795693897973796) (lf 136903762026697) (lf 136903762026697)) (lf 3293511)) (node (node (lf 1812111379) (lf 9150449846254446313516) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 828753600028393480) (lf 140200686117039) (lf 140200686117039)) (node (lf 1071983720075411622) (lf 7969930296323065118788) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3383707)) (node (node (lf 12684861581) (lf 954868679756480570) (lf 12684861581) (lf 12684861581)) (node (lf 1035937878814244998) (lf 7010429357724455305228) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023603) (lf 954873081225707592)) (node (node (lf 7046832167) (lf 1144024264971305032) (lf 7046832167) (lf 7046832167)) (node (lf 14027448519) (lf 7969786154746709934100) (lf 14027448519) (lf 14027448519)) (lf 3211529) (lf 109955995090968))) (node (node (node (lf 1269899) (lf 8412616103305648078876) (lf 1269899) (lf 1269899)) (node (lf 20669939732) (lf 5534689829625983565832) (lf 20669939732) (lf 20669939732)) (node (lf 1827023) (lf 101166210678822) (lf 1827023) (lf 1827023)) (lf 3359063)) (node (node (lf 5704491029) (lf 94565114232876) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 8191120055436793167880) (lf 106115691389105) (lf 106115691389105)) (lf 109412288167125515646877738) (lf 126452897726488)) (node (node (lf 12819095703) (lf 1144030862041055290) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 828752500785184780) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647) (lf 126453166162006)) (node (node (lf 95669055742090) (lf 8486529211176512684116) (lf 95669055742090) (lf 95669055742090)) (node (lf 1712273) (lf 972858890352525332) (lf 1712273) (lf 1712273)) (lf 3227927) (lf 954873077803057176))))))
set_option maxRecDepth 524288 in
private def p24313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c353469f8dbe1a7a324c6490d651a1e32486868ce71924339468f8d1e1ac2352c68f0d491a36357868c8d0b1abc34245cf8d9a173a32ac6cd0ca916ae36d85aa8dab1b642d546d18da216aa35bc6d70b55174636a85aa8aa31adc2a8400b8ba2002a2e7c5cf0015365607180531b29370602e8dc09c3316142cd4d1780be345a04cc07d013112ee2b584ba839b01740e643b381060eca0eac05d03a9074602e81d0839f01740e741d380ba074a101c081040507f604081fc83ff02040ff420181020802214c56d085104b602d812c80df0164037409780fa025a093c05b024d12e62b584b8898315ac26044bd8ad612f225fc56b097d10be2b6842e885715b421544278ada109a216c56d085901b602c806c8b3b15a42ce459f8ad2167a0a4c07f02910d7e02f835e86c3017c1b04e178b0a354a698c31b1a61346e01f8d1a9a4301046904e15951e053453c4e138c5a189635a86249c230b0c1174e0f82e604aa092c05b02e60492049c07d0196024a1b1c05f06c519be324866e8c171b2c3054e0d804e0d1a705c1730175368e1b88da29a27020468945ef80b200fc036409d8bde0272034c03b00b201a2704c03f1a49350601f8d409c0f00ec6a04d0b81b60f861f080ba90b321141688858824b04940088d0a80e301040384e058176007c09345f98d5e17e2701c0d90a79380632b85dc9bff183432c4df7862637da334c6590d9a19a26fec081049202ea6fdc269017537e602e824b017517c604e85f10d1e1ac428d45f38be602726fbc4f9076117a62f4809c8d731b4c35c85509beb01240834df380a200c41c280668c8f1abc32345eb801602742f585ce8c3b1a3c30e4df181ca37b26f7c24f0a5504a602d81289bdb016c0c081269bcf016c0728de69bd706641194de980b6379e0b981268cc319243304de59ada378e6bc8db09b270aec04e8d930279378618582b89bbf093c29a4ddd9b860be26edc58f056907e615d81f89bb30ae41524d8980ba36226ebc24d05d9375603c81f89ba7098417c4dd1859e0bd26e7c6e10c7b1b4c31e4dcd9ada372e1398d7a9a7f016401e8d3e9b930c2c1524dc786160a8a1adc05f07be0c541ad4dc5819a088c136409180fa033411180909b871b0432747ad8f5a03e407e888e8f5b204c07f87ac9b83092c0e64dbf8b2636f62d586bf0da61b4230cc6b50c3136ee02c803d1a1536e602d80e50251175e2eb867a9b13092c6c44d6d8ade164a31dcd6d0c751b0636186c09b6f17c404e46778da619da6dac27304fd36ce272898c9b6309cc13e4daf84ee0b5415f4d8b8196362a36ec6df0dba35f26d6c3e301751aee1398dac8c2b1aec30a45e18d761782095c05b025517fe029809d0bfe04826d6c27d1ace0afa6d5c6df0c7536a613e8da79af2164a04ac07d0129179e01e80028bb71b342f345bd8bb616f26d2c5db1af9024602280908c371b3430d45d38cc202742e985f28bdb17b404e4da3813a0d442f6865b8d76196a6d0c313086e0d5a6cfc0d90a7136761ee80ba8bff17fc35d85ec9b37123c29c4d8b80fa056c6c545fb8d9617ea6ccc05d05260732307c6af0c1d365e03e80929b2b059408e460d8d9a183232bc6cb0cad364e30685eb8d9a17aa6c8c0a304d901a606480689b1f17ec36585dc8bef1b342fb4d8d85260bc2354c6e103831b4c35441bb8376004c0e04d8b808602426c4c1970399361e212810c9b0b017c18a835e9b0700546c0c029037134660208d188bb71b742ed86cf8d9e16aa685c0d100d10bae2b78d0a85d30bac05a82e88c73147c2e345d98bb218e26b3cd670c75068e0d081a30acd166e2b4845f0b3535fe20d867b0b2a175e2eb86c69afb15bc6b54d579aae18ea6bdc27f1af31afc314c6d30c5135de35f85948bab1b042ea864f05e935d62c38569055a16726b9c5870ad20ab42cf4d71833600aa6b7c57b0b7935b62ed864b05ed18ce36f86329ad7168c2de462b8c560bdc2ea864e9ad31b746b3c6df0c4d359613f819d8b5606743154d6382360a2a6b0c2711abf071414446798d8619e26aec5830b8d2af65858af505762af26adc62f027218262eb86089ab301945874d578dbe1af26aac0d704d9354e2b4859a9aa3175431b828a9a9f10ec33ac6750cff1b7c33f44a7894e159a308c6111a9b1b0c315426584d6099405d44a7804a009c2534d4b8ad6109a6a4c57b05a20a226a3c4431a8b100c20c4d438022009c1a04d4180b234fe06980689a7b34f45a18371166d34f60358b4706ea2cd269dc107004a06f269cc2c30b6501ae1c3836f1675001602f835a80070164068806a800300140018001079a0dbc21a834f023e34de32e86018d5e180269ac0ad016600aa699c5ab0d2e067636186d48337066c0ce85669a63017c1f2835a9a5f017c2cd858506c534b602c80d9074a01aa695c0d102e6063a694c5350a7a093c693c3ef017534960688d2380b201a2690c0d11a3f01641d1806a8b4311842d04d1d8ad2168268dc05901a601b21aec3df00be0e4c18a835c9a33016406a83a100d5345e1ef839b06b534562d582f50da21b4c3264d1384aa07fa688c593095e343e35f86958da61a52686c5ab0c4a1ad436b4d0b8b2616ec684c6bd1a0f1b7c36e4d058ae611342ca4d038aea1652204c407081200aa680c54504f933fe2d38277059a0af267ec34d071d) (q (ReplayFast.packedGroup 6 0x1be23b8c6e901fa1c5209bc77108e604da3b8c01f001e041c786808100fe1be43a5827704fe189c31987710e27160408d8b9f051504de0558021039a3c345d2871104ee09fc31786090dd2007c0078107013e348c040807f060204dc032871308c22a245d54ba5803e003c08380ab0042073404f8d231e1a2f2c378827104fe18bc304830b060204dc032874908c22a245d181dd174d2a265d28133050e2f4209bc13715120a1c5414bab973e2eaa5d2ca8902662fba5cfcba505762e7a5edc5811ac52f2e00f800f020e02ac01081cd013e348c78680a9010601fc236846f08f2100424082f11e321c2c16a8bcb151207741858bda9e3309dc21e878704fe0b543178bab151219ec099841a8ceb100c223841a887b11d42c0811b088e03ec21e867508353c5e20d8f1584fe3c4e318867c9e2310142374f0f801e00840dc4f0d8152007c0964e358b4e38d41604f0b995208d2784c5110465190628381f3058213f435686409e0f1d0416a87969e0b08d4781c00f004206f2780c5a70ca53bde2d38ef69aa3354437145d9851617643644eff8a0e1d0277ec2731ac93bee369828a9be73a8c20c4d8f84a2067c0e7411d9be6363c08e4ef984963bd277bc50703e61b3c6d582bc9deb065c0e746699b420b1c6cb43b187a60c4c1ab866907613bce06b830b04d93bc6066821b01293bbe2bb85ba9ddb035c775c17501753ba606b8ee782ee02ea772c3ed06c13b8e0ba824d06060b9a36ec6dd0d79343e68785929dc312642594edf876e0ed45b04edd9b7a340a76dc16501c604f276cc24d04d938ae01b8e2a84a7020412980ba9daf03740718b529dab144404a4dd58326082c6ea4ed389463b462c685669d9f0f6426283509d9b05ec12982e69d97089c764c0cd01293b1e6a6864e9d8b0b546818d091ad53b0e24b84ae9d831a7c3494ebf8b0e167275ec0e70291042e088801102153aee2b084b89d7311fc1d94eb7880a109a75ac45d1d413ace2a684b29d63143c29e4eaf8a1e16ca756c56906930b1c28885b2867f0cfc00a83489d570c5c1a04ea99aa63a9e2ad84ba9d4b09c4318827c9d4719ec36a4ea1880a10a273bc5031ced3a7e202842c9d3b06a413e4e9b866e10ba694c0d7092605dc6944e9984e20b441454e978ac212ec25c804d06320d0274ac54f04fd35fe2228d7e9d270c942134d4b866e352a748c56f0b293a3e12982ec9d1b128424f802a9d1710142344dfb84c637ea744c5270a4a0612743c52701753a166e182f6830b06240c280ba9d07111473d4e818b5614fc2ca4e7f9b7a164273bc07b00f239da73ec1af042539ee6de85949cf31b042ca4e77893213fa73ac07d019602ea61cc011037130a618a8395000930160238d9685b30aec16c4c03980605946144c03980a300c0b68c38980b05ac0b3816f180930a60b48167185139ce0bb83e181b20f82738c053086e0f5469b8120995315ac0de4ca7995232ac1c18ca699530db41bb8ca89cdf03b40944e6d81ce05c40a9814881eb052407a84689cd7011c04a43a5874a01ba26ac52f0b65134626884d50acd39a62d88534863f0c7c18e85669b2701e41208d929ccf057c7254309861216ca732c2270129398e29285c49cc3093406b830304d9384e709820e9cbf06741404e5d80b605fc05d4e5b804a041a72cc3050b65395e1c480670bca19cc1f94e558022348a729c24f04d9382e02d8e0a9ca302d40c74e4f892e12ca726c2430bd9392e29985b29c9300346cb4e478086365a722c0cd008a3912685c24d0306342a722c2230129349e0c18d269c870c3c1a74e41809a0d0214fc4730b550a7614f829d0acd349e12d8d269c7f0fac1b04e3d84e60af271dc3df000938e613e8e378c5208ae32682f48017047c300800a845308ac11485b29c6b36ac3674e33837e00a41a14e318ad216ca717c5b10a7938b621b81209c57105c0804e1f9c3e0b9a2fcc5f9001538a618a83629c4f11dc69d4e25808a365a0cdc19b037d388e2a886269c4300fc6914e1f84b6171270ec03b1b2d08c61fd853c845b08c42d8822c9c3734cc2594df7819602526d7c045019e365a6d2c3150685368606780949adf010c04c4d3b8b5634be32882f68dbf057c2d946db82d217a236cc0450db1024e02280928db308ac04a46d785121b4e31986268da300f469146cd8ba21b2e6a68db08c8b010c0ad80928553186c32242a18542157c15445bd8b4616f20fcc07903f11b0e03d8df687ab0f546d046bb8b463692175c5a305d51ad62b48d2e8d67012469d46b18b4e1aea357c5a71b5d1a862d18d6e80d70e2403545a18ad21682033c05100cd13fe2d284fe89fb169427e44fb8b4a13ea09ec077027907ee03c81fa827f01dc09f414380ee050a1a9c05706a50d4602b8350811f01d4047434f80ae0d3a1abc05706ad0d5602b8354828301dc0a041c780aa071a090c0530241047e029811e823b014c08e43b180f60ec22dcc5a30b710af62d382bc8583169c16042bf8b4e0afa2ddc5a30b7516fe2d185be8d2f1b0c35046378d8618da303c6c30c0d1a4636186968ca71b4c36846218da618822f4c6cb0bd1194632986508c87194c32146318ca618c2340c6910d0119ee348867a8ccf1a4433346138d22184a356c6b50d591a8e35a86a28ce31ad433846658d6a199234cc6b50d31154636f85508d4f) (ReplayFast.packedGroup 6 0x33e2678ccdb169a017c5fc8cdb169a123c02f8cf1071a33d25a6ccdb15220d9402f8059169a3ddc59b8b3506f63d845934f7780b20d947bb8b4306ce3d845964f7780b20d941b783691ec22caa7bac6dd1ad93d867b08f73803200340ae8106969b336c2478b4c9e6f017c02c8d8796760da45984a3580be016451c8a3706d228d2676c01d001a15b42b58344969b016402f8b3916920dd45a64cdb9522017c02c8cdb19da122c59c8b4d06d633845974ced9522336c6768f371ee60d9c00c800d1b0e01645984f739522336c6768f371ee301645a34f3780b20dc41b58ce1165533b666d8a9100be016459a8ced06fa33845934ced99b6016402f8b3a99b7017c66d837f06da12442468cec99b7336c5484f199e3236d2670c4251e6d336e00c800d1b0e017c6708373091a336a670c491091a33827b7c54504fd2fe65fc8389071633ca5fccceb071a33ba548c05f00b22a445468bf917ea30061c58bfa97f32a4402c805f151a2fe45fd838d09162fda548ca9106e60de41bb8bff17fa122c6004a9180b22a5402c8a909edb10d437d4a91891a123c549836f15213dae316861903d53da61b58b2a9ecf126428184ae9ecb127425d4b0996122bba333c6670d8d138e314828289bf138c2ad84de9ec73d8c1c6837719893d8e6608379199d39260508e489ec3007400683431d5f15ac7574f5f8ade16e27aec01d001a143c1a14f258b123c926bec2cf1af902ce059801d07653d6e35f8f598c5209f27abc1b11b61372e6e585969eab18ac6da4f5380be0164587837116313d4602f805b00b22ac41b88aa69e9f017c02c84ed069a2cea7a6c50f09712f5e2858bd6822f0d345874115822e04542f54f4b86e6330a7a4c1bd1e8f144c2d94f4581fa10827a1c5871aa538e61388e389c47388c13e4f4183ae07645834f3f97de09f279ec1dd026a2eda79dcaa102622a1279cc05d00b6016479c8a9d026a2e8a79cc05d00b204cc0988a828dff1dcc0e287388ddb1bfc3764f37803200340864f35825e308a799c0fd0edd3cc617a8f2f8ca21b92584c1d716113cb6314827e985f0de461746ff838a1bfa645c05f00ba0de40f08c8a9e57077c5654be197c22a140f08bc69e531bfc379834d0df53c9e0ee81d918953c9602f805d0a3e138a791c05f00ba3c7e24e84e09e1716bc7854f179a463c1e00981cc82f305e40934eff861e0da41a7461f8076187a77bc58b0b8d04860b280e3024136de029816d1b6d3aae19185668c3f032403641fb83f6187c32485189c6b0fa419183b29c1b04ec1d7846c9c0b1a9c3134c2d985a1ea407e888a985b03e407f880e977f2efc5e18435174130ae02d8e04983701740e7802101752dee35f869509592de6226811b16f630b41db8c2a8f03160c6a947798a3e16242e247758ae216423a6c32b0e97126425647358a86151478b47338b160b742e4472f880a123c248846b1cda3a82129c17504a51cb62b785908e57127425c4729897612e40268eaa8793143404686b70ce20f2238cc333067600aa38bc0111c191c4616882f68e1b011c04c470395be31cc1b68c748de3319c63b84f919011ba65e581368d77174421dcd4d04f904de21d86bb0eaa1cd40558021039a04dc3918f0d015201f40c58711011a2de45cc8b8709d613d427882870ea21d243a78b9307f6143c178851f0a691aee21d8735010601fc0c587110e9a1aec22e874b0e2e1bc235dc1370e9a1cd478680ad0156167c2c285830ea214ac3ab87530a2e309c08d86f0887704dc35d818b08761ba4395870d0b3e1c0c397470d8e1a020c03f845d0e521bac38bc403087a11e42364703815a02ac05485850b061cb429582f10e66145c16a8cb68dd304dc0c58f0d0e061c5c38c81f301021ba408d8c1a8e0704dc3bc8e3503e6020c03f87810ee211b4237877508f2100421e87028ef30b543b8808300fe2a24236846f0f0e1de423c8401087a1c2a71ac0ab0152020464c8a8905e12e2623a80fb0ce910ee0c5843b026e1cc438e808d171207cc3ca4b8980fa02045c446398b1218e25ebc1af09691cee041807f08d91c862c1859c8e2b16142ce471381561c3e01081cc8d7710ec3a181370d03020c03f846d08de1574246859e8877169c041807f0e26062c35d8eff0e1e1dc439d8475151211b4237873d0e8a11e4200855d0ac215cc22287210d9e194c3408d070d7e10ec2dc85910696131428a84db0e7d1aee3b88713026e062c38a86bb17ae11dc13b8ef705aa2a243bc4bd783e6141c13b807d003e003c04084751c6a2e240a6810917ad1c7e2d586311e3d1aee3ba871303161c54041807f08ea1434544846d0f2e3c1c35d47158e2a09dc23987191dee0b54544871e9e4311cc73d4f1f836636c235dc4790d751c862d386c70daa340c77f47139e1a1c843b887129e3b18a46da47138dd609dc00f800f010201fc394810d01fa09fc31386330e261caa78dc27f1e3318c436485949e2301f40078081004206f411a4f0380fa0204119822d0a263c0a784c45b084d2fbe34c862c97970b0c03e808104ce3c225d5c27101f209fa5d3c27104fd2e963148db0973f12642574137826e0ad2544c08300fe12042364137831604da389c2770e2504de09b8771810601fc78841378df204dc39a86ef0e1e1cec139827f0c5e19ec23a86750e791be63b880f901fe))) (q (ReplayFast.packedGroup 6 0x175e2eb8d0499db116c2494cdd832e073266dc0fd0ce9330e22e8e169983116c75b4cab8aba354a645c2dd1ded30be27481af0a163b0a610c24b03a5300627481af0a1607ae0f58ec317f31a5430b4b7b804a00440de4b4d852207425a4c19703a12d16185859886a70c3c1a94b41819e025a59cc049021d2c7e2be85730af228ba556c37314692a9e2c6849d09b529f653e8d3c80d729f45a3806b16952a464e680ff10fd29f667a8bf88f070cb4504477d819238723b9c06510651c26202846a8e0b129401546e7835a06c441e45ff8a2209b22ccc0d7031e0d2413644399a72063a059c571092e2dec2c9404f80b610e4059804f0b320ddc1bc8c308b33016c02c8aad06ea2ac221cc491016610e402d80591ea22aaa21cc04f0166016c1b98c2e8167013c21c836d06e60de40598ce309221b9a21cc0b319ba1b9a059c0b30dce17fc0278783087204bc382859900ba01642488ae9099212343be8437168916661b28f5d025e0d942cc845d19da007400685b306863c8c2c683070565166600e800d068a1c24791859908c51c2602e80590e0a1c24264849115d11c2607e87728e0b01642488b4688731b9c220804f06ca017c02e801d001a0d041a1845d0df63ca438284370872137c79185150b121c2430ac5b91a121652059c0b306ca013c1b8837319da016400e800d068629f4050800d1c9202540c585130c2902ce02780b306e20dcc02c83b7168129660dc84be8def19dc20c46e7809e2d3402786e70f0604bc24786fb086e013c1bc837719f51b9e3c186e7009e04c47b646e7809e2d34373804f00b2123c5488b488dcf0164027878301ee1b9c59683671686123c2178b49086e3cca373c3650f0603dc37b415782ae11b22ffc78300b217fc3738a59025e04c458a4a598dce013c02d805915460ddc61246e78f0617fc02c804f00b61b9c551837309223cd2373c0590bfe1e0c097849114b117fe2ff80590dce29667a98b128dcf17fc02780590922123c58a8b1708621bea2ffc04f06f20dcc02f8f63092233320e3c16d086e047a027c1c7009e017c2ff8cc50716124465f41c7809e1e0c02d805f0bfe30840978cdb1982123c0e38cc28bff013c02f85ff0dce2964655838d19592966373804f00be017452c838d14c307746474a5980be01740ee8c8c8def007400681948dcf013c24885ff00be01743738c8f03ba32b2373c38b191517fe37b85ff0dcd1bde1b2805f0dee12447ae8a3598020dfc1c28cee8def0d9402f8f368dcf0c2c05880af0142063c2d982c71de5185605780a10dbe063a2ffc36500be33b4530838514b108ee1678f74838f10cc37d404f80be01643c18b0f009e017c02c81c7166e124402d8aa7146a037411d824583160ae211dc05d00be0164572805b154e02bc050848d031e2ce41858301092205b45828b1f166a08ec0638287079e1b9c2ff41c780b2017c02d8aa702621bea027c05900be3da459a804f00d62cda0cacea106810466019814d0201013e02c805f1ed22cd402d8aa7161e28dc37b811b0232123459c8a351efa16cc28883cf00ba017c02c8ae5038e013c11d8245160a14bc59e404f9ef2017402f805915ca02c4027801b0bda18540ca8f4e9ef302c402f8059003601e47a7c1fd15f5071e050805f00b20034060809514ed06560ca823f1e9e071a51ac365003a003422e834114691bde7b486f700be01645878a371ef216cc7bec30705713de61b2805f00b23de47ae8b269ef30c9451a46f788ba1bdc1b2805f00b200740068341064e2c9a7b8cd530aba10a27b4c05900be016c553848f09222ce42198b3699c315842164a8d8a62137a333c5910cce0e4251ac05f00b228d46708b26946b329c5988367168d1e0e5468783146a337602f805919ba2c9c2488ce1966a0df459d4cdd80b233742488ca716613376248836b06ce3dc2653c3711ed12a36653838506fe2a3451a805f092233ba653ca8d0f06017c6538c0199ae0e2c66e4bfd8a1e1caa5fac6c50b2d2a4621b86fa951b0de41b9836d0f0628d42488ce28f0728d45488365003a00345468341084a1e0c1b9837909222ff23c1c05906ca00740068341084a016c53f8a97086e117427a8782951b017c02c8ca719c22fd46008a8c9eef05546cb4ce199c228d27b9c1f319fd3d863188282994f124451a4bfb950e2f941b98be697bb15cc2ca4a3586ca2fec51a836d06f20ddc7bc8ce517fe3d747b985b2946b2fec02f805d146a32341c68c8e946b28d45fd836500be3ddc5ee8f61194d3dde0ee8bfa9af735ec2c94f379eba297a5fdc05917f601745758a35160e077c5a54bfb97f63dcc1b28f371eba0d9479b8ced0b653cde02f80591e6e33ce1ba8381164d2fee02f805917f52fde18385b2946b017c02c8a3517ee2fee5468a9306ea2a5a5fbca3517ee0de41bb8bfe97ef017c5fb838d17f528d67b98a3499b7336c1bb83731991336e6608389197d28d651a8a90969b017c02c8cf51a7a336c1b78b4694bf297c66c838d19b9297e1c1838519e528d61b2805f169a33b451a8cf114be0e0c52c4cf186da0de41bb8ce4969b11e45a64cdb80be016469e8b4a969b392c2494a919522336c5a68cf11ee63dda7bdc50b03660a0c25acbef09693dde1b2836d06ee3ddc7bccced14b53dde1bb837906da0d942d98f5d19c933d61bb837906e6) (q (ReplayFast.packedGroup 6 0x38ca749c50b21291b762b786dc97eb2fd42574e238366142c7118401036615d4138827d0c5a18c434c86c909663a4c2ca509f9e7e05e284ac1b30ba21a463488d4d050609f407b854d212a10b284ec50b0a06244284dc1b31d01426628f87790a6e342c29a4bf58d322fd26bbc5751aed3a962d28ea49c4709c47115097855e1c827d2c2711f493e4e2e88d650cf23e4a60fc12f183d425619284b2a12715e483b50919c3a35a66b48eaa91b7145c46d508f893213f2699c5a51a6542362a7843a973f3cfc5cf4bf997f207b2845cec704fd42260e284cea10f35348204f5381fa3d4a842c7bf023623ea483c505120d420e49f880f023627d2840c31f06c53c5607e8f14a0ff03f48014d098b2a34242dd507d8c9a374a83dc54f209136060268d81068141e62bb89d89ff303f47fc50778ca61b842dc50758b4616945185073864e351a838c52507ee14d2803c453200d3a0e2b98e82a0df143c7b2506d864a41ae28784c0a0d3143428288f49bef37dc0b05053802600a41a045439cf6150c6f94ed18ad612747684e819d0218c4829827ca0cf13ac27a89cea0cb15d42b88940a0c709c42ba8288a0c3098417a505f809e1bca82ec00509bd416e09382a0a0b30f9c1f48ff4a0af01fc03e8160a0ab15d42b989249d031b2474050538a92151473d5051862e0eca827c5050a1a244a826c5050a1a2442821c4010a9e410a825c50f1c613cc679885baa09306b413e504789c21374822c3ed0009410e7d4842ca08306b47554f638c9a0be229fcf630a7e152478d4f599ada344668886bf0a9a3d6281fc5451e7d40f627185969f370f747cd503b97de3b0a81ac50b20693e4607c8f90a073148c26f9037849614da81ac1b31d4940ce2c684a50acd40c60668538a05f03dc6b2502d8ae215cc50e50259a9a1a441409025096540ae20284271d420c5c0258342a05303dc5d34fe58a1e3f927b1ce7b0ba215147b150279ffe05e2812c32501ee10b2811c04d009210b252cc50f14b140861308d14a03f143c29a45d58baa164a80ec5350bfe14ea80dc523030940661688e389a1f140c687874a8d533fa43549008a02f1a6461750158a16194a809c5110a6934ce699874aa0231a3c32f500f81fa106a680c6311a014036348864ea01715c473d50098a2e15dc2dc4d7784e21ae46bb500781fa3e52802c3fb0a7533c60698cf0a0073c54210500181fe11d47e781789f9b3f3434d4f7f8936145c7bf4fff97de0a0a6efcddf0a7937be6f7853c8c0f193c30381389ffb03f43d14ffb83663ed67da8d029ff33c5466d4ff784be34527fac5830b893fce2bf84e51b7d3f9652c8fe49fe311846a94fc38ae23f0a7f7c1b31d5709c413e432186423aaa7f6cf610b553fae7b284df0a762a9c6c44fe59fca0eca52cc029002a29627f2c0b9014e3f927f4c49b0a2e13ea06dc0db04d93f9e1fd8534842706cc04682129d4b3a942d549078a1214344834fe584da3e027f1cd0d04252966191831714b13f8607f8f949fbf11dc4484fdd88ee21b274ec2711d393f6e28a8fd984be14da7e7c69b0d3a18c433d8fcf05011dd627287749faf0f742494f958e6a3e527eac22f046601146cb80cf0a793f4e0eb82f49f230b447c84fd1865a03fc36a854704fe19ec7e7c54f083d3f3633d84209af335e42c84fcb9f020eca7cdcf9b07653f2618b8d3507653e061ee8f809f8f06c47614fc587ba0eca7e1c4e50b25151e31786310cf616ac2a3841e9f830cb42848df29f7f142473d4fbd86360f941d94fbb874e01041d54fb99a5e1b927dbc5790b793ed61388f5a9f6736d413f827112393ec627185949cf318fc2b78e789f5f0b0c7184e9388823a4a7d6c2cd1ed91dae027876a9f570b447b64fa981ee09fa7d3c27105013e9607e827e9bbb37742ca4fa38572291a7d0c57b05a216ea7c6c5a5093615c435c8f8c9acf359c71e4efd8b4e3bf27cfc2cf1ada355c71e4f9d8cf61a6a7cdc323062e12e20d2c1a5033212ea7b4cf690dc53e66222844f13b53e5e6b485ba9f2b165474ac6bf0c5219dc74a4f938a9e106a7c8c62b174d3e3e2d18f509f1b1afc2c94f6f8ca6174435f8d4d1ede164a7c4c49d1f113a8e751841e9f17075c2674f898b0a136a7c3c0ff01fa1ec2271c4e30d7d29f62c18e6280d729f40354f8581fe03f43d04f83802a06f27c0c3e90a7135fe2018d7e8dbb1b742ca4f7f869a13327bec2cf131d35fe2b98d7e9ef318c413f4f6d9d0a340a7b4c6c11ad93d8e6a6827e9ebb05c405d4f538ba235345d34f518ca61afc6b64f4f859e1ac2396c5a30ca61afc3964f378ade344279acf1305053cce027875e9e53160c2e44dcf9b9e16ea74ace9508353c8e2d1856f1cf536f66de85969e2f15cc73d4f0b8562294a1e4c47707913b162bd8ec49b27059c6c940b389ca02ca776c5ad1e153b86068806e9ce305b473842d984820b62556c3f11559046606f811899e3092c78b4ca786f2329a52fccf114bd3b560b481428e9b140c3a64e65819e3b525a6c24d1dd910f6201843c83f309040fc46c387a61b0a1eac05707a906860d08b4c82f3140c77040ed81da05e270ec2d10d4119a60678668843f033c73241fd843e38740fe80949c930ecc2028317085907f6009801503fa02e41d94e1d814a029c0fe8d3d80520eca67dc3ef04aa02ea67ac3eb1851) (ReplayFast.packedGroup 6 0x62c2d98fe51026431428385b90f8e1aa423c81568f8f419c222844f09d62762354cf8f1eea3da4167851708e625e22dcd0c3088a113c4cf423b84762ff42878f651b020cd402681b9032e15ac00d80210b6616e41fc901b20b916e67348521228508ee11d904f03163f9475785b90d52234487687c691a3062c2878fe51d5e1014745846f02b23a842458535224e14f23e3d06722811aa65c8890f11da240c2cb88d1069a1b1435486650f8e0c941c8c065072116e64e4891513363b2413081ad1c2643fa11dc23b03163f9475785b9064a1aa6202846f02b210b22dcc18b1fca3abc11d850f221e2e3c8268c49080a3a2c23784791c7e42d40ac8fd31d4210b42458d2119fa168c2dc86a9059e06b489e46a9932e26544b887eb130e1aa4032834d077a29da67ed13f19f913f60f990ff1c0a13f25c7c18b1fca3abc11d850f080a3a2c237847902b218547508515091614d2463c6c90d7719446e9423b831608ec46386bb21c5231e74886c90ca2231c5c78e910d7e18842868f23035a09841e28214971f3a4435f86290a1a44dc79148c7918e44545c7423b831608ec62486bb8b461aec84682cf17492e3e46a832711a5231e4628327118508ee0c5823b20ce2e3c28690ac84773f942b785950d92194489a856f0b2a1afc33b863d0b4608ec899847908da04ec463914584e644ba463c8cd118a231c28290cea26b374c89a51438a1e377c0c25141a282165c35f862921fd45064bf850d21db11cc876513f934a13b44e24cfd86be168c4d289c512ca06b42868db10c5a18c433285ab19fa26ea89ecdb10c4e341c3588d6b227704ec89cc4790e1133f667e834d07860ae45ca50e391ee0c9c4754ba5835a2e92846c97d0a1a11cc0d685d1211a438a35dc9b112ca06b4139850d08e61aea89ace910d7e18a489a913788e6440289ac50d0e5944ce46a88d308e6351c46b51318b4e16944cc50ed835a3a02366c5a70d993f4e19a8407085936861038e3c992f07bc71e4c49a1da233c46f890d12220b3c2bb849b0a2e16ec37086e30dca18a434b86511b623f4c2674c47859e41825c0cb8118a208246234727922614ea375c6eb00ca1c9a015c08300552e4627a88ec971f36848854b839706325c5c8820b18a92e0e5c18207041a2e3a5c1cb8304123122897c2cf057d3e062878f8114b144b601f8002a1ab027c055826c828b051486a512b849207fa52cca590765448e05c9122a253143c5fe8d811ec943de02080029b2302d46c84ed9a1ee3b62893c9131ca5449628784baa247029c1364c39804a30e2015c3170055448606e811ea23f099c11b511d8a6e0fe488c4ff78682127c25d4d5f84e6357a315c62b04f916e63678d070b7214548778539059e3fda85acb1f2169438e2d58df30c6236c4871511b84ae073a887d0eb11b6143c88780450372128425c511984b614aa764cec912293a662bd8e98a22f266c166895aa22b0b3c17b4ba5974a4182889c2c70b6544461b58b36a21f236c835510d881a0514859846908d60ecc0a28d348da73aac3698e98a1af0b3c86b4ba5974a1932885c4eb11cd17662b785d91d2144260f98d66a20f157482350dd8b1a23e42b3492da1ba24b2507c505141d44161678918a207143410a4f2789d627b2580cb01159a3c9c61e510192be43fe0d68db0a1fb26c4167897ca1f70a9c87cc0f10acd43de05280a305d93b2651881f31335236e02390eb1d92236a6d0c4f51b41236e87588db1d6143b64758da189da243211dc23b0c2923e613c90f691b7011c6d048d191f2234420189028477236c11d88cb0a2e233246dc8db11b9244e05280a70a55234646889151226243c1398f8c960343b458050f784f600aa87ac52b0a75342612c81ce8b7f15bc68445b98b7216fc2bb8995059e271230ac56f0c2924b64b282d5125943ce23c8468a1e324ac28b8928a1df265c28b8994a1db078c0eb8adea1d70b1c75750e99aa634742c382aea18f430486350e79632328c0ee8c7ea1cb102401581030851438e4be832712e1438616687ec960331a47938b00a1bf257c16a8922a1bb0b44167891e81d303a40758566a1b709ec15150d982ea0bb2868d0d118d207845804d679b620b3c6b34d699ad23e8286bc62b1b614356206846aa0b70ae482d502d8b2635b481650d38ae2287271cc2cd1c7143460ef81e915bd433e2228f209ed33da47af50cda19e433422884431041433e4fe881708962752863d0c71361430686084452182114c3f950cd93be111c40550cb88160eca864c3eb0755204e409844508a62072860c9a9089a1fc285fd0c1217e114422389dca18f26ec22387fa9c47113c22a880c93f315d471148ef91de111422987bc91df23bc22687ba902727e42268812a18b4314227844511c54316477844911c13e667cc89d1089227e2861c99d089226a2860c9fb102a112c4e950bf9012110c40f50bd91ee240422387c4a17712d413e50b9933e248408d87eea16f0eac7dd8d229eb306cc7ac50b58aee286a859ceb908dd42c62498485030913ee24c84faa15f0fec1d550ad88e63c8a855c58d09b942a62d185a5141d429e157859ca0af003c0869056a14b161c7f850a39e5e16ea850c2d11f723e8284ac5851fe140be24285ca9d133a242e24edd84e23b74220902f085140fe81f84ae8e0b128c3824e33809a)))) (q (q (ReplayFast.packedGroup 6 0x1a34300843707ae05ac040807f1572038c0908d9905aa11f2044c4c307aa196c1eb816b00ae01cc03f8241011217b405f80c115762b0c3898a8c8117020c590807d14ea1614011800f212a32441a283bb163902260b280e306260f4c21b8e7107aa0ec432c865d0c1a180476a813f023e07d40fb8089011604523abcd750ad22c0c3ab8af50e9e13cc84a874895eb003c01081bd010201fc1678af50eb11d5e0078021037a020403f878d0eae2bd60d88af49607003c01081bd159e02ac05481e50b322c0a588c78b001e0204010807f0eaa06f40d88acf15eb2ad415d8ac895e718e457987210f2a020c0408af51622147c27c8b1a9b33020403f8ab9153e2bfc1ea8dff1da92bce28f80ab0042366426f4ad194de2b241068af2946f28dc5684d8d815602a46c64ad18f1646bc8d8876d06522c9a51bc07d146e02ac054800f010200848d58d75037a2b448da8599045946d686a81e5160946ae0558021039a2b9400791aaa36713a43c551b18046003c3b88346a35f008c00783fb075645e41d451ad967a131c57251ab83b606f456851a9815a02ac3c08e170a552cce0408afb01062ccc59e84f90f2a3e243c74f6b9ed60a028d3c5111c6146961628eaea347169428284770ca53de63a58d0f0d3a15147bc51a18b5231be2788c6ea33f0b3c851d0a3222946763e780ff0f39466e28485409b4f15d46d38eaaa333153413e51878cae1a0a4fdd18713f615a40c582b914ad38067009132a30b145c4174ec98a163b224fdc56d230a27ec22980f9111100c60628030a32f274c07f88849a67140c69949fb8ad215b44fd80ff1135465607e8890a327310c29a4d2987f634a41185187a32615a42b6918713f5464e2b58569232603f440f519389e246462298818a31f0ff429e518d8ad203f4415518b8a4636b28c4c5230a6d461e2b5856d09e227d28c2c56d23071e9c07f880c858309cc0f982c0a30306c46f250898afe4222685c50f203e342c29b469f9fae308429b44cf84e215fc0e29049099e1a7c313517f88ea35928bec56d222545ee0d78f66a1f70a8c153817f21f6049a764c1b30a8131be0d8854098af144c25d4c4387de3b22584cc4316122b62621cc4303ba076462b4c439886078c6375179868e116c1a1517783ca075c5774f598ade142c7ac51758ada16ca685cff51a163572064c03b019145ce0d888c8a2e3012c2134d4f9a8a100c6a742bd85aa09dc15e40eb81ce03ac2354caf995e1324638420384aa080a8b7c3df06c13cbe6f785c88e233cbc388516d81b2124a674c4750ca5324622e8d52991333a464484c5192133a626484c719d145ae00a806ca2d306c40d688ba8e1f1c3c05d516783a6073c14c81a2811f00b4047516581c6047a8b1c0e3027d45861a18027020d457e21a845686b70e4c1ad515d805a019a8adce7b22b315d42b98930a2af0f748285155811a1f128a9c149074b00441d2515184ee0afa8a7c5151cd10e96013834284a303541d2419f833e09440e6514d807a04328a5c3e506360d8a8a4c1e7150542f618b8eb880ab014c02a828c9c231444708503f890211aa7ebc25903a53cb607e8f2c9a2311fc7eb84688a8334442a0903e9a2334442c94f9581fe11d47ca4d83893a41bc5fe8d8311df013482381c903710c8e2b0846b08de0c8c75c468991de42f223dc47b027e183434451478812109a8a1c4771f1d450623b8dbca18711148618e908da715ec369513f8996131c6624d518af63544350513d8a12289a6cec17100fe03646ce508182e2052269ec25507d234f410141a183420d8c84080290532074289bc16d0866448289ac3d71dfd44ce1e98313069d0bf617e85b29c5b05b471650eda1da1932331c6770cc544c62888d38a22f06c484f5111859a434a82dc2cb20b5443e0278762a1db18f486950e381fe2e9a869c273057d43361b68ce2a08718f415e4bb188ea10822a8c6290b4e09cc821855094ff2e8c02d80591762078453f50c58a22099c29b50c38d7e19dc6a250b58b1a2c7c2b182aa99c3338425f50ad8a1e423e19b872aa11b136468442d982ce0b6227dc50309f5422e281908e8e97140c3a541b58a2606d2839c5a32261045602981149e7b076479e505d806a0dd418784ab082e0cba018c37f0062019a78accdb04e63c52826c04b1a86042280dc50f213218e27fbc0ff1b693f9623990729f2f012c1a04dad81b236b2308c6111b693dd60c68dee9ed309cc78dc0f91e353a1e2928e869dd3149c2e54e63890a398a764c24f1dd137be17082df01753096845911497d337bc29a4b1597d22c540978c249d0b297c59691111695384e291853a8193032404a4e05893e0cd425c4d819fee130267ec5630ab60a92624c44d08aa1d9226bc4d70acd2e4616787c8971f060c1764b1f8b1a13820dac4a1036a12ea0d2c1a50405055e875815694ef445c4e4490f8942449211dcb1f21a5055e0ab8bfd121e0cd42878f65009a127411d84410ad606e40cb85b3208e15740ae8428921f44a40ab4159859e3e5c6d841578ad6143c0c5823b088205640ab90bf0475055e0c5823b0882143c2b5815702b316cc7f284051d420564237415782ae433411d43bd877a13fa0abc23b0882143c2b581570b6610147508eb702b20cd4481d0b30e11083e0f9820e91a335b4354c2cf1d09055e2b5850f0476) (q (ReplayFast.packedGroup 6 0x1c041807f0a2205043cc81f10a2a1dc423687770f0a11e4239909283e3144400380230a6a0fec71d4141815a008c28f853507f60012090c007015a008c1b140bf8abe158c26d40738b02046c77d402d84e6309200bc3791469001e00380ab0152005c2b480bf005a01cc2cc8f0280e7050405f809f015609b40f381e900a2020c03e8073001e0204010807f037204846258c511866313c5be8c45039e0a5c14983d306260de405e84c3181631341a881650482174a016c1e703d205042c380bf0156027c0078081004201fc2ce802d03e209b40dc81211866311414982bb189907c6054809f03e900b6054809f03ea079c0f480510156027c041807d00e6003c040802100fe09b40dc81211866313c5be8c4518a20a5c14983d3062602f40168c0b189a1d4c0b280e30e4609040f885ea83eb0b1c0c741418d0202fc15741218156027c007802104da06e404440bf9aea1ba2044c1e103d2079c61d40178eaa1e5400381e703d2005c5e58731010f141c10786cb0c45005e3ae8db10c52193404380891e9e005a044c2bb05e9021e6b3801795121e62003c087000e005c0fa829505e21e443aa8795004202ac0e78083010201fc090823f03e6077c8bb873115ce05045e580bf15c202242e1846c85e3143c2c3853d05af12446a942a989922cf214ac017000e15ac05580a9052a35d42cc42958eaa0a5415c825f03ea0a543ae80ab05521e4401081cf00fe0b5c63a8c3703b60aec71b8db085af020c03e84c509922e1c63b8c810a620edc63c42a983ea1e4401080ab039e003c0408d2502410a560fa87910f2a008405581cf013e003c0408bcb0eaa1cc40f98d23024107d6003800f004241bc0dc800703ea2f2c2b580ab015216620fac56b0152027c03e80810a1e41bc7878233058e10e2044c7550f32435c3ae4017800e022405680ab0152005c04f870f1e3e137c2c285890a2a07d2090cafb09922b6a044c6e9000e021c05680ab052a429c2c180890a5604845994295856202ac05482e7004207543a1875d0eaa1e441668cae847f2c142648adc84572b441158a6b040e29c2115c20904162b2a090c0ab015a14ac01081d5235a132409041f9810601f45478a6507762a2a0fbc0ab015204dc17341f58e861e642bd87550dd2467c3ae412d80fa3b7c096413d96aa12ac5b0412d80fa2d9c1dd8bf0800f021c003408b8ee21dda043c09f001e348a003c12d010e001c51b813d011646ca0a0c08100fe2b6c15d8ab68117131426485b5050a02ac03e800f0102008403f8721039e06f45638adb156e29b457881930416022c57082d9055207e2045c5b5052a170c54e808b15d904f6055800f0102008403f87890f221d446ba875b039e06f40d88db1156a2b2456386290576077c115412d810e001c05580a9025a1e443c987511aea0bb43ad82cf0156003c01081cf037a2b840ed8ace825b021c0038a37099213a405580a900421e2c3c6874f1aea0bb43ac82cf039e2b8208acf2b158d021e0038a370152007c0078021010e0484264873f0e0204b40de81150236076c54d4121815602b429580ab004207540418ae7010204f2043c0ab004207540418081010e0484573813d817e2bc4262878e824316d40548083003e020426487890e7e045409684f30e02046c54f8aa9156608fc1e9831309f214748088ece822b13243bf4087822a13243bf84c90e7e02a4041807d003e04b4380811b14ce2aa40ef808715410456055802103aa02a400f81150e7e1dfc0968a9d02361c0208ac01f015202ac01081d5022a04b454e4115815600840ea85b501162bb42e18115086a1234575411581022b6c03f8ab715c20aec120816501c6020c57385b50152027c08a83652266196432e860d0c8e04f416b814b05e6063a08ac76509ce1dea045c07f156e05940418ae706260f4c011800f086e11f4345865b069e0d941b5834315c50226055802103aa02a400f80890b061e4409687850992131454e8af1086e17045764089815600840ea80a905e202243a0878f0f2e1d4c26482d515c1022678680ab0042075405680810a56022404580bf09921cfc3c982d50ea102fe56d84f915e1022e57b84f916490226055802103aa020c5908aa915ce3224143873e800f001c579808300fe11bc2ae856109c236348d7859d0f1613cc3b64087876e14c4555400795e6130c51b8057010601f40398023001e020403f8b110eae3c3404580bf1806022454c8a67153e2abc554824107ae0c4c08a8aab000e1b0c55983bb23522a941cf8342800f090415d866d0cd619bc30e860f0be63b540a08087000e07e208ac0570182368a05fc08b0ee202fc08a808101062bf403e8a6f0046003c84a834507762be208ac771010601f4011800f00fe0aec5348ac1212a0d141dd8abe817f1dc42c28023001e42546a983450916329c3a440898eae3c3404584c300fa007c040807f011229ec5628aff0576090405f86590c3618346ea8edb15ae052c0a68df5152902fe0418b3f06260f4c011800f06a20d941b58343165d02262c284c30106008c007808100fe0f5c21b808915822bf415d8241017e0d5c1aa830f06ca2ca46488344817f01fc0418ac101022bf403e8a790cb2186c3068dd51db62b4c0a586b31c290226261807d00fe0f5432c860d017e022453482bb01c63b5205fc3d50cba) (ReplayFast.packedGroup 6 0x2c543468ba9026a2a8a346c13302622a1a345c55d0aca0a92337c267061919ae307837f166d197e1388f1a8c93143404684771fc5191e2b08f4c8c3b067482045f38a2a43122ecc28b08661a822e6c2d504ee046c22685d88ab307cc15e451b888a100c19684730831135e1388f2d0d7e3412269c51122e90d2e2b1855b05450a6612d8eea852b0a542ac82d105aa1f72015c0470055018e1b28d308073018c01c829880c72d6c0318b6c83f713e40fd4235833e362411a4063807229940318a3b03c22d5c5ae824b1689068e0d181ce85b3010469140d387d2093c069429994ca07a45b6429789a6135a10bc3d1048e17b204ec0d500dd018e04e8b6d00c607845ab409d80722992031c06316a2028c05a809d14ca348c009866f039902760318b51016a2d7404e829719b9018e05a8299050a00e4532821700c601945b7809d02e205dc0cb8ef51dae2dac84684c316c638b421b83d70c0619841aa4299814602d40e68013032e348c04e8a64842f2db45328163016a079c0f48b5516ba2d6c66e829705260a145a88b5f02e23bcc5a98ed7042e36545ac85fd057618340a1409d8cbe2d52031cb6d16ba02d40f08b5700c62d4414b829880c7014c031817516be091c0bb8b6b0b6e0f6c0b88b5300ee058c05a809d0be6191c324851b0986074c6c7828505b22d6214cc1cd004a04a209ec0d71c1500e65ae868b16a21a345b1861d0cd62d7c5b6800700b23824692834b16aa04f400981e500722d6c5b3824b19e214c41288e73039e0a645b78b6916d6173455384350b6e285a346c61d16da03445ae8e0900de2d541ce81e516b633c418582991aa60ae2345c61d0cde04921a5cd2116d20104068806d1a320e5c5b3834b16c5187630e8b568cd72d7412b82931e0e349230ec61d03b62db232fc1e716d9173e07790f881a7016406980ba848301e412085ec89ef05d42cc403983ce07945328b5b16ba0d2c5b48d2116c235045aa803909ee01640038c4316d6093c187868b079a015c51d830b0b3205c40b98b5316a201dc0718437069e19642e783b503262d9469e8b5889ef0d2c5b48d2116c20c3c3458b6f0cd613147678b5b0cbe3504352813d09ee163c6f08b5c869703441a583f108821a341d3806e8d1b0104692468b86e60dbc1b38a6516d234845b0466f852e2d720fdc24303f519b61cb80708cd707a40f28a650c3b38245aa461ba0c23b1c824460f8c1e2cb41b98cde8c1f0d9c1b68b428c033df44e045d392ae270c16689908b83170449382d512c1170616882cf1239156614a90e10ff90a5614a87da841724b453b42078ab2082c1038b768ab32dc41048c0a88fb3e1c40b43d587aa03e407e883887ab1eec07f879a8763099c1d883d50ad2099c23e82b10ba615642e045d384ce15a423e82b1024a29143008a4300b227ec21a8433149a29540bb85d288fb15a413382b904ce11f452985599a420944034866d0cd60f04528447d8c02290c02c847d13f637a42a98559148a0a9421a843302ea293452a85d387d6174a300c47d0c0113661f6908d09b200a41b146018ada45322e1c0131b2d0ec61d8856904ce0ae42e143b18c02099c336861b0c02183c10b83b104ce18741e0866b8ad219ba30dc6010c1e085c1d8856b0ada186c33546818922294a335c60104ce19ac336c569057228fa335c6010c1e085c1d8856904ce19ac33683bb0cdf0ae4525466d8ad20ae4527466b8ad23f1415c8a508c3b15ac2b6861b809a0d1a307c2670bd5180613382230bd715a47d145d38ad616bc13485111bf637f403e8f048b87079c52b45c18ad23c2a23ec47d0ad62dec2b482670572295c0f38a468b03031472b447d802209a4133847c8a3b11144eb447d9a460f562b482b914650ec601480151dd90d461a88c5b18fe0d5e0ec8b1886a30d440f081db15990d4661e81e715bd0d163d580fd11190c1e86890e6852b2e443e5411597c2045454b81dd17a504860798148822b04840ef8a8281132c2414a808902290bd6168910485e3251c4bf82cd13650a5658481e503ce076c56e42138a12084a11fc57920f1083e1b98367166107e629e81f181a601ba0dfc01300520d120a0c573219d04b620184450835042607f917e8153340c6ab8cfe813f0cdc75d8f088043116c74d400f88b610a2003c0a9013e001c0c78bcb0ee2001c37c80a9013e063c03f808308de15942ae855708da123c246801f024e003c0848023004204dc0a0850f037e0d1c09683031b9104b604f808300fa003c0408d23075a07e409681e717021baa0a0c5b305fa0c1c15240078ee2001c2c780ab0152020c00f807f0e7611bc23c81270aba15940c5848f091a2a2417690571bb205048a781f083eb1c4470e41f19ebe1b8c36081f10dde341439e41f18c2a428486041418152007c093808300fa1d143858b790f0d04860f081e9178d022e1058209176d001e00380ad0046022c002909506c5022e0038141024207c43ae808b0f2a14143aa808300fe2a2423687990f0a11e41678fb683e31cc43ca8137191607c43cc4121811604820f8c18b0e3a0234045834b015a020c03e8023010201fc3b8846d0eee00143c2847907f615e43aa81f3171a2e2c1da8d4f088e1c1a045c47301150486090851f0a2a1e543cc85050b4a1e142bc808300fe11b423c9076828304843ca85050b4a))) (q (q (ReplayFast.packedGroup 6 0x46c53f47258e72007422e87248e7300742d0804f0e721bca392cd1d00391a36050805b00b20c2c346401d803a1dac54d804f003a02843b18d050d7e18a43a38db121fe06c4392876716a30b0c2eb4b2181fa3c6254dc01d20bd006e006801b16a206e200ec0a107f61c041fd80a100be017402c801d001a006c0dc8a9b16420d441d483051d5e45e25a8c0a10586003400d8ca91e912c962298fe0950b03e46bd41d9978e2a140ec8bb68edf11846b940958692025239ccf33009e1d8c02f805b00b20064006810d0d1a03f42468b248dff1bfc3b787390142017402d8019001a046c60a8f39168b062c0834b3f888e351254dc05900be0fec1d48b21003a003475891788163307c5ef40af953a075c54d40a180360034057805d00b20284058826d03720222057c0b1167e02bc1d88598967f144402e8059001a006c0448ca9015e0284889818e967b144c8be4b3984e23fe259bc2c7045d2cce2828dbe965f125c37c4b29886e2c3a592cba917ca10dc5f54b2180be01648574b1d83c62baa556caad144613cc4f54aad89da13a44f2420f841e2d1c8668cee841f2ab41078b3a962b151c13f85490a9e3a8a588c5151ad12c2608d86d29607157422f8d4a95ff12840cb84ba95fb16b429a407f80fe3d721ecc3d906a90f8e2b983e2865f14441184037882e00dc1974afb82ee124a57cc5c901b2124a57bc47501fe3fb2434c08119f51b6e03b86da90af10cc104412182f60482308c8570c2221a2258c497036212c257acde30b212bce23b847310f5253e23b887e928b01041a3493d88e63f7a3ecc93d128a1f6422287d0928b111c229894e927b1f3c49e844d1289022e045803895db171c62185c890b33dd436147198a2621640da871895af157c2b184dc944f42744848507144d226e0d88f5709d240ea42ac6eb1c911c760d8857902b1198e2408778871f110c6a38663071d1c6e163886711361c6c44884731e2a1eba38dc71b1d3e0b1c43382c310ee226c07b88551b691c6e163871b0e3a16c456b845b1a512b5e16382c310ce21dc44d8aed10ab189c42a8ad695db2214139889b1eae09f445181a9066a41bc1af88a7069a1ebc15c90f71ab12b9e0538ae1816e063a42ac2cd10aa0b2c16788af15bb162c24085c895af36ac683840521a604ec81f8709115e11e42bc8d6a896313a42584ad3859a18ec8884ad19af236d2567c2f512e52b2e2b884eb0b252b262758880958f43b417b4ac590b603e43ef47dd95321f7239ec1750e792b0e17b8dc31ad9216642c84b888fb3e1c23e80f911252b06284877e957f009c00a810e957713c427a89a090b33a340db84c090af2164308c85710f20b54423414f8c22053a55ccab901f2465255cc81501fe1eba42bc2cf059a215a55bcd071ddd129e09084a702912ad673c914495671aa4748479f9566217407e879e956703fc07c87e0955f219407f897a92a338d423445d39e260a022e0c5c10ba505f60be846e87c715d42b7895081b303641f1420f86e2083a555c4f123012a560128a94951f15845474a8b951618e2069c08301a52aa605e915c954f099c7084aa5826244da54fc431226908ee2c7823a94f7144453d4a99819e301254bc503173d2a56008910c951f102c8834a8d8a1639f2545cf25213108ee2b7823a94f70b0c88f4a798f2e42fa53bc279206529d618a831d085929c60658c0494df032c7bb4049809235c22f8c1070216012c75b420982ca4592047c209011d16de023831706850bee17d85b282df05bc2db85f08cd70fdc287852106b23faa307c66b0c1e0ddc1b78369165519ae3358a6f07060dec59a4a6f99ae0e24593466b8cd63362081c10502061c12536c25703a512b624b84e5088a12b2534c51122f9299e1668a3a94cb15fc6af4a55839e3be425084ba94a714dc29a8d8914a30d6c26f4a4f84d6143c8c74a4d8a3e322a0dec51104ce06f488f4a4b8b0a3e2478f8f6504b23372256c4ad1a8929161d68e290755290e1629174947f30bc8068dd2947709dc5ed4a379d6e28d68ab8e8a8d1f125c84445d78ad63d1a1f1c3e3053114663478518895b3e7425640fb88ea03ec2eb812c946713b40e28c8e9367121c0c68e868cd719ac675499189023fd2337c2c30cdd24b607f8bb090db326c5cd8209194903ce07990808ffb023423b8d0d04291f76101822c8fb70fec231479b93fa114c41047978f2e112471147978f2e113422989ca8f2f1ffc2228800840f464c29e4085810a081c5ba479398722ce23c7cfff1d851e362c38c9083470a94153825703451e2e12b81d48f13117468e47878aea36fa3bfc1b10eb51dee2d382770d711d6e35b85ab0d3218c43ad47778a1606cc34a86290eb74664257475981fa23c23abc34b09b906f60dd81bd0a2237aa3a9c56304f609e438c8f4c8ea303e407e886c8e9f09cc85d45298b12121429485c48e9313942b88da882fb05240be8468810b02141038c09041a30623a2c31f00091d0e0528e50868b0d1407f80f910211d0606580968e7f461c22b473d9c3e1722391c2cd05aa269a0b0c049008a0582389c5090a0a28a2388c2c309a51c3e27889e68df306c437c82828e17169c73d4707865a445a380c51104ce14f237ccbef09611bbe288853c8dd7009c00a81068d97020c1f38ee68d8716c418646a598462f9c0978b128d1b) (ReplayFast.packedGroup 6 0x1ab439290c485832a341dd84fe80e7234c4b889e50eda01cc02f856d13f244c449c88eb04ee142c5b68b610d6218e44f58497080a409431f82c113dd1ac62b6913105961ac2469c9e100e6234c5b78b7d170312043994b7d80be2df45c08277036609f43a486271b56198c4f48b6d05812e068ac81b309022dc43bc8441126a139457a4b7da2b215b4898883709022dc43bc844111ce1ee42728b7781f22b424d9c9b30e652dbe02f856d00e644c44f088c3036612043bc873312da24645b5c2710e9127e639989b3191527864b588d310fe275c2b9827310062d9c78d48d3831601ce03988d310111906284864091a701cc40185c78a1231ba0a7c4eb13c1028628189ee80e701cc23b807300be02844b880f916da053a050c0a10a12016432986bf1a0a3f0c33189d8814301cc0a58b6716de25aa039c0a100e622148d0887e80e72ddc14285c700be15b41a488d311d62dac4ee8fef04e201ca469cb770b8e017c2b6834900b2234c22688e313b612644fc48d396ee0a142e3805f0ada0d246818b650d7e1af431e863316fa3fec4694b7d94ce33fc47181f313b52dde2e3805f0ada0d243b8871f09021d9a3b4c44d12d11c7e45a891916ee06cc6f145c78ed226844f289d71a0a1af4240863312d61d9c53389328143016405082850e3e221443f887d22b2171a38fc05f0ada2df45c085090e3d2e062b68349170211344d288eb1fde189c3198a6712e12e0602c903511c51c7e1a4828517021c7c02c915b13b9028602c80a1110a21fc43e85730b8f11347df40a196fa14240508939126211345c540a196fa017c2b683490b162e342e485c7090e149c0504b8d85c60b94050c0a108822e34624876c971b1d9c1f0817a81432e0438f80a113b91c7e02c871f00b23c5c4754b7d80be15b41a48b6711ca14345be4b8b80b2456c49c4b8180b225c478b896896fb01644f28f1713ad2db609d8b6c96f303e47b74b7792721f34682893096eb09cc6bd4b71880a3a84736903e96df279443f89d7100615cc7b44b6d880a40fa5b5c971134a0b3449c4aa3973233341e08cbc9523307460681e3154507de16e81f715212da624385c88d6325c45b086b096cf2794401844d13ad2be62c18af91fe92d9648c8ffb11852d8e8158e8a96c306cc4754b5f831a220a5aec0ff1ff92d6e1358265110640ba5acc885088a21f25abc5731b7d21a62748fc6801b0034434407f801a01fa57cc00d15f10126006804895db00345764719801a1c6242cc00d10b1040e006810281b3003406c49b3801a26ca103c00d040d1d4e00687528d9700343654705801a1c12015c00d00550a66006829896ab003486e4b53801a3a325a6c00d20352d160068d0a95ef00348a34a9b801a462a548c00d1bdd29fe0068f7491f300346d64883801a3a1a3bac00d18851dae00690e48ec30034744475f801a23e2129c00d04a51d1e0068dfc8dff00345a646fb801a37ea379c00d1ce90616006818487c300341f046cf801a349a132c00d04c902ee00680ba8813003420446798a222a2a320c50513c50afe28582be894f11cc80342bf83662bda0bdc00d2161017e02f82bf0b06398c2b484810b921de4296817b02921034253452d890240fc865846c857f0afc02f44ad84e6186c47242bf801a160c2408a891d1104b633d812c8143426c471405f895a017c4e680a1001a1d8424087790e661bfc4e7892f07fe0fe424b82771bde3cbc2e5855d0aa6274428a852d207e34e409d864111c1028628489d3057e2bcc78086bf00b212043bc89cf1fe61dd449784410b16028215fc9d3133a27443b084810e8e1de43b38349139e24bc4708277059a3f0c0f982be80bf003402f848115121bfc1ff83f91bde3cbc2e5855d0a4e40fc6ce84688a372d048188096857f410c35f405f8de611cc37d85090de611cc37d84ad00b2174436782731a9a19e46d586a70ebe0afc2c5805e857f120402d85c90a2a0b2c27d8e0d057d017e02c810900be146c44246fb93ca275c5488d7e8de712b42408a890ef21bcc3a383490ece241c23986fa8ecf00342c58e888e8f003454484810aa63a2237dc74700b2174436786791b561bec4d287638a36267a37dc75f03e633fc37d89388ebf27bc28d89da8e8f016447588e71fe622d2379c9e513c611cc28286f28e7303e47aa473781ea11b2392c51509f51bfe240846309251bee28d89308de7016437944ad895a25ac4b380590a120cb42398781088237cc2018968895b25ac4b38473065a14244b884810ef212b2379ce8313ad1bb64418fe113dd1a362228968895b25b425689688b9f3a5c23444f7888a277a086c58308ba0286006848115122be402d405f926221f487189ca80bb110475085b880b712042e240598b4e16944b7404f82e2054c0c7401d860613da00dc1c9215500662e78126801b006c00e80a100ba016c02c8725055a003437d905f212a1bb400c804f086a301c54e81e7182d013e050801d0e4a0ab4006905f212a1bb4027801b00ba01645758c4103ce325200cc01b00be017402c8c3f15ca079c647400d809e028400e8725055a354c2c2800d021a1bfa006c01d009e02846a9855d003200345a28428821b013c00d805d00b20064006840f021a1a34044404f8e4a013c050801d055a017402d8019001a118422e86f30ebe443c39b810d01fa)) (q (ReplayFast.packedGroup 6 0x6f205fc0bf0392122c75041c9946a02fa0d3c52109b502fe00c81a7149a1c3c2b7858d1d42110474886bd1a0e072423c8cf51ad6185416585150a7602fc1d28ded1b91072600c870903160e9484041a788b63a82091c18d06061b3c29d40f18b1a0a8c15281cb024630aa00dc1c90036344c0d340e989e220a200cc0070b1a006407884070a42148c074440b800e1bec37743a78ada10245aa403d86720eb401e842e81d306140744297852e14ea18cc4f114090a5e14b81818b5a14f2079c40b081a0ecc840846c81e3006420385230a4203c426c80f3091a0fec00383ab074e3eec4a28717062e348c18c80a3030103ce20385230a4216d42b28007030a03cc23545b5800e101c290852300320fec0c280f109b2163c15c851f0a2a16342da82a51a5637a438b83a88b6b0b2c1fd85b5092503c6203851f0a46163c15c80f104f643646f482a081e3163c15c84070a46148428f85150b1a001c15182a701da05fc72e8127004e03c485982cb000e45b40c285b5888216fc07dc55509e203ea203c0191fce14441fd853b1b222bf420381cb0b3115562788a16880f00642c782b907f614ec57e858d09ba0d2c27f801c85db1584081842880331e6c2c780070032110415c82ed0a2a147c29085230e1e185423c840704f606148408708880f147c38784410a2a16fc165858d054a147c38784410a2a03b489c861485db0064246858d0aaa072c203879b003211043bc870f1d221afc31482ed04de02fc4008fa914e9101e05383f920390bb63bc858d0aaa072c2c782b905da05d42c6858f057215540e5877905da05cc15242ed800e0bb405d82a507fe04f429d40198f36205c20380190a3e1c3a00cc79b102e101c29185150b1e1a2c23c85b51ebe1b8431480190aca09bc7d48428830302ec0c4817c80332e3c40b856d0b1a0ae415281810031101e2c685550396136c4008407062a109a40bc56109461dec1a184268d171634003916d09260fe440b852301b2061470582b9054a1a2c13d877b020e10a240bc49307f245b42c680070aaa072c05d8e0b02ea0ae4152868b017e0d6c213451d89ea13c428e48019c762004002455589be2b5c26e855509461d1471d80b91003029c80e470f89ea1c3a3cdc4f109ea200c25389cc8ef745c42144769920e194a024c04908591d8e22a89de8eaf1e6c397c445089a205a07dc829140a03ec452471f8a420d6426f44ab889a100c07e857317ba1afc33b841d09563ec2357c50d0ff91766547817c8ba71134222880e8b9b222c3d489e110c1155e2b084dc89ff163427f40e98ada116c75085f101ce0c8c07444ff849a093c3ab44f79b623b1c6e8411382263762270c5a30b4a28a2219c40301fe174c20d42f588ee21aa13bc4771091028602e893901420bd44b8827700be27cc16a857b13ca10cc388880911d6277408d8efb1fdd10ce442827700b2274c23a9197086623ac5b0850b1cbd10ce16185110b66155c13b82d521c6189c6d586af1c7a04ec0f7846f154e0ebc0d484ff13dd0bd60c580a180ba269402f89f3127202844428f911011028602e805f13e6279449c80a1134a0bd44048a6916c22c244ee42f580ba274c49c847300b23d4c404405d80ba173417a843309c213dc22086a11d42189c81444f78ed21f7a270ce910d7a1a844b5871116c910ce17a85cd0866138435884f70a3a2bcc13b82d50aea1c7c39786350dc217644e5472f8a123c0238fc71f0c52438a38fc6bf09e235b2346c5090b5513de4b5896708ea14242788f8e89c30bd42e6805d086613dc3468e910d7e18f4357813b04ee1af4319857505aa0a240e18ec508f21c7c236846b1a6210042ae85610ef6138424b849913d11c7e31490e313991a36219805d0b9a0bd427b8e910d7e18a4871896689ef3a4435f887f10b60b542df8515218a21ec02c883708e6405217ac5cd08661d8a02ec43309ee1a343b1868d0aea017c17a871f0882200442a872f08f235ac370805d0c5240a2397c72f092520064ae81f508f22d8a38fce910d7a1a8438f476380be279c443857500b2142423b84f11b7d1a3602f893b126624644248921222a193428484771e0113de34684f700be0bd428e87630b71147628e89cc8ec713c4561470b8a1234ea27bc68d00be13dc4ea468d88661a3402f857505ea1c2c74886bd0c661c7c13b828b1f5642e238fcfab12b91c2e7b689a68d1b017c49d893312322124497856f08ea14243854433831610ca2e6c05f127624cc555891888671c7c469805f05ea1a343b184330fde17344cf4433959e2acc5348ad30f7220040d986d308664242569c2770b9a238c315c1b30c552b3e40185cd13ad234e38f876312ba1f7c3b487df1a061af4319896902363a623b1c05f134e25cc4058fad089a277a346c68d0e3e234c5678ad3133a16e42ba85950d7e19dc3b14ad394f22aca567c575139a2784401468d8e3e25ac4b385090d1a15d402c8f2091a7017c4f389d50a12234c4ef49e188a62c8238fc93313c215b41a4871e93c31424497893111a701640a04725823609dc16a88d317b51a8616a8d071b561c9435048d38c6a354431e872588f21c948a8485583ea44ec569472582761c22391c0ff1af51ac65ac887a85eb0bd449082f50e46257217acacf059a0bd449d407390aa3ae202fc05f021a01ca27fc27d0c5a) (ReplayFast.packedGroup 6 0x163c0038b4d02ae13d402c8af30dda14142a144ef9f6a251a260c4c10a9e19ba260cf5b1d21102625b840889733aac49740d9856a0362255ca510a69120e6c491890399102689482e2825b3fdc07f812d0c5d0b8e17184f500bd0b8e28e870f0956102425c848305c512e638090c50a46001c0c388f880bb163c02e44b781b200646ed44ab8032102427a893311ca12960d68fb489073eac55d41418a0e0502054c1f30151102600c858f09de01721d3c0070cf10b8e00c84f512650a9e2b0848112a2016a024c49d1e3e0c54823401980920b9413680070b16398c05d83ff0032143c06b853c84bb14fc1a2825d0f5909b617185271ded06de19a81b6834702e41b1417f8ab6158c2b0856b0346039409380b502fe1a2a0dbc49d067a0e9a024c0190a1e012413683fb17d2006402481b70ad60fec380834915cd09b600c850f009208c40db826907f61c0400387191fce1d4c2c7866b05720a6407841b78032143c02483fb1bbe08c46aa80190092143c152823080930064287858f000e055c0db8e0500921d7c13681b50812120c380853d0a6a09a415c8ae122ea3b4468482a6890700640db826d0a1e01242c783ff090615ac1fc8d39036a1b3c03682b922ea0c1c153c50f000e1bec11082a70975120e2878049000e06d42048e050ebe3b42136c0190a1e09b46ef853d1aaa143c17fc53d054b15ac184404980220cf402485cc84db163c00c815707e2143c0db826d0956168c152832520d630e402442a589ea2b241e4910a809338142b58007097215842ad804884db143c702858d17fa41bc24e88ee836f0064287826d036e14f415280190a1e06dc29a851504da163c0ab82ff0956120c0da86cf0982350c5f480b70f8e416c2df41b784da163c00c815705fe120c28781b50d9e3a5c1fc84a50a6e12dc0db86151a863f240be46158a1e001c25c855b16a6446415c90da896f06d43ee84c0894b09b400c856b094a088472544a587f2001c13686fb0b1e00640ab82ff0906143c0da86cf09760ae4153c34b02fe0a9a241cb5100310bfe00c850f1d2e2ff424e8d430e5205f2152c2210bad09b600c850f0f36006428791290c2a1284367826d054a3ac429b83f90a5602d417f84b71a32022217fc019094a41aa152c25f0032163c0ab91290c2a143c25086cf090612ac2d182a5064a0d047cb80410c4213d417f86b109d6079c0ed89cf01fe2a0a310c5a3047639ec337871720d2100c07f883b0a0e2262152c25f0032163c0ab912906be12ac2d1906b0352346c17f846305490bfe2c78f9909ea1ac427588e70a0e1ff2152ce8515e63c8c3b5906901fe1882136c50f09421b3c2ad8563054a0aac136911d1d6109b617f824d04da448c1ff8be88f3700a400a81b91b011c5e38b86bf0b2a3a442a2904f1ac91dae2b78fb08e2f19dc329842120d11bde1f690b68d9f073c68490368d1712840e7834a89bb02946cb41cb8b1a148c0e584dc8cdf3a4479186bf0dee41a2310c50d106d18562878f4d1c8212ea2e9c3f11d610a9e2b182a68b9b001c26084bb067a2d4a2dad12d21ee1302252cc39024d0a9e2ad82a481b3001c862870101b219ba152c2a7094a0a9226cc24b22cd12ae27a8f26894b2bfc88d42e58b160b945b4448b930211343f243c38ba646444fa40c98e1a03241d642db85b627dc226881085b7114c222881a84bb1694805403d86621daa00cc019007a001c16d8515080e03ac292852709e20a44275898b1442169c282825d030a227a12ec3c308ee39ec226825c880f15bc27884eb137a467c4c543c38ae6097216dc019017e00f41fd8fe70a76140428882111cc23bda108d12b04be03ac8398ed909e213ac4de898b144224141678dd11a2a07cc3268c9d0c420f0c108426b89d626f201ec019017e0fec1358ced08b6063401e90b71a460fac71483ac84d70064003826b136602fc1fd8701031603ac2b784f10522173416d845309d627fa16dc4770ade168c7488e7b0d7e143431488f11fee2322075c4f101d509ae0c58c8b003202fc1fd853b04763f9c839826b0a021c04085809709e2097461681410072173404688f0852313ac411425d89d6284a0a7c70907ce0722075c4eb144902fe27884f5029d006e74f91530e11006600d8019017e062c085401b803203ac1ff83f9080e06ec00d40eb8032061c0754123800e048c67640eb8032062c00c80bf04ba11fc075425d8dd60ecc0e4c40501e705f4073846e81d71634003840501d63a2c38481271f7a3af40818a4309b62c7c2978291039102fe07980bf003229341fd83ff07f2122c387401b87fe0fe42038007030e02ec1328a9b05b6072c12e8ad700360802245c51d080e241c0c58f23090713d45794407800e4314291839d830e02ea14bc0070a76069e0c3826481e7006414d8701037602fc2c7800708c603cc7de839d06b2069c24182650a76136404441a783160a5a079c0190536163c05f84630882069c3808a4d000e0ea4034818b01e611e4241847f04ca14ec28a8615063215540748f87007212ac151c8a5011a242a079c0f3031a39520d3c019034e0a6e003849315f611fc0c680bb04ca384a0d3c019017e0cfc38b8395091a03ce2c6818b210211ac19181a701e50a5e079846885230a6c14b41c99c5e42d41868291052d02fe05f8e9e8037129400d41bd8586))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0e68197045d062609190130151051e29d80a904c60e9c2618701040a00640cf81cd005206441d9840905d232cc6588cb719320f440fd412387f6017207dc5750ae2254a06cc0a900ba036405180a707fa102a06cc05d0152036405b83f70e02063a075c3f701721444290871f0a7639a40e685c304690366054805d000e036409180eb0e32009c1d9814681d702a406c805d01f606e40548511000e2a2c135805d065e097c00c80eb1bb903ee133832e81b302a406c80190b1e01740c483e30a22069c83781a9065e3f9c12f851501f6431c3ec8e391ad21cbc4c440fb81f63ec47c384ee81f716fc7d88611052a3da43cf40d98152017406c80fb00320f8c28884091fce14542c785bf0b763ee486340d98032036405441a780ba02a428880e88313001c38c8011036a14441618267218a365c10182328247144400386fb110614da074c3fb17d103262728818815302a406480e900ba001c1fd8ced08b60624522848701a236ec44180bb001e14ec2ae824d15d902a602e80a90a1e08c409183fb1bbe3552091c05d019202a428790710245051e2068489028e11c2054c0e9034e062c00c80eb01520f0c10885950d7e18f412e847303e909762398976842302a41e18211120e0972054c9070032139416d826508e602a2132c21104bb00640758e7a815325e45038941135a02a447942118b4e16946d982e283eb24fc50088f11ee626aa0d3c90701d2069c0dcc4f10785069e241825c824700642c782b5024506261fd84850a4a12942e5412387f6001c09188590a5e0a5a091c3fb000e069c29e40eb8ae206e2064c0e900ba0324075850f1fce08c40c5912681d703a4075812300ba0fec07484070a2a3f9c29d85010421048e0c580c980ba03a406483fb1d62143c7f3856b0612449a064c0e901d6048c074805d07f60624676845b08f2032400c858f056209ac0fa82e08313048c07485a300ba00642c782b104d60c6422080c905c20b4417b864d0c9e192c3b486371a0e11cc0c4842282470174074890704ca110406485a30032163c0dd8123056a13c417083db0522150c2d586e70c622eaa132c05d0632048e1fd8ced000e081c2d8818d08b62bec09180190b1e42dc15a83eb04ca0c32211c47711190c6624185a309e909ae278826a85c316242dc418985a23e8426390628283141442940e980ba0504074818387f6116c750818902a6116c85b8dbb1f7a0eb4211846e81d3017400c80e90a3e18e43bc818307f60b8429d824d05cd03a60a0805d000e03a4287866b07f61762074c14100ba03a422083fb0926062c23c80190b1e1f6486381f50b9903a62ab83190aaa12dc26b80e88aaf05040c584090aad185682088d88aaf3a4435e8d070ade01741fd8141000e16ec36e851508f214ec8918d91031237e426f8fbd0aad17666ef81848b9b1cbc2aa44b7803212da27ac90709e9170629d8d8909bd155e234855d0aad151e23b8473112513062398fdc894b398429d448389e20f6e2398477111505be1ed816e8813006427885c08537152c259414180ba001c241850f215a2d345fe906f064a1c340d48793028200641e48fe70a2a0fec239847711263ed46b4844105363f721e4c47308ee212a0a0c01902820f2420490691d4a23d2204c4091086430c41d440984e2438c07f84b9088a151c28288fe8793230445b88b9088a13020a0c14120823ed43188d4d0792111420484a511310f2683490a90b55050600c83c91096214c42685a502810f262049069128616941e444a58b4a141c2e844838906129427884771079129602e84f10b9a129482083fb0c5219346e9829b0ba711dc43844a5888212922e6c0190a7f11dc4274483920e120c2dc84f1107a14fc1388d6501f21efa2dcc01909e222ea2c4c1bb003213c48b4884f011a2dfa27ace7b0aea13d22a1cc2d02162ee2241c48309e2187429fc5a70b4a2632241c4830b4a17446a6801909e245a46d8891c89eb00648b48e8081932d0406444b789e2255a241c01909e22552171c5a70b4a264a0dcc5730aea252a02ec1b9090614fc24184f5037201748d282e309d612dc4b642e383720b8a241c4f500b2120c0dc805d15920b8c23b85890a0a150a2c4c1b909d627a22a1c5d11dba35342b08eab0352449229fc2c70a7d14768d186be8907120c28e82c7037214fe75780be8a3b06e483384eb09ea01640dc8019126a27a444082710a0a042225cc47501fe400a25bc9e911ce12dc4d142a78ab60a9a25bc1f319fe0b3431d448383721f1c0dc84f505c6016483380bf1f6a06a489284951aee100c0d688e285c700642758934837306e402e849d18ae0b8c28981b5225a163c00c84b7056245d42418221060d12de25b81b881b3163c06c433d83923a820dcc01900ba001c5a682e317fa41bc287858f02ae294c2908a59067a06e461c81970bb10f263fe83c904be174a02ec4f50032017223fc5210a75048624081210b91005e00b8ca7164e0df459a43e195fe06e2039c4050e1211bc23f807285c3001c16fc5891cc6147c31c877905c20b7c13283e10a75102604680ff00710b8e1718019000e2d3483781a90812147427a899d13aa24bc25c82710a7e406228ec2e3081241bc0d48bfd000e2d3428780190a3a113c2228a530b7224c458889de8a7f077c31386331a9114761718bfd064a) (q (ReplayFast.packedGroup 6 0xd620289028043045c01080350fae11344a640358042045c04f88128043045c2c780210fb2038401080e9022e11043e88449006a1f32074c1170042163c3ec811708820084226845501c200d449840e1822e0084220805d01d23a8475b80f7064a3de2010c0e1022e0174010858f0d1206ae2ba85930d7e18a482040e1822e027e02e85750b261afc3148441174e015607b8ea0806b0cdc32384268043038408b805d013e00842ba85930d7e18a41388da7174e06a401a8c2d0a26468c3d28f6508223e343d540358aea164c35f8629174e369c35e863304e201548d18034804315d402e85930d7e1a5422082711af603dc21783250e9606ac01091a3046b1e9c22487a28357468c3d4409f81c2045c02e809f089a114c2ba81ab1111027e08b8455089a03842ba844100ba164c35f8629046a027c5d5887c813f144c04f423580ba15d42c986bf0c520ac46878325205210ba0d5c2711509038602e8117046a29a42ba85930d7a18cc35f8629058e052c1388eab174e015401a85d70b4a203c20a85050f0d00d601a85930d7e07042d284991cee343c0d586b901c20c442fc8e2a846b017408b82350aea164c36486510d7a18cc35f862904e23aac5d38131051a075c17c42358b1e045c53490c6822f017408b82351256098c13b88be84c7017408b82350fae24ac2cb86c90ca21b1c30486bf0c52098c0a0885284c7045c11a87d714d2129c4a14235822e08d43fc805d0aea164435e86330d7e18a43f482cd05b508d6131811700ba15d42c886bd0c661afc3148235174d098e18682b700ba15d42c886bd0c661afc314811700ba0b6c8208262861b43ac02e85750b221afc3148fa5022e29a41088a00856f01742ba85910d7e18a408b82b72082237215bc117056e43ac4df42b780ba15d42c886bf0c5208460d88eaa822f017410881170f96165c3648651056e374c3d942b780ba084408b85970d7e0adc8d1879c856f084408b805d061a43ac3e9414185f203e42038282822f045c108814084ef231c2cb414184ee01740a085970d9219446e988b7063222c20a0c05d028209dc2cb86c90ca21afc31482b71b62374c45842b78b2e1af435f81a9035a051c83788bd116222d42b8849b00ca154445c8325069a199a13bc8b300ba165c35f862921fe245a0a0c1410b2e1afc36486950ca245a47b38dd3117505061868926822f045c02e83a70b2e1b2432886c70c120d5c10881410b52401c42582f901f210220a0c05d06ae08442d283c91b79045e10883570b1e0adc1fe85a5028201746de85970d7e18a48a08845109a01cc0c48db51b6209dc07b81a900ca3f4c74f906f06be348408b8850828301742cb86bf23460502204d03d080f078c09c43fd84220d5c02e85970d7e18a4186884f01f23eca1d3c3570422017442380f9122e41545684357a1d6084402e8a69061a129c49f430d8932140c0d88bf485b715d475585d503ae418a12ecf850ea21fc2108c57500ba164435f86291d3a163c108805d056e41bc287869f04b90a5e0d48da684bb333c8358c5b18fe34841ab421180ba0b6c1d382110aea164435f86290d7a18cc14b8bab1f5a1f92108c2db061a0e9c02e85750b2209c435e86330b4a141473d821105160b3412e430d874e0b6c02e85750b221af431986bf0c5209c4534904911f61efc8428bdb1d320a34165890b038a18e448242db80ba15d42c886bf0c520b6c1d3830d0fe90e9e02e857507f90b6e02e85750b221afc34a862905b60e9c30a42db8aea101c3fa8a6905b5101e02e83fd8b220fde35f8695074f06c47b342db85b626d218cc0fd1b950c365d5887085d3104c7c642e38e861bca170c05f13a90b6e26b89aa856322545d58818852f1ea444a887114ce218214ac24b09fd02fe05f8aac811f02f404741218abe0482148c05f13cd09ae0b4847a84d3092c52a42658aea197a131c2cd119908d607c889910ea299c4324225844a111422987e2844b1f84226897483931154224881c829f07241d980b71d7a053a090c565024240fa00dc0b7003508462399082840711dc43c41fb825e30c20fac73d0b9106e623b8894834f11dc450419188ee22920c4c45b1d6e1014688833d06620eca06cc027076501ce75080d900e5048e239842281d711dc239888e81d3252422687d281b3039c2f840a984e212e202ec0d900ba15b41a480a880bb017406c81230152144407490710816121c67640e98152048c38080eb0a220174197826915c203a20a3c33720d503ae05481230e020364288805d211e0e9c2b680190b1e0ac407582c70312148c20482e909aa0642075c0a902461c042c7801905620364288805d211e0e9c20482e901d6051c2918191044245d20c8c5111c5e32840c881df18e1051e65987010a7617041318dc51b122e4c63881e116160f041db83971f7a3352075c0190152048c38083a705d20364288805d211e10242c782b118b2069c00c80a902461c041d382e901b2144402e908f0812163c15881471c5e08945c98cb301d6148c29081cd00520ecc1db8cb0828f02a426980d881d7006405481230e020e9c17480d90a22017484784090b1e0ac462c80190152048c38083a705d2163c15880d90a22017484784090a7609a40758147034f076c6384197804e2a5206cc0a90246065c1d8834901b1065e37780a88323) (ReplayFast.packedGroup 6 0x6ac48542038316080c0368f590a41080e03685c70403241c0c59143107906de0d88b6a81d330b40d983d481c315ac3b884051d6e29dc0db406da0de00d601a806d01d2162c54484810ec101b601a858f0a1e055c892906b07f60ccc19d84a10a6a2fa41f781451a6900d6074806d040200d4287856b0b1e0b942d980e10592051c04084ee828f162c73182e504da02ec37d814187fe3ac201ac201006a11040394035806a08040a3850f00da03a402e858f0282080c192907304761644362866522820e4444342038476141445689991ed220c201ac2010a1e01b4074858f006a05068ba80e18572038201ac201066a01b402e823b028e05047c7823b0b221b1435186bf0c7a00d409d84770476080c15a82f505f6145c7bf82eb059e216a17dd14510c50bd68a2885e856b45144324203840621d20a0c201066a01740368035027614142c886c90ca21b1c30486bf0c520ad455a886502821fa215ac7f912c63da443a4225844a1134224880a844b1d8c410420181d2009c11d806d00ba08042c986c90ca21d5c860911504490806100906a846314145574201847601742c886bf00da08c410084c101d6151c55991a310b9080611d805d00da080415a82f51566283a17ac50512f508c611d8473064a164435f86770c7a080420c8d45056a10042a782f505f608c409d912e85f73e5444e42f585d2217a15ac50510ea0ba44d742019cfe1cb42d290a905d222b2036c06d060601b4074850f20de449448785630ab61b3c6e3406d8a2603a4036820119160bd42a1420185f60c14074856b0a1e41bc10082b4860b163c0ab8b5100da0bec2208f8106790bee2c78a7900d90ad617d912504d20d2a100c305040101b6152806c846311bc85e846a80db41bc036417f829e3a7a036d1a516a201b47c0823081c312f40bf80e084630cf42468e8a8403143c8ba40f3a1b637b4150406da34a143c2b58d39046203a425f84a10402127c2b08027076603cc28d84c5002201b415a4231a34a143c11880e9004e1c34826850f20a613140388201056b163c2318b8307aa2f7c54981e3178508d623b823508aa113443e4231858629c411b40e981d23abc162802083ef0ad462d40e9846203a422081f7004108c6074852f0f2d03a601080e914f61df4837890f04ce07442c7855481d30174837852f01d241942c886bf0c5214b423b805d0b221afc83486c10aad03a61188445089e1104074802103ee24c2118d06f121e0744010858f0462099c53d877d0aa90ba607f82e8846314bc07483c920de0174836823085d31cd474a8590846308c435f85910a8a15c425c8850846318a433b892d083241ec41a41f7a0de143c1fd8231224a293c6ef85350e02156c2ca852b03ee1ba42c440e9a0de243c0e8802101d201742ba85930d7e18a41388d7b01fe4104174826714f61df404442e98a0a20fa074c2710aea41bc297805d01d203ac09182e91af503a629780e900ba15d42c886bf0c52438c33b912520d60c946a28f8f054e2272074c02100ba163c227844501d21ac4837850f07f644943808fe7092a145444b84cf107516561fd86f68b132da45ad40e980ba15d4074455f81fe3dba2abc5d11e0216944bd4555856a2c022a8c5751af24102297c1470a5e0084152c50f054914be02e858f056a3b842974543830e2d7a297cc5b1946078c58c414f8dd6053a1e3c477078d14b641c90411095146e04b89130a350e4644e87b111520d341c845219ada1af42b785a30a42241c6df452185b60f6c350853e8a27143c11843b3864605f40a480b7076513fe0348d41046505860b08df689f3141489e44f58f7e113447d44ef831e035c538822c89af283423a88aa899b432452243a588ee229a079c0f307663ae405b8ebd08d5006e00d83a502f913261f485c4881b0d3420640d981b24202263c08b176912de28484b68623163c1888b66898b244c6cf44b78a1a242a253c4270ef63692115c4731f810216042812f04551296772916f0a6912262f78d1b1c05114e3ff832d1005006e85e801b1c911056877899a8713125c2668ec1095d0bc617890df059e0b4448d436d88a60db20fdcbff03f62d2a1c3c08d22050e061c48415071a0e041c38b2a88233a1452f8cf30821075e54081d715050e2620a838907060dec5a3438996620e246714415882a12241be837f169512265a1838519f1108e2118ade890b31ec0998c0e89072b941b48ae288f711ec26384c9198d11ee63a84c519010aa61548ae5098a2bc2229c45315d20e0c642445387120dec571442398ea0dcc63c441599ca337c1c58b2c8827104c7a08ad503ba3152209cc6d163a3102058c41303ba02c2209cbd1025e3052154c4c705510db65758c8706fe324a107caeb190e0db46464017802e083a208ca5f1b0d103667b8ce709f2327a205c437198d102671f8ee51fe9101e1958fcd0e990ff67a58cca874f331c64084c919a50e3e30b81ec86af0c9c1c742f598921bf422486f48407080c17a847710de3dfc439430d861a26aa18cca17089a20a2188c45508922062186c44513690b6e23b8860804f0b942c5848100b61cdc1f483b30a5a009c0a442b793ea11d444a42b1880a00d418b846e851b3b4c3828b5484c716a47f49009075e43ca090c54b083d045e2888f1081d309c439140e18b62338204fc1210acd))) (q (q (ReplayFast.packedGroup 6 0x14440ce89c50b661c6c39c882a85030a047e7862f0966048633d8120883311cc316862f0d3219ec259854b054e27ec20c43a58a1a17420cec18b132a13bc486850d074a169c0ce84ef121a43fc4ca44ef932a0e94415871114123c5450d440b99a2102c61344eb96ba21ec07c87fe898f144459b420d810a083426344cf8026396a03cc0791c9912ae0d881ad121112766d085d485ef16ac6808dbe852f2f6c01a423f97b618dc0e6c64f05ed069624e8585208e337405c8259000a3e220a3c6290cee12aa024c11b006b00d43b28147133e01244fc8930810f141c27e4049852e07344eb850f047e238c4b48285006a01244ec8765168a14542938fd7034a276c0e2849b03e6021c2da84cf03d22b6a11fc23f052f27740a3899f00922764275829701f5101e0d480fa806b00d447189df028e267c02489d9035a25a46d886270c6218cc3648407126235d456589dc880f0b54532403592d2277c11f89dd039a275c02489d909d637940d48034847f051c4cf81cd13ae143c7d74147880e238c11f89df05e607344eb8765028e008484b89dc895709fc2a7900e880f276c4b482eb84c2021a11fc969009208fc16782eb21450f8617d86e485d701244ec851713b507360d889690092276424b8db10c5a1a64274804d8a1212ba024c4070092017c4ef89d7009a14544ed81cd13ba15bc02e83e105d6164c0d486bf0382422c0f78aa7133e0b3c4b441cd8092275c4ed850300b216140e685d11a9a3d5c4b444078092017c4ef89d711c6101c4988fef0c4e36ac27789da880f238c02489d700be277c203899f09e23d6425544f189e212ae6ba89dc880f238c02489d70366017c4ef826109550126026851f093a277c20388e318ae06a4024858d0a3627740e689690d9a14144ed451b809200646f28968880f01241028406839b11cc64889ca809324c4026852317fa41bc0d4851b036a0734024858513ba01746d3451b9262013428f89df0af6276c28a88e312d2156416a8dce89eb01747c743e193b612a424c850300be136c4ef404d809a0f844eb89db0932140c0d8805f13be136c4ee8d75133e12ac12f82610a6e144447144db80ba3cda255c4f712d10f86026858d093a2ff426d835b203d01363b284f5169a2ff4287906f13be01340d4851b218a0f84255451b9262267c7ec901889eb275c25c89dd0b0a429c4eb893100be277c4ed90c511c63fbc3138dab09df15644b44087835a021a26cc2af0b0e0ae209bc55b0ac604dc67e41df89b213bc59d81df15c913be0f48a6089b332b458281e118d513264f589f30a2e27ba260c0a5014e035425fcd530b0643d225ec1ad11e110b6081842c89730ba401044b780ba3d4224fc1b31c9d12560d98273213d028e05280a305cd05861148160891704d479e813317451156246908108d50c861908fc488a704540fd8453026204d455081df1539114e0588aeb03be2c1a0fdc1fb026204d4558444f833e3084116442b995610aa224ca6d1fae3572222c1c502362e8a206c36106be029c8b543fd8b0e167a1e4c3c906bd0f5e5ca8a7306e62e5a16ec3fd162d03ce2c582dd01e61cca19dc55d0675020663a83d718f9008e056802306c6001c04180810f2a1e443c2840d0ed908ce7478dd7046510ce13086ae883f11cc4e944078b1a360a200c8ab01fe283213dc05f134d09e62b2827904f61dec214803d020d083601c808b041a2f521e4c6eb14e90416082833908590ece22e8d72872303f4203433d8b4e16943f4433b8ac2159487d4335867e005a199c34d18c10c3605a80b70a5500f601e8af6860b1b2c26442f580523e0a174c18b04c909b60dd80fa84cb017404f81a92335027e2e3806d04ca0bd400c809f07b611dc01388a5060a35b204fc2f5013e00641998b5704d9027e2e3806d0b4e027c270426d80320ccc7c785c700da009c50b409f8b1600642e3806d013e09b2132c265003203ec03685c710e2174c199914305d2270c2c5809e84cb01b407d85c7136a21c4132892685d326ac18682e8866701b42e3850505ea263400c8a15114209cc2b98d7b01f22092182c6bd1a0e1afc31e8861228a44ec6be42fb8ca24452132c2650fe90a9e196841e813f15b420282a7013d0bd607d802085bf11cc23b87a485b7203c193880285930ca42294265889a099215ac1b3011a2e12155c5cb0d86366a151c4290ef64584213424789d21a3a0fbcb030b3503c613d80f082df091c0b741ab88ea10ca00ec24d003904de26c82aa81f701740c581ab01f604b65e58543218903ee0d58b8101f606c42c781f681f706ac01381ab026e0b7c03681ab01f604b415182b5035a2bd42208b70856b20f427a8b770f7d0a8e464891d09161542096c3db04da0ad4151812d07861542096c8fb025a23c215ac84f127e04b44a442a3907a222c44a84450aa109b643089771302111417441ab80ba06aa100c32d200106ae2e382010356062c0368713114a064438884e10abe2812100c18b0401006e2028189029e006c0bf42018b8e06ac036871107b630b46e687e510c22c944bb41ab8b8e062c03681ab0402064415188a5121606b425b80190e8228f45bc88288403062c03681ab040200646b686bf0c5215bc2d1850d1b7e43fc16d4201803208020d5c05d0355080e5f78bd68357163c0d581b103ed06ae101806d12ae) (ReplayFast.packedGroup 6 0x2b7c06280c0806f05c4065800d170e00dc6cb8011029100de0068155170d003600683af017a31f42478062801b003418d8d1700c500ce065866c801b143463a8c7b00862f24003836500c602546398c7f082e0034607848f18fa10c454f86590cba17dc342811908b230d400c8e6e801b31d418780431792105c02b803300ea001c06580dd086a032463e817701c63bfc1a9809b08f64484005800d0bfa180c13a8c670caa1a1c0c980370e921162071c4170e7d03265528d37153d02f656f80bd018331ec63b804317922b7c0178007018203c463c40c187ba2b7c8288c7b00862f24017800718e60e0c03385dd0cae2a7c0ae8c74811f0c5c0ca406398f2032463c851b01c60c540608c7b18f2010c5e48033000e018c63e83cf0b022b7c02083970329018e0718063019605ec04180071552119c0478c3481c703040218bc9006631e463a83cd18f6001c065858105b22b7a060cc79018203261e08c728183030406583a300e1030663c80c1000e2b7c1e08c7301922aa42f283b70ce631dc0718c75079a0fca071c3951a61032663c854515bd023e0218bc9029a037c2ee85df0c16176c09f804317920534065816902ce31f463883e704a61bfc0474095862e01041d08194809f0a541834043809e02540218eb70215013e0278c79019231d404a8c7b1a322b7c1bb8095009e31e468c8adf00862a645c380c918ea012c63d8007155217742f185fb0d0a038c207810f01ca039c6078c35086a0822071c09518f6001c8af84fc809f032402780ef012a0fc407183ab1f2d03be0218abe809f103c63a809518f60dbc1e6800701de00d422b85a1066e1a0c63f8657009e0d52064c0c906b631e2064c111170e0edc06441118196010c72340958222124463c809518e6109404a8c730086032c6028f97170e0c5c28d41118086116c08540958222010e524815f170e032c021809482f719b456f408f98ce023c634415f9b76052c0a98c3509fa001c0b2815f091e124463e8c7b10ae17f4306916282bf2b7c63c815f18fd05860b280070bf6182c2f48d951db608e4169828505ce31c20afc165000e0e2c55485dd0c16458a0aec3fb1a61056e2478c7c824f26dc27489b4823f2b7c0038aa9060e0d440488b868013195c2fd834f0012047a088c0cb0782391c5c340f1879e1602077c431086a31f46f88c0e81c7032c36840c99f7a31da04cd18708b101f61bb84351c022aa2027c0c9103d001e0278adf0a5a001c2488c78809f001c63c8251000e31e400fc48f18fa31ec68c8c730a1a0e6c63f8c75153e196432a8dbb1c122f2482e8c3c800f032c027800700fa063a003c00700d2007c63a8173181e05dc63e8437009e0fc456f8423090a04bc5e4810b08b600d203ec04f000e061c3be8adf00fa362c04c8bc9002204bc0938c0e80fb29240658007009e061c3be82290872089c58040539492014c184830680a7011c065807c809f001c029815f019629242d9804f18e6011c03ec6d91d962c02027c04f000e29240af85b300a62b7c062815b1792055461a80df0296007c63a83cd00ae07f40b08c671602364c00e8c7080a701a4003401f800e01a4003801f0c8a2f2200fcadf003e31cc029914b009d014e56f812f181e05cc095801f18e603bc6f4805314920cec003807d07e2032c1ac80f109a2034e37f853a80a734c4027c3b518ed007e0038a490c8a2f240978135181e31ec0b9839519ea04ac076833b1a6211c2003c52318e6007c00380b7009e2b7c2428c29170e001c0bb8c7d009e007c607852318e62b7c242812f179210940ba8c710a5e014c0608075149231fc071810b02ba1352027c52318e6032c16c4007803e303c297852318e62e1c1f880cb0542013c63d848502622b7c5e485e718fe0d941cb800718e2093418182ef02f6063a003cc75086a001c02980c100ea05ac0698c7d0eea320423d82170cb60f62069c0c100ea038c069851a81c7320423d816e809f148c639852f003e303c0298b870182032c5248d2115be04bc5e4801d18e204440c7804f029605742468c350b6631f407183cf1b26319c124821d03fd04462918c73003e303c6908adf025e2f24212804b03160442150ca49003a0a820bdc17b000e31fa00fc52f0a42155c2aa83f108462e1c0b98127003e04ac0658c7f00320edc63b855108f6137c75f89ea8a4305cc09380110a41155e2aa8b870a5e05cc093801f0256032c63f8019076e31dc2a8847b09be16840ce45559bce2f245c3852318e6155c1ca83970aaa31ea2abcd310a35155609a8ade8aa3093c1f48e0a8a8b0e2c63f452f98fe032c2918c7305b24342296cc7b090a04d46f38bc88a470f045c341398c0a04e21e8c3d1079e32043ba8c7c8a43032c691451f80d22e1a286c0cb00dd03be0778de881970ffc63c80cb170e143428dc3b718ed14361ff8c79014e0f048288c7289fb379c60744f1986a03b460744ef80323b22203c4071b610b362c28462833b2654166819c8833169c2d586430d9a06a468a8e3d04be07bc263419d921a06744e282eb14590b3620c82cb033a27144ca82cd059e256456e8a2e883313bc4ca84f1069243ac51183b1141220ac8c68db50c4e18bc6d5867b1c7a07bc26381a90f0611cc2848b3f083113c62778a0909e2229a277c56d09de2652278c4751436265478a882a89df)) (q (ReplayFast.packedGroup 6 0x44942878ea90ab6124429e856b0612429c28780071d52124429e80d70ad60c246ef901f20de00747568e52809f15dc79840238aee15f450f400b9f36173a003c00b1bc2001a00ecae7031e0b942954007803a013c005906f0a1e15ac1fd83f90a62123c03684bb20d615842ad84a106ba17140ab80230e861bfc09e813703aa001a00ed01f001615ac00e850f001612ec027906f0ab6093c287856b04d216641a5817703ea0c32027c2a50017014c027806d0015013e287856b17ed002e289805303160634037906f033a061c287856b00ae002c29c83f9091e2d4417e8a5901ea2c046c7804f082a132455e877300ca4612027cca518ba078c58d400b80a6144c0c6806f00160964580400b80a6061c837805700c623e4289852b07de062c1f6818d00de2d4404b8d131602073c0098025020e37a4027800b101202144754063815602b42954057831a061c02b85430a4e14943748c1b01e5015e287856b05fa0aaa029c50f0a6e01b483780530a4a149c02b818521d61d54398879505d61d7202bc14120de014c287818f090e05d475385c880a7144c2878157098a0c340c7405188ee0e92027c22d05ba0f5c5fd804f010a01945488b291201013e8aa87ae808f233c48a82cf11bd01160d881ad1215010e2558a46801b06c4006403b80ba343a01bc585214d00ce3148f56806335b435f8629080d00be02e8b568057097c27b401f9d861a74318827d0a921d6a006c1ad0f7d002e5dc8bd903c62a1a003c19d0416001a004c01f227e0e9a003ccaf196900060058c73000200cc1c98c79001a31dc1db8b8714e20c540238007003e2b7c1b28043179200bc06280670bbe17dc0a58a6f186a037c080840f0011002e0198365003e2b7c0068c77000e29241da8c7918fe079c61e802b0bbe2aa408f8b87060e0114005402b80862f240188c7b000e007c56f800d18ee31fc0f38c3d019617dc1dd8b871c4a052c0aa802b1c5500c60198001001a31dc1cc8395006231e2019c04f18f2000401d8005002a00cc639800d18ee29241dd8037170d013e0068c77006600c201dc03318e600040068c7707be0ed463c403380020c5400283eb208a36140068a49006603b4707833b08e100ce00083eb18fa007c1ad8c790796130c607803b00660c1a01dc01f15be0314640800d18ee01ec63386f1048614646db4033990200041f58c7d003e2b7c06284c300a2003463b807b019600cc0b78c70806702dc05c83031cc217fc10c821b0ef208ca00fc0010066007c63c800d18ee00c61da8c72803f094400f4001800205cc524812b06760034076846e8013236c1a3400180862f2460780dd001a31dc63a83d3000e000463c803118e60eec5c380090e06018c0ad400980862f2406e800d18ee0f4c003803b0efa29bc696814b186a31ec0b28369086a38ac00485f48063303c0008c7918ea013c5c3848f18fa05b40298adf1a4231ec21a80431792003463b80072242180c33080312265014e0068c77000e124403e8c7a809f303c0008c79001a31dc63a83d300862f240038a491532055461a8165009e31a468c8adf005e030c029849118f5014e1bb843500ce00242ee404f9532011c005c21f0dbd00060218bc901ba003463b8c750626015c03d800701960edc1da8b8718e6011c5388e6b14de052c61a8165009e03140638adf18d2348410d822318f6319c61e84350002064c005404f82ca010c5e480dd009e17f4306813e809f05941f88043179203740068c7718ea0f4c02b807b000e44840e3843518fa31ec0bb8d2115be108c017806700a605842ee40379cca19a42d9403186ea31fa015c0df186900360068491005631cc0418007019631e40478adf00a2031401885dd0c16020401b8c7507ca452c63f804f181e01d405d86cb00fe058c0ba8c7d186a047463883cf0db60b4c0a140758196001c0418c79011e00dc63a83e52296013c607802b18e62b7c01885e1016a31e456f80c500a2032c03a8c7102d6384c1e887470482319a03ac25b01a5013e0b9812b009e382a01bc007005631cc0478adf006217840628051006e2e1c0068095181e37a40768173002230d403b807902d201d203cc3cd0106032c2f6823901760fa46408079047a319c7788c68812b00340408007005631cc0478adf006217742fd81c700e9020602180811791023e01b851e80c7071c21b86030cc2390a015c02b170e00de01b806280eb123463e403789220032015c317001a010c5e480070196011c6cb814b006e2b7c017807506ca0e7c63c80c500ce177c2fb802b068e103c080808181ba037c278402b819639ac0da802b20a2011c0658d9707ce051203ac0470196365c735831706822cf42db4037808e032c68f800d808600345c380750076020401b8c73072e023a01bc099029600dc61a809518fa05a40218bc901be31ec0038e2b0bea182c09f4099801a2e1c03a803b0196365a040c00d170e01d401d80cb1b2e025463e8c7b18ea10c40408043179200dc61a80df029609aa03ac09518fa00345c38c7b075e292456f80c100ea030c63c8c691f7a391463a83771cce10c40218bc9000e2a6404f8c73082e026454f4095812a005475c4095a17a31cc2328043179200dc61a80df001a2e1c63d8007019629246cb814b1c5617d43058197064604fc0b28167181e31c414e812880eb) (ReplayFast.packedGroup 6 0x1f42c986bf0c5202cc00380bd089a36d404d40bd9b9a2602059c319066e089203ec4410ade08ec1f180e1063101e62208eb7064a3a8407b85a900ba12e405980bd1ef201f420287710882072450c803505da01e205ec44d0ae62dd404d407d80fa08d205ac007062101f6000844100ba02d42b980bd1d423adc07b8325066e0304061803b013e06a46d3853f09c601f2061c09f035201740d385a90a8103061328190817b02f400383da817b000405e40b58002110405a8007056e02f62d4809f01d6151c0d4849909b502d675b833704ca06e2057c0bb091602d409880ae817707640eb81e303ba2eca05ac48b1e7502b62d58e1b0c624662055c0fd1629028e13886d7174d026e050809b01461dbc3e490950fce11840e2800707f61f9438084930f6a13340308c008147028403a809b80561fa404d80010fda028c05083291a661d2c23986930fc2341c353845d080a098c05540a38142028c05687e503ee00ac05a84ed0fcd02d60518cc3014102b605684f3005502b605080a31c3213a43f340ab9c2e1f9a051c09b0fc213a43f387e30142385c2208403067a08aa03cc56d0b1a01e2050c0070fca1fa43f5850318dd026e00387e4812b025404d87c3093200ac28084a9036213cc257869b0cf602843de802b1fca1eec22e84a71c2e0c741af40a1812a026c3e184990a0200ac27981b1095e1a6c33d84a903761ef47f287bb08ba385c19987c0813700ac04a87bd01361f0425284e7069a12a40d881bb18c1026e04a802b0b0a32443e187bb0a060cac0d884f30e9e1ed204ac56901360d24254845d0129026e254802b067e0ca428881b109e6026c62f82211c61026e01584f30952026419f83290a2214f465e84d905ad02662b49130810f06c414186f9024218ba015c02b100d020668a86cd0b56097c0d48643192e08ba015c0810a2202640158e30810302043dc8087013212a40d7805f1016145c4028585014235d43e682710136427a050c4a900be202c3dc81af0fde44243ef402b810e145404c85690b6200ac003805f1016145c40285850e2a14dc29a8e5901b6448c125903915ae1d12015c0810fbe0b0c3f785b1010e145425481b100be202c0158536810f001c02f80311016021c3f787df0e3a00d2043c0990ad244c4003803109321ee404387de8137324416440999012026c04c805900be00c44058503096d026604c880900ba1bd402c8157169a20142b88b328137001c40491a1006102663d1880900ba1bd404c880b00be2d3440285710a3a164a04cc7a300ba14746b64097800e0256151855d1921023e7ff850b093d02165a4844e810711cc15340238ae2008a040c007006101fe003805e80fb00646b6403192d601f403f8933006235d44d04031810200c414882cf174a2394320841880ff0a4416a8083134202143138db10352023c31a863d1c7a07bc553807e811f02143138db10352020c4d0829105aa15ec1398289038606b4472826714f6187c044408585220b5431980351476200a041c291010618a432691148107200c1488fa5139a1c9401a4081852221fc04089a1059e1ce4401408190fe01f41398291010636c43138633010235d4499857b05aa0a240e1912d0376200c359826701f20452040c07d010636c43138dab10fe09cc0408d7308820ecc4e681ab006902061488933057a07bc553808111c9020e43f807f052235d449982d503522a9c0f78e3d0c7e35345d5880280fb0a444f280a1003237940d4809f0522279405080191bca06a403e80fb134101fe0d688e480fb0a444f2856f014200642c986c90ca21afc31e8de503520b3c7cf8dd1093a07bc12f807e80630a4401889a100fa2794050856f00321aa42c9407f898e239203ec2910062268416784ad1d5a253a018c07d0586469c03e829113ca02842b780190b26379401886bf035218f464b8aa680fb0a44472807d11ca01fc499808193c60a442ac90870c7d01fe23983b3139900c614882d512660064018407d93ca028400c81ad1bc901ee5fe906f14960c540d2407984f2159a03bc1b30932141c13981f31b62427c31686250d5a0b0202dc1a9013d009e0d882610eee0e3a008c3290a1213cc0d884b504210006331800080073cd420e400180022a242408767004d00065448481000e000457c810d14fa11844c88f290812124414c805f01a20cd2000c003004212040ce807702ea01e402d80110aba11a48a582e704ae0acc89f800080f301dc0ba800304b60b9a008c17500060084240805b0aba154c234903f229639bc76680a31dc60b9c05c82b3031e00441a4840b10da240203bca89090217242e5855d0a4a149c234903f030a0362008c15505c5000e54484810006061c53f818d1dd202ea004c9870fd6046c48f40038a5202dc05380b9025a1204399818b0e6e025c1ee83e907ca416418284930b96157422a830106060094008878b0012000c03b400980ee0e8c004407798722c02004c3a91546002402e819c80eb3fc426c85a080db088429b406785f616aa031c0ff1629015e2758345069a460a029c4730cea3d141938034803b250482088f28017126c0434007800e143c2b5800b092214f46ef801d1aaa08842d9401d8a1e002c24882fe8017001c287856b0016123c103853d0a6a0c2426a822121a9002e287849307f628dc0054007800e)))) (q (q (ReplayFast.packedGroup 6 0x67400382e9142500660ce84b9007a1afc34a801903623d9c50c40758a12031a026c007135606c403a89b1015e248c01e86bf0d2a001c4d580a5135a139424b804c815f01d44d88007135602940db89ac80eb001c4d581b100ea26a43f88007135602944d684e9015e14444ce84a500ca0d346308489167502be00389ab11aa02944d68c2f0d3a18c488040a5814a26c400389ab135e008402e80a787ee00f2052c5851fe2267400389ab09e606c44d7800713563d9c34e86311b62257a051c1bb013d02860d8801901421afc01e40a18d2a18a47b38db112dd025e19681b10a1203142a6854f09663e7404140938a161d6a048c45d0019022664884d90f11021628282f680fb03f40a3407995de2cec2658b4e80e70004515406b800e13e200dc007104e06c4003882700d61ebc417820100362052035c06b03161fea035c06b000220ca035c0a100d61414417406b859e09cc30d87c500e611cc035856d102901ce2d1806680d7144423b871b0b65015e2d1843280a725c462389a4807b006401d8596802b06c4141401388b600f2008c2e909de0082006c18b001a005404b400d831635cc7078e17002a003471f916f092500360858015002235cc00683450246004c02b8ee100a5015e4e78b391269014e032844b1525004e091834500561f544088271064e110c801400d802a00446b9805307e2003401582df00e60d34276905300d60744519400d9a3a0054029809d021635cc185800d1692015a006cd1d02160054029809d0616004c0088d73014e067c042820d07aa2efc003800c80e7005404e84110055004e68e809d07e2042c0088d731b5e033c54c8d9700260744053802b05be0d34276807d038a01ae1ab87ce80a7347408580151ae6014c034806b0c1e13ac185809301461d02035c0690216414c60281d1019a015a029c10b002a35cc02990f720a60744039806b005501ce68e90f70616114a029cd1d021600540088d7300e6014c770860f014e0c2c579819f010a083404440539a3a042c0088d73225a2d243078053088a0c2c497844700f102264708b39116901ce00a802b1dc2183a029c025068a071408d8c1116e60f04609404b83b6452200ac007002a063405e40159a3a0c2c84a8d730ad2012c029801505ea34940444053a12a014c1b183f50925012e0e980b9034100368b48073001a046c0258431175900360d886e7001a45a421e84bc80af077c08a845300ad01e601584eb01622a4a039c1ad03621d64006405387d61ad2025c1bb175e2f0c08d91688073080c7f740119c2e02946b98d1d0316001c01c81a900e6071403c8b7b02522d24359809100220324185804a8023024400380390376062c359805300221e9c07f81bd101a0ce42154091814a35cc0c58007007206a403981c500f22dec09481bb16921acc7d38a8317a22e8c31681330d4620642f9824680e71f4403989490a12024203cc079037502960038039037601e468e818b000e00e4359881b112e03e46b98b4906160452048c4e90f1d00e601c80910da234fc26040919a3a35cc0c58039099e074405940399ae634740c58053000e383c0488301015e029444a80f90072023404c88fa814b06c427480bb109a071428480a50186319205dc4e9036203e45e240af912e252c50980f9036200e45d08bbb011a0a1c47e80851765029627481ea81231e9c40d881909d229ec15a87bc80a7062c6b9809103a2014c0e94091831602ec0488e251b5e0292053c30b015d029605280a7097d02ee68e806901670c2c04440a3817607440e9808500a7004c26e404b826a02c2012d19d01f203f442540119ae600d400880250fa215fc0e2804b0146034c029840d1b0a02ca029cd73004a1f44008857f038a012c05180d3006a032c03e85e7013a014a069c7d10892208416a809a819700946b987d100962e9c316869900220c9425880071031012e0c580250f4e03dc07f8eb51019009601a801109da062c6b98065009601cc0e28ee101ee35cc06481d1004a04a40fd40c995d604c47078a9c80e703e44264053979e2f441bd8bcc809700d400884ed1ae6012c02988b9035a0a0c003862d202e2522029cd73129a01cc141862d0d323d9c02940739ae606c4029cb511291012e008809904e200d42768065038a3dac00380728023062c6b9894b00a6032401a818b1ae6252c02983c91ee2062c6b9894b0022284c40d80650822012c0838b51112e35bc47e8c39035a023453540c9a1ee179c21740539036225c5d5862f0cf603e401a89f708a2014a063c0071425031623981b10a120cb414040c3826604d45d040af815e104a039c1b100e501ae0358d85070103060348e21046d02f61fd90b6816b001c19f40b3a2de0db203ec20f09060e0c1bb8c8280f301a401f81bc80e706b447d403b807600043ab80730a0a01e427a403b80e6110475b832500fa0004112856f007602d203ec4411d6e0cdc03e800106323a8407b805d017a35b422686bf1e3a1f9203ec4411d6e0cc475082b101ce0c9402584050ee215b4039805d09721d2c3af828d0d321b14000902c80e711044098ea11d6e0ac40a9807280f301e403e8007078501f6220805d00021d5c6b686bf038215bc2c78a79102600ec19283b9078a0efc27d851507f640141d68e07173901e6000844100ba3a8475b80f700f2) (q (ReplayFast.packedGroup 6 0x30e51482eb121502ce216807a80e70c9c00e405180e6228c0288a0301fe11d427c80c280a302cc4e087111212263c451801b01f236d46a680011456168c02840b3800202cc515407380e6031405989c0818b0bcc062408582960212062c18b1381030e77e898e8167263c1798601174a242401888a30e72209a042c71b00fd005e3c0848d002e160c2e487210602429a00bcff50b061724059878108c2007404280c31dc2005a061c78108c2117405a40858b064114390828f010902ce2488780814f0074003833480ff144403f40118022001c4da80b3014e161470b909513723244220801d018201341c887f28023001c4da80a708ee11cc437804d080a3ad422e842701ee00c470b832511ae0044047c1b3011d029e4dd8007136a008402e80a713710306279801c816726d40d88011016626ec3a48271124a00f435f86950a1221a2059c127002226d405980c1009a117475b8325165d030604b80b381ee3ad402680fd0fe500c60188348815f00c453b40a180621662042c031063d020e0188ed280ff00c42d9407b8062159a034c2731335017e0d884bc80b30164010405b8062408c0cd405983160ba405784e100ba027c0d48da712aa14fc0424013820a004a02bc3250652330400e4053865213cc3a7404986560072021c05b1bc900fe196829b010500d6230800c8063010c2b585af0b5a00c401f81bb1952066427f40318062014c02b85690ada2ae42b482448063010c6dd85ad006a16bc024823700a615ac2b4803080a7015c02180d1006a15ac2d785690b5a030413682b8809301a4021c05f00a601642b5856d067e0074024804280a70fec029405780a6015c340805280bf014c2b4856d0fb5016602985690ada015c3ed8a3880af15a42b683fb14f1014e01a818080930e341c18a5c8087296c1c28a62806b15a46f0803500ba295a01ac5690ad600d41d884aa806b0ec42b581bb006a0c2c2f540358ad615a40dd8042806312ac520402b835e015a00ec01d03160074029800d005600c422e84eb1b6a18bc33d805f006a09cc3138633009235d40298035005611744978b89109101262bc82d51ac500c6029801d001a117401884eb005600d4024896d10b6259c5c4867d00fe3d82018c18b003b007403d80530b0a01640038e1700623244220803512ce100c115401d80f602cc02f80350af2007403f80a0816701ec0298585005601fc6d8862f0cf6324401a899d08e6336a03fc01d035206c47b2803080f701244d1807b139e00ac4b684731e2a00d203dc05f00a6012403d8587006a24d413882d1047e00aa03dcc9100a5017e024807f01660074029807b00a61614059805f127609c4018805319220b8401580fd018902ce02480b300ff01fc4f640b3806a030c01880530056161c64880b305c1030e029802b0b0e00747b2872b1c2e06a46488325088200044ea80fd0806000a050c4f71fb60562024c007006213a402480590c821dfa024c0490b52001c01880a1018621a40d8869d0c620a0c5628ead00a5030e003803104e602662d480988143001c01885a91136230a04cc1b11e7e21a2024c053000e00c4617869d0c6206bc00e90ff050628fc4ae8e31058a2b1200ec5b100a6028406384a900be0074476804904f627c41758972803b026406381b1095206ec024850100b21adc2e8877f1fda1b343128d4d09d203dc13e854d04de386c19680c3003a14cc89180c9042a0f041dd8c631c92259a064c0c70192014a061c32d018e01240298eb511c20984026401d8a02014c0618c53003a31441dd821501933ad4470401d8ad20c841ee8e490b0a161c00e40c38a020fc41da83c10a76314410a83e91c92238204cc473018e06c402480990112014a04cc04911c201344e8910912cd01262d88053234e16c402980a1013223a406484a900be0264061893713e23fbc138857b0c4e18cc145804900550326254805f0132030c49b89f105aa25ba04cc0c30a02014c0648007013200c40d8802b0062126402c82731b62427c21d86270c461aac31980cb116a07cc54683bd0749032e018849900be032c0f982c0819709cc47682d5052d032602980c3001a001c0188053123209c4383845d12cd031e2d891a700a5030e6ba80528143412c018405380a6001c01880a10971018e23a806280a7030c4758007006206cc4b88db10c52193402f89f3018e062c02940c7800e221406188eb0062016415f89d3080a11dc74940c38a2203241638eaf018600c428480c68193221423b897104e601644f780070a0a017c08485ab13e6274c17d87111349031e4b881b10d99030e8ba841e817b001c4fa40bb813e06a401e86bf0c5236c41188282815f001c13690c50586045c2a140a58a0a255203cc2a900f101d600690e8803316942828f928023031c00c8011017627da008c78d0022000450e4011929601d405289b70b460044057829f0b5627dc23b8a69112d02be1688d2e8023001c50988fd036602944db8011037602bc01380bd006a019440d40bd814a316c058d0a5055d02be0038a1311fa02944db826109e600d47b18011000e284c3148211214a252a008c007142623f4008819c814b031c05780a5001a02ec4fb845f016102ee40d80b381fa025a058c4f3006902be50c80af035a06c447e8b51142502be0578a97018d02be1398982814b) (ReplayFast.packedGroup 6 0x240008013007e0084284805301ca194c32682f904be0cba009c01b000200ac004806908b600fc06680e50042142406580e3080a01540098d651b6a189c3198a67019202bc04c810680130024010802b0182010453480528013000402880210086011c0d980fb01de00fc01782cb001200ac01e8057059e15e4084909f02f2409c2a7826f0d2603dc202867f08521104011843f0b1a044a011c0e70045015e0008021019a042424a40518002016c02b802b00a2052c01f80c5174a034202dc057005601440a5803f00b603145d2805c80b700ac02b8085007d015e0158051007e00842848031018610140d9869103990146029800101ca00fc3858020808300040728ac1004100fe021800101be00fc04580530042142406785a3010100fe018804301be008406b81b304e600840158057020100be06582cf01c1008e00480010042041c05f80230711002601f800902960142004c043007e00040158021011e06cc03b80cd01c2027c0178117020e006c004858d0146015c02d80bb04de01ec04180b302060d0c0ab804101da0ae409740bb83660402051c4050055002602180df01760024369402f8056027c02180df0366116c202802f00aa004c0838283015e189c05d80090c663a6203bc021011e01dc01e408f80860004015804701ae030c02e80d1010b15e41f08d6b08f21c2409d8ac6810309cc0698d64807f00040728053004200ac28485d1028e00fa033c00101a206cc010406380c6168c07d804300a6008401586b70ce2019c008808b0af202342de847900ae3a2c1d783c680cf168c02980fb2041018e2d180fb0086035c71380dc8087016400380f3007a041400380210056015c813403f880a1a42017c02b080a01542138325066e023c010402b805e062c015402f800e00ac02c810501e60004072803f029100ae0178001007e00ac06385a300c6036405180310085018e000802b018e00bc05180eb174900ae000803f005618c403180cd0b460a7a031c5a7053d00ae00380211eae00aa021c05300cd00ae0178007004200ac01f80430062030c0d986bb04fa1a747594043805600fc0318084805f01342398001019e168c01f85ab0c62001c0108f5701bd00ae015802f009900ae000802b005e028c0638273059e00c430d80d8805700bc0218001018e001c01580208087014c000803f01ca010c06380670145010e00080e50a22014c01f8043021e053407f82cf01e20202021c00101ca014c01f814f0ba2001c6a68015802a0082015c0d9009a00ac021412f959a30340978bb8825704dc0958141162504de0a28b18803b0074586813f1971007600e8137161d055e2378eb908d505360a680c682ab00043934153956e189a0a7c08501fe028a090c473023a01cc210410f80a63bf206ac10f05b501c65f6812117c636145f2812b02822a1c5f380d500e10486091812117ce45bc5f2414d81fe01aa079c18b029a03cc02c818b029a001c61680c101d206ec616833f0212317a079c03501e50536048801b031603e4048805901ba001c010803d00ee02120a4c0531fd9051e0d88020828b04fc666414388c60b342ce401d86ce00720a0c371003904fe1b9801c827b0ddc00e413786fe0072096c38b003904ae1bc801c82530e0c00e406580ca0072093c4ed0039048e1be801c82430dac00e411f870a007208ec4510039046e1b4801c8233112c00e4117869a007208ac57f1ac104460008a04821f12a4164405388ee014a080d09f0079014e08080c501ba001c01081af0b52043c0c480530039043e23b8084821b161c1288d5282130ca400e40db950207845d940d381f2006a062c0f109a5016628882c303162f2c1338701218a3f541fc83ff04aa0e7201ec0070042031401e805181e201fa01ec03d01b6000402c80e508ee014434640c581a603140038021007a036c0008059059e09cc315405185f60312010c02100a101a601080688037008400d400980420022023c021008d041e010819c820b00842554101804224f207dc021144d03ce0108ab881e3008438d40ef8042082a075c02121f9039e01090ee81cb008483a40e380421e62070c021130d037e010896481bb008442040db8042271a06cc02111ed035e01088de81a7008448840d180422452067c02113910336010899a8197008450f40c98042256a063c0211421031601089968187008446740bb8042247a051c02112f9027e01087548117008443b40858042219a035c021115d0176010890080b3008451840438042224201fc02100d500f6010803f007a135c4558a0d000241d4003805109f23f4201ec021010a00f201fc711007b00844cb8911000e01440d9818b007a06246d8862d0c4a22ac3a083870426006c0bf814f04be03e4719808a807b00844cb8911000e289c02881b3031636c4317867b0c5a1a645068401007d00ee01084f8805f0084003832d00a10086003802f0042028a017c001004200bc02e803b0b8e285c2b985910d7e22948d18a28805f008401785c700ba010c4c6402f80b2144401080010b8e138403f809f005e08845bd82f51f9610140be402f80ba35b435f85c7007a0f6c05d802e807b171c8d18894804300c4010803d0d7e18a4000805d0b8e00ec13680c9018a031c06140c98b8e232413b8960818f2344062c5c721fe2362010c18b0041))) (q (q (ReplayFast.packedGroup 6 0x6c0108829007e007a011c02b0296005c07f84750036168c01186290cee33a4871827f0a9e106c01e80070149008e00a85770dc216ec1678021007e026c015814b002e007e01c8022801f0194011400b8056006c005800d00ee0004003890b1052044402a804501fa0984141862d0c32020c093800e8017001c006800b0036007c01982cf013603f400f807700760a0c317867b0106048201dc00b0036007c01982cf035a45ca019c0150aee013c2dd82610dc21b8c3df86290d2e03f413f82830a9a07947c5400b800e006c02c801500a6002c038401f8036007c015801b000e12f200fc02b009a00542bb8159000e25da00dc02b003e013400d8577002a06c40ac803b0056007c026801b002a15dc0d88159006200ca01dc02b009a28fc462401b803e006a01cc08300c9006e0158001003625fa00fc1b109d211cc284801e801300240fc403780ae06cc056402388ea008a00ec02b0006007201ac02b008500ce00b885c805301cc08e907e8037142444d4015801a001c28b84c30a2a0144093801500ca20940d88033103a045c0148c60802b145428b8015001a130c0288035024e00cc59d8079022e006c59182cf130900d603781f1013a0552014c00703761444036807e802b145c03180290022045c09384c30a2a019400a8033167609440f8853a806745bc1b084a50a761444044402980a200942618084804b0a14006401b8526006a010c0770019007600b8838800b004c248801300ea020c246801d1a6200142368171006203d2002c01300ea020c00e8d31091a021c39d846d02e203d40108185000a128c0e54021811211fa00ec0750056020c77080a6801b009400d40038036081400381bb001a020c0108003003a042c1308065005206bc25e811d0c0e374a014cbb703e22a02010c01b004a014400d80250042000c130801d001a001c014402180421e92014c1ad050618b434c80290f52011c0248bd6805306b4141862d0c4a0e1a001c01b003a0034026800300ce11d40178029008e0102017c04b003500a600380688007006c00e8025035a0144141862f0cf6013408e801108062e240018049000e01aa00ec08b003a00a40178081007606b43d685070b4a0b7c3ad4029803a1eb41308205000e020461680e900ca00ec5fc917a803b0d140038a3f1859006e01c803300f63b840198491003a00cc01b807b0286006a00ec035006600dc03d801d02860d8401480b9016e01f4183402983a2074c01481a2811f01cc0264009821a0022046c0950011003600684d88117003412e4089801a448a043c009001a429a042c00d21e1020e7f8800881034254004407d801a028203dc461001101de2c3800880eb16140044071801a26fa026c00d009901ae006887080d300343fa4067801a1e82031c00d0ff1018600687f680bf00344de405d801a24a202dc00d124d016600688d880af00343db4055801a270a029c00d12c101468528008809700340588008808f00247f880c0807f110401f4043802e1e9201fcd53001100f600484411e8500460068010806b00242d08035199200fc01e8cbe807f00fc021840d1625010e01f8035199204a46c28cba807f002401a8e16807b04f408d8b1321ee32ea01ac007007a32ec01b803501a900f605a803788ba002201ac009006e2c4c75f8034806f00dc01ccebf001100de0048dbb024a3b845f38c2302621184664403580c200d470786a4806b002401a84610bce01945894035801233241fe803517ce36e461181331b762c4a01ac13502622c4c0928c2280673474004402b801a02240044025801a0aba00bc009001a008400b802505e200240068017128e00ac08a8037141500ae31a86290422001c0884025804a00ac003800d009a3e44407402b804a00840068009009a3e4401b800d009a0b4410886270c6604544084025801200340108007006e24fc4a084e9004a14240194025800e24fc2d4889b1235008600490a5000e005c01c802b005a009423e80210f3d00960068009002e42a40268025001206c401a8094805b00340268111185a00b44bb403985be0024003802b01f20f6c85281b1006b04640328d5b050500ae23b802b017900ce2d1877e8057002400b89fd0b4620340d880f90a123fb2012d01520f90086006804d222a00cc326400d801200d402c800700420034039803e801b002401081bb0056062c085800d004a00ec091811f150209445e04025837600ac0c5810b01e62f12010c009004206ec015818b02160ab40068043009634840df803d178a0094616803907a900f60048047004200ac0c5810b055a00ec01e81e91b822eda025c02b0316042c5de803b18bd011e015818b02162a0401d8ad8808700240c58021055a00342209169007e02a4373403f8056017a010c009004200d401f40418092021a01fc18b005603cc0858070807b012c06d403b818200be0038c2c8037361400d402b8122002200dc12b161e04ac00d8cc4804703f403e813880431c54004401b825a32fa00ac0750011004e70b8009800e0022007c06503d9002601d802b080a004c2d180090036014c2d58631001e03dc00a401b805629a40158009030600ac202803f0026168c010805300c60b3c74980c280270004009806b00a60084284803f01ca033436a8d3b0c26006c0688067011a192415d81508037) (ReplayFast.packedGroup 3 0x30403280091661000e01580030216023402480fd01822fca007c02b005a0f6c00787a9005209cc430400f805630b41ed802d0016003c4118013104a110400c400f8056003c0164011802a00ac026800b01020144239801100ba2ce40304015802a000400b802b002a01340458096802f00c4015804d08e614240249073005601340558036802b01a4015800b00be01c40268075007e03f423980188017002c018802500560054026801b000e01ac02d80ff00ee042c04181270056023c19f8bf2802b00ac0038001002e002c00d8031185a229400a8861059e054c6da400f823a003a00bc02b00460004003814b002e)) (q (ReplayFast.packedGroup 2 0x5441681b10b46030404684730125005600980490006047407e8031002a09cc6da90030c5a18bc2d486990cf610742a581b10965005600588cb01823dea009c0030062002c41180fd120a06b4141862f0cf60482007c02b1021003601588f2801300ac4ff40038056003c19f800d000600d400e81090a22) (ReplayFast.packedGroup 1 0xbc003800500160004007801100160004004800301820194013803100190006000800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24313 : (runProg 6 (evenMask 217) (s24313,get4 s24313 0) p24313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4840 u76 76) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5775 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,(R Z7170 u116 116),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4997,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6734,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R Z7596 u28 28),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,Z3722⟩,⟨⟨Z462,(R Z5283 u107 107),Z462,Z462⟩,⟨(R u80 Z1638 80),(R Z6829 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2772,(R Z4032 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5553 u93 93) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,Z6953,Z1832,Z1832⟩,(R u57 Z3034 57),(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4875 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R Z5853 u117 117),Z1113,Z1113⟩,⟨(R Z2162 u58 58),(R Z7250 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3528⟩,⟨⟨(R u71 Z319 71),(R Z5043 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,Z6753,Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z7688 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨Z519,Z5431,Z519,Z519⟩,⟨(R u65 Z1703 65),Z6850,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2857 120),Z4196⟩,⟨⟨(R u65 Z851 65),Z5592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z7039,Z1857,Z1857⟩,(R (R Z3123 u116 116) u128 128),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z6114,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z7497,Z2242,Z2242⟩,Z3594⟩,⟨⟨(R u7 Z338 7),Z5221,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),Z6773,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2612 u116 116),(R Z7750 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3860⟩,⟨⟨(R Z623 u45 45),Z5468,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1760 u102 102),(R Z6872 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2939 57),(R Z4356 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5641,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z7090,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3254,(R Z4779 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4973 u93 93),Z141,Z141⟩,⟨(R u20 Z1193 20),(R Z6646 u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u112 Z2285 112),(R Z7550 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3651⟩,⟨⟨(R u1 Z396 1),Z5248,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1589,Z6809,Z1589,Z1589⟩,⟨(R Z2663 u116 116),Z7809,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3882⟩,⟨⟨(R Z703 u110 110),(R Z5515 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1816 u107 107),Z6893,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2961 121),Z4476⟩,⟨⟨(R u20 Z980 20),Z5693,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2012 71),(R Z7126 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353,(R (R Z4816 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4847 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,Z5781,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z7203,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3437⟩,⟨⟨(R u38 Z262 38),(R Z5012 u107 107),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1363 u28 28),Z6739,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u109 Z2443 109),Z7612,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3752⟩,⟨⟨(R Z488 u76 76),Z5301,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1646 80),(R Z6837 u116 116),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4046 u76 76)⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R (R Z5558 u93 93) u107 107),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1836,(R Z6972 u28 28),Z1836,Z1836⟩,(R u121 Z3055 121),Z4676⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4893 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R Z5859 u117 117),Z1119,Z1119⟩,⟨(R Z2185 u110 110),Z7262,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3564⟩,⟨⟨(R u71 Z324 71),Z5050,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,Z6758,Z1392,Z1392⟩,⟨Z2560,Z7708,Z2560,Z2560⟩,Z3803⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5438,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u38 Z1724 38),Z6857,(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2868,Z4216⟩,⟨⟨Z864,(R Z5608 u107 107),Z864,Z864⟩,⟨(R Z1867 u116 116),(R Z7043 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 Z3191 62),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4954,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z6410 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z7508,Z2250,Z2250⟩,Z3613⟩,⟨⟨(R u71 Z361 71),(R Z5229 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6794,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2623,(R Z7759 u28 28),Z2623,Z2623⟩,Z3864⟩,⟨⟨(R Z646 u93 93),(R Z5475 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1764 u102 102),Z6878,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z2944 57),(R Z4376 u93 93)⟩,⟨⟨Z958,Z5652,Z958,Z958⟩,⟨(R u38 Z1950 38),(R Z7097 u28 28),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4978 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u120 Z1224 120),Z6715,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7578 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z421 65),(R Z5254 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),Z6813,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u20 Z2670 20),Z7822,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5523 u93 93) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6897,Z1820,Z1820⟩,(R u126 (R u121 Z2992 121) 126),Z4492⟩,⟨⟨(R u20 Z989 20),(R Z5698 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2019 71),(R Z7133 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4863 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),Z5788,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2140,Z7219,Z2140,Z2140⟩,Z3454⟩,⟨⟨Z294,Z5019,Z294,Z294⟩,⟨Z1369,Z6743,Z1369,Z1369⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7622,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z3763⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5308 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1668 1),(R Z6842 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4068 u93 93)⟩,⟨⟨Z811,(R Z5576 u93 93),Z811,Z811⟩,⟨Z1842,Z6988,Z1842,Z1842⟩,(R (R Z3092 u58 58) u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4900 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R Z5871 u117 117),Z1125,Z1125⟩,⟨Z2194,(R Z7288 u116 116),Z2194,Z2194⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R Z5208 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6762 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2584 u58 58),(R Z7735 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3824⟩,⟨⟨Z550,(R Z5445 u107 107),Z550,Z550⟩,⟨Z1740,(R Z6861 u116 116),Z1740,Z1740⟩,(R u120 Z2914 120),Z4248⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5615,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1897 u45 45),(R Z7051 u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z3208 126),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R Z6550 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,Z7516,Z2257,Z2257⟩,Z3619⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5234 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1560,Z6799,Z1560,Z1560⟩,⟨Z2651,(R Z7767 u28 28),Z2651,Z2651⟩,Z3874⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5480 u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1788,Z6884,Z1788,Z1788⟩,(R (R u57 Z2948 57) u58 58),(R Z4404 u93 93)⟩,⟨⟨(R Z967 u84 84),(R Z5668 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7103,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4985,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6720,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7588 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3675⟩,⟨⟨(R u65 Z428 65),Z5271,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u93 93),Z6817,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u20 Z2681 20),Z7827,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5530 u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1824,Z6903,Z1824,Z1824⟩,(R u57 Z3020 57),(R Z4556 u107 107)⟩,⟨⟨Z1030,(R Z5704 u117 117),Z1030,Z1030⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,Z3388,(R Z4828 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4870 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R (R Z5807 u107 107) u117 117),Z1104,Z1104⟩,⟨(R Z2157 u58 58),Z7227,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3512⟩,⟨⟨(R Z298 u102 102),(R (R Z5025 u107 107) u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1376,Z6748,Z1376,Z1376⟩,⟨(R u57 Z2512 57),(R Z7643 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨Z500,(R Z5419 u93 93),Z500,Z500⟩,⟨(R u65 Z1694 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2848 u56 56),(R Z4108 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5583 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R (R Z6999 u28 28) u116 116),Z1849,Z1849⟩,Z3107,Z4732⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4927,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z6014,Z1129,Z1129⟩,⟨Z2209,Z7367,Z2209,Z2209⟩,Z3579⟩,⟨⟨(R u71 Z332 71),(R Z5213 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6767,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2607 u116 116),(R Z7741 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3835⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5452,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1753,Z6866,Z1753,Z1753⟩,(R (R u120 Z2928 120) u128 128),Z4330⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1929 38),(R Z7085 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z3232 u64 64),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),Z6602,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2266,(R Z7522 u28 28),Z2266,Z2266⟩,Z3644⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5241,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1579,(R Z6804 u116 116),Z1579,Z1579⟩,⟨Z2658,Z7799,Z2658,Z2658⟩,Z3878⟩,⟨⟨Z684,Z5501,Z684,Z684⟩,⟨Z1797,Z6889,Z1797,Z1797⟩,(R u121 Z2953 121),Z4448⟩,⟨⟨(R u20 Z973 20),(R Z5675 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1996 7),(R Z7118 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4990,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z6725,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3710⟩,⟨⟨(R u26 Z452 26),Z5276,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6821,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7844 u116 116),Z2735,Z2735⟩,(R Z4012 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5546 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R Z6907 u28 28),Z1828,Z1828⟩,(R u57 Z3030 57),Z4588⟩,⟨⟨Z1044,(R (R Z5757 u107 107) u117 117),Z1044,Z1044⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7155,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3417,(R (R Z4834 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4843 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5777,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),Z7179,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4998 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6735,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u109 Z2431 109) 112),Z7605,(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,Z3725⟩,⟨⟨Z473,(R Z5284 u107 107),Z473,Z473⟩,⟨(R u80 Z1640 80),Z6830,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u62 Z2777 62),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z5554 u93 93) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6955,Z1833,Z1833⟩,(R u121 Z3045 121),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4889 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5855,Z1114,Z1114⟩,⟨Z2171,(R Z7252 u28 28),Z2171,Z2171⟩,Z3530⟩,⟨⟨(R u71 Z320 71),Z5045,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z6754 u28 28),Z1389,Z1389⟩,⟨(R u121 Z2547 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨Z531,Z5433,Z531,Z531⟩,⟨(R u65 Z1704 65),(R Z6854 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2858 120),(R Z4200 u93 93)⟩,⟨⟨(R u65 Z853 65),Z5593,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z7040,Z1859,Z1859⟩,(R u62 (R u57 Z3125 57) 62),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4936,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z6130 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2244,(R Z7499 u116 116),Z2244,Z2244⟩,Z3596⟩,⟨⟨(R u7 Z340 7),(R Z5223 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),Z6774,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z7751 u28 28),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R Z625 u45 45),(R Z5469 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1761 u102 102),Z6874,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2940 57),Z4364⟩,⟨⟨Z917,Z5642,Z917,Z917⟩,⟨(R u38 Z1939 38),Z7091,(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3257,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4974 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u120 Z1212 120),(R Z6694 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7552,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3653⟩,⟨⟨(R u1 Z398 1),(R Z5249 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,Z6810,Z1597,Z1597⟩,⟨(R Z2664 u116 116),(R Z7810 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3883⟩,⟨⟨Z705,(R (R Z5517 u93 93) u117 117),Z705,Z705⟩,⟨(R Z1817 u107 107),Z6894,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2962 121),(R Z4478 u107 107)⟩,⟨⟨(R u20 Z982 20),(R Z5694 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2013 71),(R Z7129 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3355,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4848 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5782,Z1082,Z1082⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7204,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3441⟩,⟨⟨(R u38 Z265 38),Z5015,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1364 u28 28),Z6740,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2485 112),Z7613,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3753⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5302,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),(R Z6839 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u62 Z2790 62),(R Z4048 u76 76)⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R Z5572 u93 93),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1837,Z6976,Z1837,Z1837⟩,(R u121 Z3057 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4896 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z5862,Z1121,Z1121⟩,⟨Z2186,Z7279,Z2186,Z2186⟩,Z3566⟩,⟨⟨(R u71 Z325 71),(R Z5052 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z6759,Z1393,Z1393⟩,⟨Z2576,Z7714,Z2576,Z2576⟩,Z3805⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5439 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1726,Z6858,Z1726,Z1726⟩,(R Z2877 u117 117),(R Z4220 u107 107)⟩,⟨⟨(R u26 Z873 26),Z5611,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1869 u116 116),Z7044,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4956,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z6538 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,(R Z7512 u28 28),Z2251,Z2251⟩,Z3614⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5230 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1553,Z6795,Z1553,Z1553⟩,⟨Z2632,(R Z7760 u28 28),Z2632,Z2632⟩,Z3866⟩,⟨⟨Z652,(R Z5476 u107 107),Z652,Z652⟩,⟨Z1765,(R Z6879 u116 116),Z1765,Z1765⟩,(R u57 Z2945 57),(R Z4384 u93 93)⟩,⟨⟨Z961,(R Z5663 u107 107),Z961,Z961⟩,⟨Z1977,Z7098,Z1977,Z1977⟩,(R (R Z3261 u125 125) u128 128),(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4979,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1228 120),Z6717,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7581,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3666⟩,⟨⟨(R u65 Z422 65),Z5256,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),Z6814,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u20 Z2675 20),Z7823,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5526 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z6898,Z1821,Z1821⟩,(R u126 (R u121 Z2996 121) 126),Z4506⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z5700,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2021 71),(R Z7134 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384,(R (R Z4824 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4864 u76 76) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5802 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2143,Z7222,Z2143,Z2143⟩,Z3456⟩,⟨⟨(R Z295 u102 102),Z5020,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1372,Z6744,Z1372,Z1372⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z7623,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,Z3775⟩,⟨⟨Z493,(R Z5309 u117 117),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z6843 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),Z4076⟩,⟨⟨(R u1 Z817 1),(R (R Z5577 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R Z6992 u28 28),Z1845,Z1845⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4903 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5990 u28 28),Z1126,Z1126⟩,⟨Z2196,Z7309,Z2196,Z2196⟩,Z3572⟩,⟨⟨(R u71 Z329 71),Z5209,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6763,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2585 u58 58),(R Z7736 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3825⟩,⟨⟨Z555,Z5448,Z555,Z555⟩,⟨Z1741,Z6863,Z1741,Z1741⟩,(R u120 Z2920 120),Z4252⟩,⟨⟨(R u26 Z882 26),Z5616,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7082,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4962 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6554 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z7517,Z2258,Z2258⟩,Z3620⟩,⟨⟨(R u71 Z366 71),Z5235,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1564,Z6800,Z1564,Z1564⟩,⟨Z2652,(R (R Z7768 u28 28) u116 116),Z2652,Z2652⟩,Z3875⟩,⟨⟨(R u80 Z679 80),Z5494,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1789,Z6885,Z1789,Z1789⟩,(R u121 Z2949 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z968 u84 84),Z5670,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z7105 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328,(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z194,Z4986,Z194,Z194⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6721 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7589 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3696⟩,⟨⟨(R u65 Z430 65),Z5272,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z6818,Z1606,Z1606⟩,⟨(R u20 Z2682 20),(R Z7828 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5531 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1825,Z6904,Z1825,Z1825⟩,(R u57 Z3021 57),Z4570⟩,⟨⟨Z1032,Z5707,Z1032,Z1032⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7150 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3390,(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4871 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5809 u107 107),Z1105,Z1105⟩,⟨(R Z2159 u58 58),(R Z7228 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3519⟩,⟨⟨(R u7 Z315 7),(R Z5027 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,Z6750,Z1378,Z1378⟩,⟨(R u57 Z2518 57),(R Z7651 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨Z503,(R Z5421 u93 93),Z503,Z503⟩,⟨(R u65 Z1698 65),(R Z6847 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2850 u56 56),Z4114⟩,⟨⟨(R u65 Z845 65),(R Z5586 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,(R Z7000 u28 28),Z1851,Z1851⟩,(R (R Z3118 u116 116) u128 128),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4928 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z6030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z7490,Z2210,Z2210⟩,Z3589⟩,⟨⟨(R u71 Z333 71),Z5216,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,Z6768,Z1461,Z1461⟩,⟨(R Z2608 u116 116),(R Z7743 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3854⟩,⟨⟨Z599,Z5453,Z599,Z599⟩,⟨Z1754,(R Z6867 u116 116),Z1754,Z1754⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),Z4332⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5623 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),Z7086,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3233 u64 64),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4967 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z6614,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 Z2279 112),(R (R Z7529 u28 28) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3645⟩,⟨⟨(R u71 Z370 71),Z5242,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,Z6806,Z1584,Z1584⟩,⟨(R Z2660 u116 116),Z7800,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3879⟩,⟨⟨(R u80 Z689 80),Z5508,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1813 u107 107),Z6890,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2955 121),Z4452⟩,⟨⟨(R u20 Z974 20),(R (R Z5676 u107 107) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1997 7),Z7119,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3341,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4992,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z6728,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7593 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3713⟩,⟨⟨Z453,(R Z5279 u107 107),Z453,Z453⟩,⟨Z1634,Z6822,Z1634,Z1634⟩,⟨Z2740,(R Z7849 u116 116),Z2740,Z2740⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z5547 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z6913,Z1829,Z1829⟩,(R u57 Z3031 57),(R Z4600 u107 107)⟩,⟨⟨Z1046,(R Z5759 u107 107),Z1046,Z1046⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z7156 u116 116),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3422,(R Z4836 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4844 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,Z5778,Z1076,Z1076⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7185,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3433⟩,⟨⟨Z247,Z5000,Z247,Z247⟩,⟨Z1341,Z6737,Z1341,Z1341⟩,⟨(R u112 Z2435 112),Z7607,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3729⟩,⟨⟨Z484,Z5298,Z484,Z484⟩,⟨Z1643,Z6832,Z1643,Z1643⟩,(R u62 (R u38 Z2780 38) 62),(R Z4042 u76 76)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1834,(R Z6957 u116 116),Z1834,Z1834⟩,(R u121 Z3046 121),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4890 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,Z5856,Z1116,Z1116⟩,⟨Z2177,(R Z7253 u28 28),Z2177,Z2177⟩,Z3531⟩,⟨⟨(R u71 Z321 71),Z5046,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,Z6756,Z1390,Z1390⟩,⟨(R u121 Z2548 121),(R Z7696 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩,⟨⟨(R Z540 u76 76),(R Z5434 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1712,Z6855,Z1712,Z1712⟩,(R u120 Z2859 120),Z4206⟩,⟨⟨(R u65 Z856 65),Z5596,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,Z7041,Z1862,Z1862⟩,(R u62 (R u57 Z3129 57) 62),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4952 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z6194 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z7501,Z2245,Z2245⟩,Z3608⟩,⟨⟨(R u7 Z341 7),(R Z5225 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1542 126),Z6776,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2619,(R (R Z7752 u28 28) u116 116),Z2619,Z2619⟩,Z3862⟩,⟨⟨(R u109 Z632 109),Z5471,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1762,Z6875,Z1762,Z1762⟩,(R u57 Z2941 57),Z4368⟩,⟨⟨(R u20 Z926 20),Z5645,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1942 38),(R Z7093 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R (R Z3258 u125 125) u128 128),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4975 u93 93) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u120 Z1217 120),Z6713,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u109 Z2332 109),(R Z7562 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3656⟩,⟨⟨(R u65 Z415 65),Z5252,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,Z6811,Z1598,Z1598⟩,⟨Z2668,(R Z7813 u116 116),Z2668,Z2668⟩,Z3886⟩,⟨⟨(R u7 Z716 7),(R Z5519 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z6895,Z1818,Z1818⟩,(R u121 Z2963 121),(R Z4480 u107 107)⟩,⟨⟨(R u20 Z983 20),Z5696,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2016 71),(R Z7130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359,(R (R Z4820 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4859 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R Z5784 u117 117),Z1088,Z1088⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7205 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3443⟩,⟨⟨(R u38 Z267 38),Z5016,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1365 u28 28),Z6741,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7614,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3754⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5305,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1654 u128 128),(R Z6840 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u62 (R u38 Z2792 38) 62),Z4056⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R (R Z5573 u93 93) u117 117),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1838,Z6977,Z1838,Z1838⟩,(R u121 Z3059 121),Z4692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4897 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R Z5864 u117 117),Z1123,Z1123⟩,⟨(R Z2187 u110 110),Z7283,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R Z5053 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z6760,Z1427,Z1427⟩,⟨(R Z2581 u58 58),(R Z7716 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3806⟩,⟨⟨(R Z545 u107 107),Z5441,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u38 Z1729 38),Z6859,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u120 Z2907 120),Z4236⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5612,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1870 u116 116),Z7046,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u126 Z3204 126),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4957 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z6542 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,Z7513,Z2252,Z2252⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R (R Z5231 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1554,(R Z6796 u28 28),Z1554,Z1554⟩,⟨Z2634,(R (R Z7761 u28 28) u116 116),Z2634,Z2634⟩,Z3868⟩,⟨⟨Z657,(R (R Z5477 u107 107) u117 117),Z657,Z657⟩,⟨Z1773,(R Z6881 u116 116),Z1773,Z1773⟩,(R u57 Z2946 57),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R Z964 u84 84),Z5666,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z7099,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3263 u125 125),(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4981,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1229 u84 84),Z6718,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7584,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3668⟩,⟨⟨(R u65 Z424 65),Z5257,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1603 u93 93),Z6815,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u20 Z2676 20),Z7824,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5527 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z6899 u116 116),Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),Z4508⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5701,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2022 71),(R (R Z7135 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,(R (R Z4825 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4866 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),(R (R Z5803 u107 107) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2149,Z7223,Z2149,Z2149⟩,Z3501⟩,⟨⟨(R Z296 u102 102),(R Z5023 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1373,Z6745,Z1373,Z1373⟩,⟨Z2507,(R Z7628 u116 116),Z2507,Z2507⟩,Z3776⟩,⟨⟨Z496,Z5312,Z496,Z496⟩,⟨(R u65 Z1689 65),(R Z6844 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,Z4084⟩,⟨⟨(R u1 Z823 1),(R Z5579 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z6994 u28 28),Z1846,Z1846⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4922,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5998,Z1127,Z1127⟩,⟨Z2198,(R Z7322 u28 28),Z2198,Z2198⟩,Z3574⟩,⟨⟨(R u71 Z330 71),Z5210,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6765,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2586 u58 58),(R (R Z7739 u28 28) u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3830⟩,⟨⟨Z561,Z5449,Z561,Z561⟩,⟨Z1746,Z6864,Z1746,Z1746⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z4316 u93 93)⟩,⟨⟨Z897,(R Z5619 u107 107),Z897,Z897⟩,⟨(R u38 Z1925 38),Z7083,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3211,(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6558 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z7518,Z2262,Z2262⟩,Z3633⟩,⟨⟨(R u71 Z367 71),Z5237,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1566,Z6802,Z1566,Z1566⟩,⟨Z2656,Z7770,Z2656,Z2656⟩,Z3876⟩,⟨⟨(R u80 Z680 80),(R Z5495 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1790,Z6887,Z1790,Z1790⟩,(R u121 Z2951 121),(R Z4416 u93 93)⟩,⟨⟨Z969,Z5671,Z969,Z969⟩,⟨(R u7 Z1992 7),Z7107,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3333,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6722,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2367 62),(R Z7590 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3707⟩,⟨⟨(R u65 Z431 65),(R Z5273 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6819 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),(R Z7830 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5542 u93 93) u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1826,Z6905,Z1826,Z1826⟩,(R u57 Z3022 57),(R Z4576 u117 117)⟩,⟨⟨Z1038,(R Z5755 u107 107),Z1038,Z1038⟩,⟨(R u112 Z2061 112),Z7153,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3412,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z5810 u107 107),Z1106,Z1106⟩,⟨(R Z2160 u58 58),(R Z7238 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3524⟩,⟨⟨(R u7 Z317 7),(R Z5028 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,Z6751,Z1379,Z1379⟩,⟨(R u121 Z2535 121),Z7655,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨Z514,(R Z5425 u93 93),Z514,Z514⟩,⟨(R u65 Z1700 65),Z6848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2851,Z4116⟩,⟨⟨(R u65 Z847 65),Z5588,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,(R Z7029 u116 116),Z1853,Z1853⟩,(R (R Z3119 u116 116) u128 128),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4931,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z6047,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,(R Z7491 u28 28),Z2212,Z2212⟩,Z3591⟩,⟨⟨(R u7 Z335 7),Z5217,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z6769 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2610 u116 116),(R (R Z7746 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3858⟩,⟨⟨Z620,(R Z5464 u107 107),Z620,Z620⟩,⟨Z1758,Z6868,Z1758,Z1758⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z4336 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5638,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1933 38),Z7087,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3234 u64 64),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1177,(R Z6622 u116 116),Z1177,Z1177⟩,⟨(R u112 Z2280 112),(R Z7530 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5243 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1586,Z6807,Z1586,Z1586⟩,⟨(R Z2661 u116 116),(R Z7801 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3880⟩,⟨⟨(R u80 Z690 80),(R Z5509 u93 93),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1814,(R Z6891 u28 28),Z1814,Z1814⟩,(R u121 Z2956 121),Z4464⟩,⟨⟨(R u20 Z976 20),(R Z5678 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z7121,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6729 u116 116),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u45 45),(R Z7594 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3715⟩,⟨⟨(R u26 Z456 26),(R Z5280 u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u80 Z1635 80),Z6823,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2741,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5549 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z6948,Z1830,Z1830⟩,(R u57 Z3032 57),(R Z4602 u107 107)⟩,⟨⟨(R Z1072 u117 117),(R Z5760 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2075 120),(R Z7165 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3424,(R Z4837 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4845 u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,(R Z5779 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z7202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3434⟩,⟨⟨Z261,Z5001,Z261,Z261⟩,⟨Z1358,(R Z6738 u28 28),Z1358,Z1358⟩,⟨(R u112 Z2437 112),Z7608,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3732⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5299 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1644 80),Z6835,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u62 Z2781 62),(R Z4044 u76 76)⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R (R Z5557 u93 93) u107 107),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1835,(R Z6961 u28 28),Z1835,Z1835⟩,(R u121 Z3048 121),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4892 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z5858 u117 117),Z1118,Z1118⟩,⟨(R Z2183 u110 110),(R Z7256 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3563⟩,⟨⟨(R u71 Z322 71),Z5049,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,Z6757,Z1391,Z1391⟩,⟨(R Z2556 u117 117),Z7705,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5437,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u38 Z1723 38),Z6856,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u120 Z2860 120),Z4208⟩,⟨⟨Z859,Z5597,Z859,Z859⟩,⟨(R Z1865 u116 116),Z7042,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4953,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z6362 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,Z7506,Z2246,Z2246⟩,Z3610⟩,⟨⟨(R u7 Z344 7),(R (R Z5226 u93 93) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1546 126),Z6793,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R Z7753 u28 28),Z2620,Z2620⟩,Z3863⟩,⟨⟨(R u109 Z638 109),Z5472,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1763 u102 102),(R Z6876 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2943 57),(R Z4374 u93 93)⟩,⟨⟨Z943,(R Z5648 u117 117),Z943,Z943⟩,⟨(R u38 Z1949 38),Z7096,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R (R Z3259 u125 125) u128 128),(R Z4783 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4977 u93 93),Z163,Z163⟩,⟨(R u120 Z1223 120),Z6714,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u109 Z2336 109),(R Z7568 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3658⟩,⟨⟨(R u65 Z418 65),Z5253,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),Z6812,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2669,(R Z7821 u116 116),Z2669,Z2669⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5522 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z6896,Z1819,Z1819⟩,(R (R u121 Z2964 121) u125 125),Z4490⟩,⟨⟨(R u20 Z986 20),Z5697,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2018 71),(R Z7132 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3373,(R (R Z4821 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4862 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),(R Z5785 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,(R Z7217 u28 28),Z2136,Z2136⟩,Z3446⟩,⟨⟨Z268,(R Z5017 u117 117),Z268,Z268⟩,⟨Z1368,Z6742,Z1368,Z1368⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z7616 u116 116),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,Z3756⟩,⟨⟨(R Z491 u90 90),Z5306,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u120 Z2809 120) 126),Z4064⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5575 u93 93),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1839,Z6978,Z1839,Z1839⟩,Z3071,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4899 u76 76) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z5868,Z1124,Z1124⟩,⟨(R Z2188 u110 110),(R Z7285 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3569⟩,⟨⟨(R u71 Z327 71),Z5056,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6761,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2582 u58 58),(R Z7734 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3823⟩,⟨⟨Z548,Z5444,Z548,Z548⟩,⟨Z1736,Z6860,Z1736,Z1736⟩,(R u120 Z2908 120),(R Z4240 u117 117)⟩,⟨⟨(R u20 Z877 20),(R Z5613 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,Z7049,Z1871,Z1871⟩,(R u126 Z3206 126),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z88,Z4960,Z88,Z88⟩,⟨(R u71 Z1165 71),(R Z6546 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z7515,Z2256,Z2256⟩,Z3616⟩,⟨⟨(R u71 Z364 71),(R Z5233 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1557,Z6797,Z1557,Z1557⟩,⟨Z2635,(R (R Z7764 u28 28) u116 116),Z2635,Z2635⟩,Z3873⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5479 u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1787,(R Z6883 u116 116),Z1787,Z1787⟩,(R u57 Z2947 57),(R Z4400 u93 93)⟩,⟨⟨(R Z966 u84 84),Z5667,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z7102,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4982 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,Z6719,Z1235,Z1235⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7586 u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3670⟩,⟨⟨(R u65 Z427 65),(R Z5268 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1604,(R Z6816 u116 116),Z1604,Z1604⟩,⟨Z2680,(R Z7825 u116 116),Z2680,Z2680⟩,(R Z3992 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5528 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z6900,Z1823,Z1823⟩,(R u57 Z3019 57),(R Z4554 u107 107)⟩,⟨⟨Z1023,(R Z5703 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z7141,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,(R Z4826 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4867 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5806 u107 107),Z1103,Z1103⟩,⟨Z2151,(R Z7225 u116 116),Z2151,Z2151⟩,Z3509⟩,⟨⟨(R Z297 u102 102),(R Z5024 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1375,(R Z6746 u116 116),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z7639,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨Z499,(R Z5418 u93 93),Z499,Z499⟩,⟨(R u65 Z1692 65),(R Z6845 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,(R Z4088 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5582 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z6996 u28 28),Z1848,Z1848⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4925,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z6002,Z1128,Z1128⟩,⟨Z2207,(R Z7355 u28 28),Z2207,Z2207⟩,Z3575⟩,⟨⟨(R u71 Z331 71),Z5212,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6766,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2596,(R Z7740 u28 28),Z2596,Z2596⟩,Z3833⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z5450 u117 117),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1752,Z6865,Z1752,Z1752⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4322⟩,⟨⟨Z909,(R Z5620 u107 107),Z909,Z909⟩,⟨(R u38 Z1928 38),Z7084,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3231,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u48 48),(R Z7520 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5238 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1577,Z6803,Z1577,Z1577⟩,⟨Z2657,Z7798,Z2657,Z2657⟩,Z3877⟩,⟨⟨(R u80 Z681 80),Z5498,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1791,Z6888,Z1791,Z1791⟩,(R u121 Z2952 121),(R Z4420 u93 93)⟩,⟨⟨(R u20 Z971 20),(R Z5674 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1995 7),(R Z7108 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4989,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7591 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3708⟩,⟨⟨Z440,Z5275,Z440,Z440⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6820,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2687 u56 56),(R Z7832 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5545 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1827,Z6906,Z1827,Z1827⟩,(R u57 Z3029 57),Z4584⟩,⟨⟨Z1041,(R Z5756 u107 107),Z1041,Z1041⟩,⟨(R u120 Z2062 120),Z7154,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3413,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z5816 u107 107),Z1112,Z1112⟩,⟨(R Z2161 u58 58),Z7244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3525⟩,⟨⟨(R u71 Z318 71),Z5042,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,Z6752,Z1386,Z1386⟩,⟨(R u121 Z2541 121),(R Z7671 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨Z515,(R Z5429 u93 93),Z515,Z515⟩,⟨(R u65 Z1701 65),Z6849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 Z2856 120),Z4120⟩,⟨⟨(R u65 Z849 65),(R Z5589 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z7037,Z1855,Z1855⟩,(R Z3120 u128 128),(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z6062 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z7494,Z2213,Z2213⟩,Z3593⟩,⟨⟨(R u7 Z337 7),(R Z5218 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z6771,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2611,(R Z7749 u28 28),Z2611,Z2611⟩,Z3859⟩,⟨⟨(R Z621 u45 45),Z5467,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1759 u102 102),Z6871,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2938 57),Z4352⟩,⟨⟨(R Z915 u90 90),(R Z5639 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1935 38),Z7088,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R Z3235 u64 64),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4970 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z6638,Z1182,Z1182⟩,⟨Z2282,(R Z7544 u116 116),Z2282,Z2282⟩,Z3649⟩,⟨⟨(R u1 Z392 1),Z5245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,(R Z6808 u28 28),Z1588,Z1588⟩,⟨(R Z2662 u116 116),Z7808,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3881⟩,⟨⟨(R u80 Z692 80),(R Z5511 u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1815 u107 107),Z6892,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2957 121),Z4474⟩,⟨⟨(R u20 Z977 20),(R Z5679 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2010 71),Z7124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4996,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6731,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R (R Z7595 u28 28) u116 116),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,Z3716⟩,⟨⟨(R u26 Z459 26),(R (R Z5281 u107 107) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1637,Z6826,Z1637,Z1637⟩,Z2744,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5550 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z6949 u28 28),Z1831,Z1831⟩,(R u57 Z3033 57),(R Z4604 u107 107)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5774,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z7168 u116 116),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3425,(R Z4839 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24313 ok24313)
