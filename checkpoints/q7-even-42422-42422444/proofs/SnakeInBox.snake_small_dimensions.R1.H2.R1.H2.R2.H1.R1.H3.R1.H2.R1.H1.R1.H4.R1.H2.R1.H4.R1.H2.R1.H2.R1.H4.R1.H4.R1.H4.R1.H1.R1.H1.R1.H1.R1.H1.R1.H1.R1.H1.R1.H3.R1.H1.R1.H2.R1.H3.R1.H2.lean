import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911810076) (lf 57349) (lf 57349)) (node (lf 837765199746654346) (lf 1103473177297993736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544200349672429731860) (lf 7969849213937586257956) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3178761)) (node (node (lf 7526974222789667537028) (lf 864785693569187884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 5460866824533992112136) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269275294) (lf 1071975465952673860) (lf 123160269275294) (lf 123160269275294)) (lf 3244351)) (node (node (lf 10604437650) (lf 12483280954) (lf 10604437650) (lf 10604437650)) (node (lf 175926222913568) (lf 7674512144379207122956) (lf 175926222913568) (lf 175926222913568)) (lf 57731273498665) (lf 3449251)) (node (node (lf 4362346513) (lf 136353133035596) (lf 4362346513) (lf 4362346513)) (node (lf 927853687049044106) (lf 7969849205141493235732) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007219) (lf 868363))) (node (node (node (lf 1597603) (lf 1116994970222805032) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 134700106776596) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348809) (lf 999900283486847014) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 1695919) (lf 1008900880974135340) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 828744803935240200) (lf 12819308711) (lf 12819308711)) (lf 140752589668560) (lf 3342667)) (node (node (lf 10404098780955983101962) (lf 126456722931776) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55530505150531) (lf 7453277316283856453644) (lf 55530505150531) (lf 55530505150531)) (lf 136355080093896) (lf 3441023)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 8781415873493153955862) (lf 1695823) (lf 1695823)) (lf 8523800663) (lf 7822194192156302082076))) (node (node (node (lf 188423) (lf 14227767336) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 16443179040) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 999900284157935664) (lf 123709622493385) (lf 123709622493385)) (lf 3211559)) (node (node (lf 11879456905) (lf 1116987273641803820) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 7969741112153366380552) (lf 16711688377) (lf 16711688377)) (lf 57731139018789) (lf 3408225)) (node (node (lf 10478164982626875818004) (lf 1117002666804428872) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1646665) (lf 738671705165398036) (lf 1646665) (lf 1646665)) (lf 7315497005) (lf 918828887084204043)) (node (node (lf 1368103) (lf 126452293746774) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1044925280483049504) (lf 16040845519) (lf 16040845519)) (lf 9445854497302812360888) (lf 900805693153017884))) (node (node (node (lf 1400971) (lf 126452293746728) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1103496269726875696) (lf 12819226791) (lf 12819226791)) (node (lf 14094516378) (lf 972891881070067792) (lf 14094516378) (lf 14094516378)) (lf 3244337)) (node (node (lf 1220629) (lf 954865381355978810) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7969930263337716285448) (lf 1564735) (lf 1564735)) (lf 13208400242012188368994) (lf 3359083)) (node (node (lf 4228112411) (lf 954875279644983372) (lf 4228112411) (lf 4228112411)) (node (lf 14027399305) (lf 7969741118750436147220) (lf 14027399305) (lf 14027399305)) (lf 131407076245678) (lf 13422362631)) (node (node (lf 57727649128485) (lf 125352782151780) (lf 57727649128485) (lf 57727649128485)) (node (lf 941365585509941392) (lf 6494001601647080685604) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544902529118) (lf 9150539909450900865052)))) (node (node (node (node (lf 286731) (lf 918828887084204072) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 134699301765128) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 8560262117887677497380) (lf 119311307530389) (lf 119311307530389)) (lf 3178765)) (node (node (lf 385035) (lf 900814490588217388) (lf 385035) (lf 385035)) (node (lf 1532083) (lf 828739306377019400) (lf 1532083) (lf 1532083)) (node (lf 53332689952801) (lf 8781695128555888640080) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 2214780937) (lf 109964048269376) (lf 2214780937) (lf 2214780937)) (node (lf 106115624272048) (lf 8781316788803793485836) (lf 106115624272048) (lf 106115624272048)) (lf 66527500738633) (lf 3187075)) (node (node (lf 1335331) (lf 1035944469373567060) (lf 1335331) (lf 1335331)) (node (lf 51132458688581) (lf 8560262109091584475156) (lf 51132458688581) (lf 51132458688581)) (lf 1859795) (lf 1032203))) (node (node (node (lf 1409392645) (lf 13422362664) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 134702523645972) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401673) (lf 7969849215037097885734) (lf 5973401673) (lf 5973401673)) (lf 3522841)) (node (node (lf 2214731789) (lf 1116987273641639980) (lf 2214731789) (lf 2214731789)) (node (lf 16577405095) (lf 101164196823048) (lf 16577405095) (lf 16577405095)) (lf 7181475939) (lf 3293521)) (node (node (lf 102814874558611) (lf 12885934144) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 936849886958714892) (lf 55531042054213) (lf 55531042054213)) (lf 61030076604459) (lf 837755296490422283)) (node (node (lf 3020234789) (lf 136353669906516) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 101165136642070) (lf 6375989323) (lf 6375989323)) (lf 2023655) (lf 94568469331996))) (node (node (node (lf 79791760605864921497911300) (lf 125351037157416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 134705744511008) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454554312) (lf 8560145030894435418160) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326247)) (node (node (lf 1204243) (lf 7527136375461634375738) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 828759097586614280) (lf 32439015923739) (lf 32439015923739)) (lf 13134550210374361710628) (lf 3375461)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745221) (lf 972858889278324756) (lf 57730333745221) (lf 57730333745221)) (lf 130307430383788) (lf 11543085067)) (node (node (lf 10847144907794593103878) (lf 1032278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396576851988690042896) (lf 101166881308704) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1040507) (lf 8265060165114212745244))) (node (node (node (lf 80999653353768227677749252) (lf 16643981352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622121) (lf 118759604838488) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321693) (lf 1071975470918910040) (lf 6510321693) (lf 6510321693)) (lf 3375413)) (node (node (lf 696341) (lf 116560715481146) (lf 696341) (lf 696341)) (node (lf 11732696719070832476190) (lf 8781695088973470040072) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 131407277777063) (lf 3162479)) (node (node (lf 10671579287) (lf 8412724216084984234060) (lf 10671579287) (lf 10671579287)) (node (lf 128107668971721) (lf 828759098391920660) (lf 128107668971721) (lf 128107668971721)) (lf 974931) (lf 1117004867103031372)) (node (node (lf 10920940888539839889416) (lf 136354877866086) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728595) (lf 7969741127546529169444) (lf 1728595) (lf 1728595)) (lf 17249018049) (lf 8412724189696705167388)))) (node (node (node (node (lf 1204357) (lf 11543085096) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1103512759717183496) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775720983) (lf 828759099599880230) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 1302673) (lf 918828889097732140) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 6051198663690790535176) (lf 12550824083) (lf 12550824083)) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 5972959253) (lf 918839885556187200) (lf 5972959253) (lf 5972959253)) (node (lf 140750441873584) (lf 909804095509102604) (lf 140750441873584) (lf 140750441873584)) (lf 13282128667113555558440) (lf 3416479)) (node (node (lf 11208532131) (lf 8412724220483030745172) (lf 11208532131) (lf 11208532131)) (node (lf 51132458639373) (lf 972859988789952534) (lf 51132458639373) (lf 51132458639373)) (lf 2040053) (lf 954848888546983964))) (node (node (node (lf 9463472261) (lf 112157300195368) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1103509461987557396) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288981) (lf 7969786166841337839658) (lf 6510288981) (lf 6510288981)) (lf 3326235)) (node (node (lf 3288473609) (lf 1008900882987483180) (lf 3288473609) (lf 3288473609)) (node (lf 12819161239) (lf 6272631650169745866760) (lf 12819161239) (lf 12819161239)) (lf 15369789635) (lf 3424597)) (node (node (lf 12550660251) (lf 8412634141893413404744) (lf 12550660251) (lf 12550660251)) (node (lf 15503794371) (lf 8560145011103226118156) (lf 15503794371) (lf 15503794371)) (lf 109412288167125515646877738) (lf 1008892084880637959)) (node (node (lf 6778298373) (lf 1035951066443415638) (lf 6778298373) (lf 6778298373)) (node (lf 1712335) (lf 7674701301061115166742) (lf 1712335) (lf 1712335)) (lf 206716307161176) (lf 8412553052910864777244))) (node (node (node (lf 13422952585) (lf 1035951066443415592) (lf 13422952585) (lf 13422952585)) (node (lf 7449600047) (lf 1103509463061299236) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 972881985465417790) (lf 136354476007624) (lf 136354476007624)) (lf 3244331)) (node (node (lf 10403094675) (lf 864793391492759610) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 101164197117960) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130307766132901) (lf 3506533)) (node (node (lf 86321998758028) (lf 136352864600136) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852041) (lf 6272631656766815633428) (lf 48933703852041) (lf 48933703852041)) (lf 13503584176538450182190) (lf 1026922976333217803)) (node (node (lf 126455515504802) (lf 9150612004428334268512) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912858317001) (lf 114361557975072) (lf 114912858317001) (lf 114912858317001)) (lf 1007709) (lf 112160655638556))) (node (node (node (lf 95118293082253) (lf 8412553061706957799468) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 134705744511044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12839366271999003951132) (lf 7969930293024530235454) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 3506485)) (node (node (lf 85771907383428) (lf 8412724206189379584058) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 6051198665889813790732) (lf 12953575583) (lf 12953575583)) (lf 15504007335) (lf 3482023)) (node (node (lf 14966579351) (lf 1026932872340865100) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766045320) (lf 101165002424340) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1007667) (lf 116556688949255)) (node (node (lf 58827831894059) (lf 1032298) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 792723698934480932) (lf 14295916691) (lf 14295916691)) (lf 3227907) (lf 1008892086894460956)))) (node (node (node (node (lf 1335435) (lf 1008908577555300392) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 101164466003980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348821) (lf 101166210383910) (lf 53332287348821) (lf 53332287348821)) (lf 3260687)) (node (node (lf 1433739) (lf 8412670155297269645356) (lf 1433739) (lf 1433739)) (node (lf 20669825044) (lf 7969660047360073564168) (lf 20669825044) (lf 20669825044)) (lf 141302345490641) (lf 3490121)) (node (node (lf 1261056275651919880) (lf 12885606464) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1728707) (lf 7453232280287582666764) (lf 1728707) (lf 1728707)) (lf 136904835915977) (lf 3539325)) (node (node (lf 11476983971) (lf 1008922873220038740) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 7969732112650693017622) (lf 114362968260748) (lf 114362968260748)) (lf 8523817079) (lf 10469310492))) (node (node (node (lf 11074117765) (lf 116554004594728) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1103500666028621846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769417) (lf 101166881472560) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 5436219409) (lf 9150611975841031946284) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 8560027915313891016712) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1035953273856082082) (lf 3359063)) (node (node (lf 18143888236565) (lf 116561655005256) (lf 18143888236565) (lf 18143888236565)) (node (lf 126457663258818) (lf 828744804740546580) (lf 126457663258818) (lf 126457663258818)) (lf 7315742797) (lf 327687)) (node (node (lf 125355869642914) (lf 15301640278) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 828753601236353050) (lf 14966972619) (lf 14966972619)) (lf 141303956185273) (lf 7822284264148849655836))) (node (node (node (lf 352267) (lf 15301640232) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1103496269055787046) (lf 16040468655) (lf 16040468655)) (node (lf 14966939803) (lf 127555697705028) (lf 14966939803) (lf 14966939803)) (lf 3440941)) (node (node (lf 12013723795) (lf 8412634134196832010298) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 1071957875511640072) (lf 104466155454634) (lf 104466155454634)) (lf 1099008066820260004) (lf 3457383)) (node (node (lf 2214846487) (lf 8486457149184428113996) (lf 2214846487) (lf 2214846487)) (node (lf 12101532530700077006856) (lf 7969732111551181389844) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16040902862) (lf 12885426187)) (node (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724066449) (lf 130854232637472) (lf 114912724066449) (lf 114912724066449)) (lf 2105581) (lf 8412670146501176623132))) (node (node (node (lf 112710479093893) (lf 837764097147093036) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 1103503968992739416) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364418639) (lf 972891874627551300) (lf 69825364418639) (lf 69825364418639)) (lf 3440955)) (node (node (lf 116558702747780) (lf 126456320278586) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 828743704692031500) (lf 1581121) (lf 1581121)) (lf 9076870068535266394278) (lf 3252619)) (node (node (lf 4362346525) (lf 126457528238156) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 1044936278552674324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13651140118577370775602) (lf 1117015860944044039)) (node (node (lf 102816082665643) (lf 1103463281693196296) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995624981) (lf 936849888569327652) (lf 51132995624981) (lf 51132995624981)) (lf 3350935) (lf 126454307012636))))) (node (node (node (node (node (lf 90117) (lf 10470015004) (lf 90117) (lf 90117)) (node (lf 837764100167843978) (lf 1103475376321282056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544182333624451366932) (lf 8191210142822503530532) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 6051162634893771505672) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 1071984262045827140) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 2214780949) (lf 1116994970625966138) (lf 2214780949) (lf 2214780949)) (node (lf 106115691389105) (lf 7969660049559096819724) (lf 106115691389105) (lf 106115691389105)) (lf 66527500755017) (lf 3473785)) (node (node (lf 6509830161) (lf 13691240524) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 8560145015501272629268) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 16643981319))) (node (node (node (lf 873787397950750852) (lf 102263037575208) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 130304007577771) (lf 1103472078591655956) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526963769431) (lf 1044936279760633894) (lf 66526963769431) (lf 66526963769431)) (lf 3408153)) (node (node (lf 927837191354318986) (lf 1026915279752052780) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819308695) (lf 7969669054559328321544) (lf 12819308695) (lf 12819308695)) (lf 140752589619408) (lf 3178833)) (node (node (lf 10404224882845061103626) (lf 12885770304) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042021443) (lf 7969786150348663422988) (lf 55531042021443) (lf 55531042021443)) (lf 136355080077512) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 14227947604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 828759098526138390) (lf 5436465227) (lf 5436465227)) (lf 7986798679) (lf 774704903586414620))) (node (node (node (lf 319495) (lf 1117009263874179112) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 134704133701664) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 1044936280431722544) (lf 136904298930389) (lf 136904298930389)) (lf 3227943)) (node (node (lf 14026940553) (lf 94566456573996) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 8560036922513145774088) (lf 16644571321) (lf 16644571321)) (lf 59930162274341) (lf 3490145)) (node (node (lf 10478164982626875817996) (lf 123158724870216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933703852101) (lf 792714901499150356) (lf 48933703852101) (lf 48933703852101)) (lf 15906676941) (lf 954857684640038923)) (node (node (lf 10846892702916925472774) (lf 868438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1712209) (lf 101166210138144) (lf 1712209) (lf 1712209)) (lf 9445854497302812229816) (lf 109961632350236))) (node (node (node (lf 1663115) (lf 868392) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1103500667773452336) (lf 16040452263) (lf 16040452263)) (node (lf 122059885199514) (lf 1044949475108126800) (lf 122059885199514) (lf 122059885199514)) (lf 3260721)) (node (node (lf 1946329107) (lf 8412670162993851039802) (lf 1946329107) (lf 1946329107)) (node (lf 69823350956091) (lf 8560226073697495678984) (lf 69823350956091) (lf 69823350956091)) (lf 15638257891) (lf 3391851)) (node (node (lf 6375596059) (lf 112157300277324) (lf 6375596059) (lf 6375596059)) (node (lf 15638143177) (lf 6494019607249497178132) (lf 15638143177) (lf 15638143177)) (lf 131407076245678) (lf 13422911560)) (node (node (lf 57727112224777) (lf 136354743648356) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322190992) (lf 828753601907441700) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544902529086) (lf 954848891365916700)))) (node (node (node (node (lf 286739) (lf 954857684640038952) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1103496267042521096) (lf 26941055131661) (lf 26941055131661)) (node (lf 134154915848402) (lf 8560289139485441769508) (lf 134154915848402) (lf 134154915848402)) (lf 3195149)) (node (node (lf 647199) (lf 109962706092076) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 7453115184498247565320) (lf 1466531) (lf 1466531)) (lf 53332287299617) (lf 3440961)) (node (node (lf 5972959255) (lf 7822338327135587500096) (lf 5972959255) (lf 5972959255)) (node (lf 1153027620231119024) (lf 7010438364923710062604) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66527500738601) (lf 3219847)) (node (node (lf 2617548835) (lf 14227783764) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 8781623037976501747732) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 1138814))) (node (node (node (lf 2483134469) (lf 954875276826345512) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 134700107071508) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901719) (lf 8191210143922015158310) (lf 8120901719) (lf 8120901719)) (lf 3162395)) (node (node (lf 3288473613) (lf 8412724198492798189612) (lf 3288473613) (lf 3288473613)) (node (lf 16577405079) (lf 972852292208558088) (lf 16577405079) (lf 16577405079)) (lf 6778806339) (lf 3342673)) (node (node (lf 10537361555) (lf 7822338331533634011208) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 1044936278015803404) (lf 55531042086981) (lf 55531042086981)) (lf 109412288176133265261609034) (lf 918820090991050763)) (node (node (lf 55528357437477) (lf 14228111444) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 936849887629803542) (lf 7449731147) (lf 7449731147)) (lf 2039929) (lf 9150359765465805717532))) (node (node (node (lf 9664798852) (lf 704552) (lf 9664798852) (lf 9664798852)) (node (lf 7449468971) (lf 1103473179177041956) (lf 7449468971) (lf 7449468971)) (node (lf 123159866671304) (lf 8781623053369664536624) (lf 123159866671304) (lf 123159866671304)) (lf 3408169)) (node (node (lf 1812111379) (lf 7822284280641524072506) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 7969786148149640167432) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13134568224772871192612) (lf 3391845)) (node (node (lf 86321998758028) (lf 9150611991234194735176) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166948361) (lf 1044916484389994516) (lf 48933166948361) (lf 48933166948361)) (lf 1957999) (lf 918836583665713163)) (node (node (lf 11745419427) (lf 136347898544214) (lf 11745419427) (lf 11745419427)) (node (lf 12396644407632502292496) (lf 855780690384781344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007723) (lf 8412634117704157593628))) (node (node (node (lf 81000833945388945089052676) (lf 1032232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 134705745166440) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820749) (lf 1071984267011932264) (lf 6241820749) (lf 6241820749)) (lf 3391797)) (node (node (lf 5704491029) (lf 9150539925943575281722) (lf 5704491029) (lf 5704491029)) (node (lf 12953575611) (lf 5534689831825006821388) (lf 12953575611) (lf 12953575611)) (lf 16577798375) (lf 3285391)) (node (node (lf 12819095707) (lf 1008918473831350348) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013001) (lf 7010555462912068419604) (lf 119311039013001) (lf 119311039013001)) (lf 974899) (lf 1026937269984591883)) (node (node (lf 10920940892388331913224) (lf 15436071014) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 8560036937906308562980) (lf 5839167571) (lf 5839167571)) (lf 17248821441) (lf 1008892085552283676)))) (node (node (node (node (lf 1335429) (lf 1116987273641295912) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 1103463281961631756) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215151126) (lf 7969786164642314584102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 6124985639985762959368) (lf 20669939748) (lf 20669939748)) (lf 12986944727638820388896) (lf 3195205)) (node (node (lf 5972860937) (lf 954868679890862144) (lf 5972860937) (lf 5972860937)) (node (lf 1597507) (lf 7453223273088327909388) (lf 1597507) (lf 1597507)) (lf 13282196222757367775272) (lf 3441021)) (node (node (lf 11476967587) (lf 8486511196778003169364) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1044917583901622294) (lf 114912724082829) (lf 114912724082829)) (lf 2007269) (lf 1026906483658653724))) (node (node (node (lf 10000343173) (lf 13690830888) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 134700240994326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865737) (lf 972878685991010346) (lf 66526426865737) (lf 66526426865737)) (lf 3391773)) (node (node (lf 5435957257) (lf 8486529189186280128556) (lf 5435957257) (lf 5435957257)) (node (lf 16577454231) (lf 6493992579054663139336) (lf 16577454231) (lf 16577454231)) (lf 15369789603) (lf 3473749)) (node (node (lf 12550627475) (lf 112163608428616) (lf 12550627475) (lf 12550627475)) (node (lf 15503843529) (lf 7969903243938975268876) (lf 15503843529) (lf 15503843529)) (lf 109412288176132714901618730) (lf 10469212171)) (node (node (lf 125905692565667) (lf 15033172054) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 7969849206241004863510) (lf 14966989007) (lf 14966989007)) (lf 206716307046488) (lf 837755299711893532))) (node (node (node (lf 1138699) (lf 15033172008) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1103478676869480486) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454554312) (lf 111063023042628) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260715)) (node (node (lf 12013707411) (lf 900822187169611834) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 936849886690279432) (lf 105015911276699) (lf 105015911276699)) (lf 1099008067021611234) (lf 3539301)) (node (node (lf 10537304204) (lf 13422805064) (lf 10537304204) (lf 10537304204)) (node (lf 57729796874249) (lf 6493992585651732906004) (lf 57729796874249) (lf 57729796874249)) (lf 13503516619794991923246) (lf 12482723851)) (node (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573325) (lf 118759604551712) (lf 123709085573325) (lf 123709085573325)) (lf 893021) (lf 9150503880653881835548))) (node (node (node (lf 112710479126669) (lf 837764095804915756) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 1103500669920936016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 8560226103384309628990) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 116558702747794) (lf 123157785346106) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819325103) (lf 6124985642184786214924) (lf 12819325103) (lf 12819325103)) (lf 16577847527) (lf 3359091)) (node (node (lf 14966841503) (lf 125358016593996) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 909828289731313684) (lf 1663051) (lf 1663051)) (lf 811091) (lf 704523)) (node (node (lf 90067113590792198824411146) (lf 136347898544234) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728707) (lf 7969786163542802956324) (lf 1728707) (lf 1728707)) (lf 3252619) (lf 125354795368476)))) (node (node (node (node (lf 1597579) (lf 1026922976333217832) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1103509461450686476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 909828290939273254) (lf 48934106603593) (lf 48934106603593)) (lf 3293455)) (node (node (lf 1695883) (lf 954857686116761644) (lf 1695883) (lf 1695883)) (node (lf 12819308723) (lf 8559955857719852957704) (lf 12819308723) (lf 12819308723)) (lf 141302345441489) (lf 3162443)) (node (node (lf 1261056276323024904) (lf 8412724209487914467392) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1859779) (lf 7453250294686092181516) (lf 1859779) (lf 1859779)) (lf 136904835899593) (lf 3359103)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 1062963875027697804) (lf 8560027923010472411158) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147495) (lf 1116978477548240924))) (node (node (node (lf 11074183301) (lf 1008922871206674472) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 1103509462121775126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288969) (lf 909828291610361904) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 9731940489) (lf 1026915281496997932) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675349635222) (lf 8781388844198808289288) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1876069) (lf 3490135)) (node (node (lf 18143888236557) (lf 9150539933640156676168) (lf 18143888236557) (lf 18143888236557)) (node (lf 15436677314) (lf 7010438369321756573716) (lf 15436677314) (lf 15436677314)) (lf 7315742765) (lf 327691)) (node (node (lf 1026915284114751620) (lf 1117018059967332438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 7453250302382673575962) (lf 16040714443) (lf 16040714443)) (lf 141303956054201) (lf 8412580074508629049372))) (node (node (node (lf 614411) (lf 1117018059967332392) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1103509463195516966) (lf 11745452199) (lf 11745452199)) (node (lf 14899888330) (lf 936859785516154954) (lf 14899888330) (lf 14899888330)) (lf 3457325)) (node (node (lf 14161207443) (lf 918836585679126586) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 936823494653018120) (lf 104466155454618) (lf 104466155454618)) (lf 1099008067021611172) (lf 3506535)) (node (node (lf 4228128799) (lf 954875278302806092) (lf 4228128799) (lf 4228128799)) (node (lf 99135754527527676485861384) (lf 6494001592850987663380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040902830) (lf 1116998270033264704)) (node (node (lf 57727649128487) (lf 15033417824) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085556881) (lf 104458168549408) (lf 123709085556881) (lf 123709085556881)) (lf 2007277) (lf 8486457122796149047324))) (node (node (node (lf 112711552835717) (lf 7527136367765052981292) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 1103509466550960216) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418591) (lf 1044949469739221060) (lf 69825364418591) (lf 69825364418591)) (lf 3473723)) (node (node (lf 1237015) (lf 12483117114) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 7010429357724455305228) (lf 35738356162593) (lf 35738356162593)) (lf 1908841) (lf 3375481)) (node (node (lf 6509830173) (lf 13691076684) (lf 6509830173) (lf 6509830173)) (node (lf 13893214411) (lf 1071957876316946452) (lf 13893214411) (lf 13893214411)) (lf 2023669) (lf 15301640199)) (node (node (lf 102815948431523) (lf 1103464381204840456) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972254741) (lf 972878685588357156) (lf 48933972254741) (lf 48933972254741)) (lf 3449251) (lf 10469851164))))) (node (node (node (node (node (lf 286725) (lf 837764092583575592) (lf 286725) (lf 286725)) (node (lf 837765199679471754) (lf 1103478674856214536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544200348022960848916) (lf 8560145024297365651492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3227913)) (node (node (lf 7527046286980976582794) (lf 9150449846254446313516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 483379) (lf 6272523563778688778248) (lf 483379) (lf 483379)) (node (lf 53332690018385) (lf 8781695125257353756746) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 1543675913) (lf 7822320312737077985344) (lf 1543675913) (lf 1543675913)) (node (lf 141300197744817) (lf 8191020978444014092300) (lf 141300197744817) (lf 141300197744817)) (lf 66527500754985) (lf 3506553)) (node (node (lf 6510092321) (lf 1008922871206690900) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 1044916484390289428) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 16643981323))) (node (node (node (lf 872488965) (lf 1026926274868150312) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1103473178103300116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288983) (lf 1071957877524906022) (lf 6510288983) (lf 6510288983)) (lf 3424537)) (node (node (lf 1187857) (lf 94565114232876) (lf 1187857) (lf 1187857)) (node (lf 16577454265) (lf 8559964864919107715080) (lf 16577454265) (lf 16577454265)) (lf 1859683) (lf 3211601)) (node (node (lf 102815008792731) (lf 105561572851776) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 101164465553420) (lf 46734412161093) (lf 46734412161093)) (lf 61030211084331) (lf 3539327)) (node (node (lf 1351717) (lf 1117009263874359380) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 7010555464011580047382) (lf 6376005711) (lf 6376005711)) (lf 16712130791) (lf 8412490002516081475612))) (node (node (node (lf 1122313) (lf 116556688949288) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 134704670638112) (lf 7449485359) (lf 7449485359)) (node (lf 136903762026697) (lf 1071957878195994672) (lf 136903762026697) (lf 136903762026697)) (lf 3260711)) (node (node (lf 14027202705) (lf 136350985551916) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 6494019600652427411464) (lf 1531963) (lf 1531963)) (lf 13134568226422340206660) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 9150593976835685220424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 101165002129428) (lf 57729796874309) (lf 57729796874309)) (lf 15906676909) (lf 94563771711499)) (node (node (lf 88859811084653856798556166) (lf 8456585302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395977) (lf 909820588183601184) (lf 53331750395977) (lf 53331750395977)) (lf 9187586568371679461560) (lf 7822338307344378200092))) (node (node (node (lf 1155085) (lf 136347495776296) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1103509463866605616) (lf 16040583343) (lf 16040583343)) (node (lf 6510321749) (lf 999917876880851032) (lf 6510321749) (lf 6510321749)) (lf 3309873)) (node (node (lf 237589) (lf 8486457139288823463994) (lf 237589) (lf 237589)) (node (lf 11732417495893935505438) (lf 8560262102494514708488) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 128108608643239) (lf 3441003)) (node (node (lf 4228112407) (lf 13690912844) (lf 4228112407) (lf 4228112407)) (node (lf 14564270217) (lf 7453250299084138692628) (lf 14564270217) (lf 14564270217)) (lf 1007735) (lf 112155958018059)) (node (node (lf 57727649128457) (lf 15301853284) (lf 57727649128457) (lf 57727649128457)) (node (lf 1008921229322158224) (lf 7010510435711887654948) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 14093884496544902398014) (lf 10469687324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1103500665089097736) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154714497172) (lf 8781695104366632828964) (lf 134154714497172) (lf 134154714497172)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 7822338316140471222316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 5534689829625983565832) (lf 1466515) (lf 1466515)) (lf 12986944728738600517712) (lf 3506497)) (node (node (lf 5972877321) (lf 918839884214009920) (lf 5972877321) (lf 5972877321)) (node (lf 140750441922744) (lf 693631312992616460) (lf 140750441922744) (lf 140750441922744)) (lf 57731139051561) (lf 3375485)) (node (node (lf 2885984291) (lf 1117009263874195540) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 738672804677025814) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 774704900767809564))) (node (node (node (lf 4630618117) (lf 1008918473160097832) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1103496267847827476) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287332425) (lf 8560145025396877279270) (lf 53332287332425) (lf 53332287332425)) (lf 3195163)) (node (node (lf 5435957261) (lf 123156845821996) (lf 5435957261) (lf 5435957261)) (node (lf 12819259559) (lf 1044909887320227848) (lf 12819259559) (lf 12819259559)) (lf 7181492323) (lf 3375445)) (node (node (lf 12550643867) (lf 918844280918343752) (lf 12550643867) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 7453340366678639755276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 109412288176133265261609002) (lf 954848888546885639)) (node (node (lf 6778331173) (lf 1117009264277127252) (lf 6778331173) (lf 6778331173)) (node (lf 7449862223) (lf 1044936278686892054) (lf 7449862223) (lf 7449862223)) (lf 1693419988264484952) (lf 774704906270769180))) (node (node (node (lf 109960827576452) (lf 136347495612456) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 1103478676735262756) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 8781695110963702595632) (lf 136354476007636) (lf 136354476007636)) (lf 3457321)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 8560081958509419560968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13134568226422339960868) (lf 3424613)) (node (node (lf 10537353364) (lf 126457259802696) (lf 10537353364) (lf 10537353364)) (node (lf 57729259970569) (lf 1071938082556870676) (lf 57729259970569) (lf 57729259970569)) (lf 69826438324327) (lf 954865381221548043)) (node (node (lf 15503515811) (lf 8486529217773582450784) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 104465953177632) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1007675) (lf 8486421093999130017820))) (node (node (node (lf 81000834017446539126980612) (lf 136347898544168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 1103509464806129726) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820701) (lf 972881979022803006) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 117108525670547) (lf 1008908577555529786) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691405471) (lf 5682263784414951669772) (lf 106115691405471) (lf 106115691405471)) (lf 15638257831) (lf 3309935)) (node (node (lf 14966579355) (lf 123158993305676) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035209) (lf 7969786154746709934100) (lf 128107132035209) (lf 128107132035209)) (lf 1007715) (lf 14227767307)) (node (node (lf 1400875) (lf 1117019159881777254) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 7969759141945038684196) (lf 1745107) (lf 1745107)) (lf 141303889002688) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 94566456066088) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1103473177566429196) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104419557713788950) (lf 8560081975002093977638) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211535)) (node (node (lf 1695889) (lf 9150503889449974857772) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 6493920521460625080328) (lf 20669939732) (lf 20669939732)) (lf 123710025179345) (lf 3227973)) (node (node (lf 5972959241) (lf 116561118134336) (lf 5972959241) (lf 5972959241)) (node (lf 5033730115) (lf 7969732107153134878732) (lf 5033730115) (lf 5033730115)) (lf 136904835916005) (lf 3473789)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 828752501456273430) (lf 130306155323533) (lf 130306155323533)) (lf 2007253) (lf 1035913683047612444))) (node (node (node (lf 11074084997) (lf 1117004865827602472) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 1103472078725873686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973385289) (lf 1044936280029069354) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 3288604689) (lf 1026915280154820652) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 828752500516749320) (lf 855785096216887446) (lf 855785096216887446)) (lf 15504007363) (lf 3490133)) (node (node (lf 6862900449933387776138) (lf 954873077937373256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15503843523) (lf 675621310113693716) (lf 15503843523) (lf 15503843523)) (lf 1941613) (lf 10470121500)) (node (node (lf 125905692565637) (lf 1117015860944044118) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 8560145016600784257046) (lf 16040730831) (lf 16040730831)) (lf 136905775456441) (lf 102265050841116))) (node (node (node (lf 106507) (lf 1117015860944044072) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 134702523793446) (lf 11879702695) (lf 11879702695)) (node (lf 14967005387) (lf 114361557975108) (lf 14967005387) (lf 14967005387)) (lf 3309867)) (node (node (lf 14161191059) (lf 109963645616186) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 972878683709308936) (lf 105015911211163) (lf 105015911211163)) (lf 9003074085041039229092) (lf 3359079)) (node (node (lf 1302559) (lf 8265096220299510841420) (lf 1302559) (lf 1302559)) (node (lf 57730333745161) (lf 828752501322055700) (lf 57730333745161) (lf 57730333745161)) (lf 13503584176538181550126) (lf 12483387450)) (node (node (lf 22542605918217) (lf 15033253984) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 122058139484192) (lf 123709085573321) (lf 123709085573321)) (lf 208915397443676) (lf 918820094346887196))) (node (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 1103503968455868496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 69825498701911) (lf 8560262132181328658494) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 116558232961156) (lf 125356808634426) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 6272559594774731063308) (lf 12819325087) (lf 12819325087)) (lf 16040911015) (lf 3391859)) (node (node (lf 4362346527) (lf 9150611993433217990732) (lf 4362346527) (lf 4362346527)) (node (lf 12175202411205714526218) (lf 936849887495585812) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811059) (lf 1138774)) (node (node (lf 90068884478223274941366282) (lf 16644030584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 8560081973902582349860) (lf 1728659) (lf 1728659)) (lf 3318163) (lf 9150611967044938924060)))) (node (node (node (node (lf 1335443) (lf 102261695397928) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 1044912087619141644) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426882133) (lf 936849888703545382) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (node (lf 12416606375) (lf 675614713043927048) (lf 12416606375) (lf 12416606375)) (lf 123709958062288) (lf 3195211)) (node (node (lf 1261056276323008520) (lf 123158187999296) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 15235375299) (lf 7969759128750899150860) (lf 15235375299) (lf 15235375299)) (lf 136355080093924) (lf 3383707)) (node (node (lf 15235080355) (lf 9150611997831264501844) (lf 15235080355) (lf 15235080355)) (node (lf 129756131049612) (lf 828753600967917590) (lf 129756131049612) (lf 129756131049612)) (lf 8121147479) (lf 7379472334386467536924))) (node (node (node (lf 738671712145571973) (lf 1026937269984591912) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1433647) (lf 134701180551200) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 936849889374634032) (lf 8120967257) (lf 8120967257)) (lf 3277089)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287171734) (lf 6494001586253917896712) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 59930430971973) (lf 3342685)) (node (node (lf 18143888187405) (lf 1008916274136924232) (lf 18143888187405) (lf 18143888187405)) (node (lf 15436726472) (lf 7969669061156398088212) (lf 15436726472) (lf 15436726472)) (lf 7315693645) (lf 1138728)) (node (node (lf 125355399856260) (lf 125352782102614) (lf 125355399856260) (lf 125355399856260)) (node (lf 1827023) (lf 101166075904032) (lf 1827023) (lf 1827023)) (lf 136904835801273) (lf 105563585773596))) (node (node (node (lf 1155211) (lf 125352782102568) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1103509463463952426) (lf 12819226795) (lf 12819226795)) (node (lf 14899888282) (lf 972888582535184458) (lf 14899888282) (lf 14899888282)) (lf 3178801)) (node (node (lf 12013756563) (lf 112162668904506) (lf 12013756563) (lf 12013756563)) (node (lf 104466155389082) (lf 972852292208853000) (lf 104466155389082) (lf 104466155389082)) (lf 1892455) (lf 3309929)) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 14564335817) (lf 828753600833699860) (lf 14564335817) (lf 14564335817)) (lf 131407076245678) (lf 954873077803057163)) (node (node (lf 57727112241161) (lf 126459138850916) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 972881979022753824) (lf 123709085524113) (lf 123709085524113)) (lf 17181868268) (lf 954848890023739420))) (node (node (node (lf 112711552966797) (lf 7822284272944942678060) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 1103512765085892696) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101321423) (lf 999917870841004100) (lf 15101321423) (lf 15101321423)) (lf 3522875)) (node (node (lf 10256777031044682629126) (lf 102263037968442) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028272) (lf 666609715228344332) (lf 175926223028272) (lf 175926223028272)) (lf 66527500755045) (lf 3408249)) (node (node (lf 35736342732817) (lf 1117004865827848268) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758980291) (lf 855765297624760340) (lf 13758980291) (lf 13758980291)) (lf 2007267) (lf 15301640203)) (node (node (lf 6862972516324592599178) (lf 134699301470216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995510293) (lf 1071957877390688292) (lf 51132995510293) (lf 51132995510293)) (lf 3514795) (lf 1116978477548781596))))) (node (node (node (node (node (lf 155659) (lf 864785690750451752) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 134702523547656) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429617172) (lf 1044925280483311652) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293449)) (node (node (lf 253969) (lf 900814489246040108) (lf 253969) (lf 253969)) (node (lf 417811) (lf 6493884492663606050824) (lf 417811) (lf 417811)) (node (lf 53332690018337) (lf 8560262142076933308496) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 5972877333) (lf 900825484362317888) (lf 5972877333) (lf 5972877333)) (node (lf 141300197695665) (lf 8559955859918876213260) (lf 141300197695665) (lf 141300197695665)) (lf 57731273269289) (lf 3539321)) (node (node (lf 87046201075363972919820304) (lf 1026937269984608340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 2023603) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 12885426216) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 1103478675661520916) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882121) (lf 7674701309857208188966) (lf 66526426882121) (lf 66526426882121)) (lf 3490073)) (node (node (lf 1140957193) (lf 11543429164) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 738665108095631368) (lf 12416508055) (lf 12416508055)) (lf 6913040483) (lf 3244369)) (node (node (lf 10671595675) (lf 136352327729216) (lf 10671595675) (lf 10671595675)) (node (lf 55530505183301) (lf 909828289194442764) (lf 55530505183301) (lf 55530505183301)) (lf 61030076801067) (lf 774704900767711243)) (node (node (lf 6778298403) (lf 116556689129556) (lf 6778298403) (lf 6778298403)) (node (lf 7449747535) (lf 855785094336987158) (lf 7449747535) (lf 7449747535)) (lf 2040055) (lf 774704904928591900))) (node (node (node (lf 4899282953) (lf 123151745466408) (lf 4899282953) (lf 4899282953)) (node (lf 3154468903) (lf 134705073340448) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 7969849220534656024624) (lf 136904298930377) (lf 136904298930377)) (lf 3309863)) (node (node (lf 936845489248239752) (lf 11543756844) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638576050203) (lf 8781415865796572561416) (lf 34638576050203) (lf 34638576050203)) (lf 13134568226422340206628) (lf 3539297)) (node (node (lf 10478164982626875768844) (lf 8486529204579442917448) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120437257) (lf 855765297221861396) (lf 44535120437257) (lf 44535120437257)) (lf 15906480301) (lf 11543085063)) (node (node (lf 10847144907794660253702) (lf 16643981398) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 101553310987325458780586000) (lf 1071950177184858144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854496202495295672) (lf 918820091662532636))) (node (node (node (lf 42334217805837) (lf 8456585256) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 134704671424600) (lf 1450033) (lf 1450033)) (node (lf 6510321741) (lf 1044953873154637912) (lf 6510321741) (lf 6510321741)) (lf 3326257)) (node (node (lf 5704491029) (lf 954865382698156090) (lf 5704491029) (lf 5704491029)) (node (lf 11732696719620923834398) (lf 8781623031379431981064) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 16040927463) (lf 3457387)) (node (node (lf 6375596055) (lf 112158642454604) (lf 6375596055) (lf 6375596055)) (node (lf 15638012041) (lf 7969759133148945661972) (lf 15638012041) (lf 15638012041)) (lf 974947) (lf 13690830859)) (node (node (lf 10920688686960707141640) (lf 15435907174) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1008921229187940496) (lf 747687702660694052) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249018081) (lf 85770363387932)))) (node (node (node (node (lf 1138821) (lf 1026915279751708712) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1103509461182251016) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915848340) (lf 828755801064947750) (lf 134154915848340) (lf 134154915848340)) (lf 3293453)) (node (node (lf 1187979) (lf 8412634126500250615852) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 666607513789169672) (lf 12550824099) (lf 12550824099)) (lf 12986944728738600517664) (lf 3522881)) (node (node (lf 2214764553) (lf 112163071557696) (lf 2214764553) (lf 2214764553)) (node (lf 140750441922736) (lf 7453178237092054122508) (lf 140750441922736) (lf 140750441922736)) (lf 66527500509225) (lf 3391869)) (node (node (lf 2886000675) (lf 116556688965716) (lf 2886000675) (lf 2886000675)) (node (lf 59928820162573) (lf 101165136347158) (lf 59928820162573) (lf 59928820162573)) (lf 1108019663920054450) (lf 918820090991149084))) (node (node (node (lf 4630814725) (lf 1026932871938015272) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1103500665894404116) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 828759099868315690) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 2214731785) (lf 9150593961442522431532) (lf 2214731785) (lf 2214731785)) (node (lf 12819259543) (lf 6125057697579801018376) (lf 12819259543) (lf 12819259543)) (lf 15504023779) (lf 3391829)) (node (node (lf 102815008776339) (lf 8265060189303468556360) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926681079912863791333380) (lf 7969849200743446724620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 109412288176133265261412394) (lf 954848888546885643)) (node (node (lf 6778363941) (lf 1026943867054456918) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 1071957876451164182) (lf 14027448523) (lf 14027448523)) (lf 206716307161192) (lf 7822257242551085383708))) (node (node (node (lf 13422895236) (lf 1026943867054456872) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 1103500666968145956) (lf 7449468967) (lf 7449468967)) (node (lf 136354006204616) (lf 936853188446388286) (lf 136354006204616) (lf 136354006204616)) (lf 3195179)) (node (node (lf 10134659219) (lf 9150449853951027707962) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 8781442887394336833544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 128108474425509) (lf 3457381)) (node (node (lf 10537353356) (lf 13422641224) (lf 10537353356) (lf 10537353356)) (node (lf 57730333810761) (lf 6125057704176870785044) (lf 57730333810761) (lf 57730333810761)) (lf 69826438291535) (lf 102260353220615)) (node (node (lf 15503581351) (lf 125359358771296) (lf 15503581351) (lf 15503581351)) (node (lf 12396644407632368042000) (lf 12348588064) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007725) (lf 918820093004709916))) (node (node (node (lf 86321394720901) (lf 7822257251347178405932) (lf 86321394720901) (lf 86321394720901)) (node (lf 91880723694654925561987088) (lf 134704670638148) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241755165) (lf 1044939574134472766) (lf 6241755165) (lf 6241755165)) (lf 3473717)) (node (node (lf 117108525670533) (lf 12482953274) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575599) (lf 666609712812425228) (lf 12953575599) (lf 12953575599)) (lf 16040911075) (lf 3342703)) (node (node (lf 12819095703) (lf 1008918475173527628) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906121) (lf 855785094202769428) (lf 128107668906121) (lf 128107668906121)) (lf 1007699) (lf 1117009265149542484)) (node (node (lf 58827831877675) (lf 16643981418) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 828759099465662500) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204363) (lf 954865381221548072) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 1103478675124649996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1777753) (lf 855785095410728998) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 1302667) (lf 918828890439909420) (lf 1302667) (lf 1302667)) (node (lf 169328146415636) (lf 828743704423596040) (lf 169328146415636) (lf 169328146415636)) (lf 141302345490649) (lf 3408201)) (node (node (lf 1261056276323024916) (lf 954868682575216704) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1663171) (lf 828753600296828940) (lf 1663171) (lf 1663171)) (lf 128108608659657) (lf 3506557)) (node (node (lf 15235063971) (lf 9150593983432754987092) (lf 15235063971) (lf 15235063971)) (node (lf 129756332400842) (lf 7010501420816051503126) (lf 129756332400842) (lf 129756332400842)) (lf 2023543) (lf 85769020833820))) (node (node (node (lf 10000375941) (lf 112158642372648) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 134702523662358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8120901717) (lf 7969903260431649685546) (lf 8120901717) (lf 8120901717)) (lf 3473693)) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270054) (lf 7969732104954111623176) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15504007331) (lf 3539285)) (node (node (lf 1286173) (lf 8265096218100487585864) (lf 1286173) (lf 1286173)) (node (lf 13826064578) (lf 6051207677487115059220) (lf 13826064578) (lf 13826064578)) (lf 7315742821) (lf 116553870016523)) (node (node (lf 94569074278532) (lf 123153758814294) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695947) (lf 738675005847797786) (lf 1695947) (lf 1695947)) (lf 141303956185305) (lf 7527136358968959959068))) (node (node (node (lf 221195) (lf 123153758814248) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 134701315031078) (lf 12819243183) (lf 12819243183)) (node (lf 14967005339) (lf 118759604551748) (lf 14967005339) (lf 14967005339)) (lf 3391789)) (node (node (lf 10403111059) (lf 7822338323837052616762) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 1044936277747367944) (lf 102816351084699) (lf 102816351084699)) (lf 1099005867797004452) (lf 3408231)) (node (node (lf 2214846491) (lf 8412670172889455689804) (lf 2214846491) (lf 2214846491)) (node (lf 12101532535098593321028) (lf 7010501419716539875348) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 110621361574202983892762670) (lf 1116994971498381370)) (node (node (lf 57727112241189) (lf 1117015860944126048) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556937) (lf 127555697704992) (lf 123709085556937) (lf 123709085556937)) (lf 2105589) (lf 8265096193911231774748))) (node (node (node (lf 95118293049477) (lf 9150422824656682041388) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1103509466014089296) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701903) (lf 8560289153779092930622) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 954848892909928580) (lf 9150611983537613340730) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299262110) (lf 6493920523659648335884) (lf 864796144299262110) (lf 864796144299262110)) (lf 16577781927) (lf 3539315)) (node (node (lf 2214830097) (lf 1026932873683042380) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 972878684514615316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987) (lf 15033171979)) (node (node (lf 90068884532267569981440010) (lf 1103458883646619656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 8781442902787499622436) (lf 1744981) (lf 1744981)) (lf 3326211) (lf 1035913683316555804)))) (node (node (node (node (lf 1597587) (lf 12482723880) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1103464382010146836) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401685) (lf 972878685722574886) (lf 5973401685) (lf 5973401685)) (lf 3227927)) (node (node (lf 1695903) (lf 9150539918246993887276) (lf 1695903) (lf 1695903)) (node (lf 12416606359) (lf 6051207670890045292552) (lf 12416606359) (lf 12416606359)) (lf 140752589668568) (lf 3244363)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 828759097855049740) (lf 55530236715075) (lf 55530236715075)) (lf 128108541542600) (lf 3408255)) (node (node (lf 12013887651) (lf 1035944469642133588) (lf 12013887651) (lf 12013887651)) (node (lf 129756332400780) (lf 7010510428015306260502) (lf 129756332400780) (lf 129756332400780)) (lf 8523800679) (lf 7527046286976412385308))) (node (node (node (lf 73735) (lf 116555346772008) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 134701314785312) (lf 3288719403) (lf 3288719403)) (node (lf 8120901705) (lf 972878686393663536) (lf 8120901705) (lf 8120901705)) (lf 3162407)) (node (node (lf 14026940557) (lf 11543593004) (lf 14026940557) (lf 14026940557)) (node (lf 1107989973884518550) (lf 828753600028393480) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 59930430971941) (lf 3318163)) (node (node (lf 10477894764999764770828) (lf 13422477384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15436726466) (lf 8559964871516177481748) (lf 15436726466) (lf 15436726466)) (lf 7315693613) (lf 837764092583575563)) (node (node (lf 125355869642884) (lf 15435874390) (lf 125355869642884) (lf 125355869642884)) (node (lf 1958095) (lf 972867685371379744) (lf 1958095) (lf 1958095)) (lf 9445854497302812360920) (lf 864776898818342940))) (node (node (node (lf 1269899) (lf 15435874344) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 134701986119728) (lf 16040452267) (lf 16040452267)) (node (lf 14899822746) (lf 1044946176573243466) (lf 14899822746) (lf 14899822746)) (lf 3211569)) (node (node (lf 14161240211) (lf 918836587021303866) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 1044909887320522760) (lf 102816283967642) (lf 102816283967642)) (lf 61029942616103) (lf 3342697)) (node (node (lf 2080595991) (lf 9150539935839179931724) (lf 2080595991) (lf 2080595991)) (node (lf 15638077641) (lf 7010510426915794632724) (lf 15638077641) (lf 15638077641)) (lf 16040706222) (lf 109960491614280)) (node (node (lf 26940786647049) (lf 15301689444) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322191048) (lf 1044939574134423584) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 69826438225983) (lf 116558702215196))) (node (node (node (lf 6346382602072256233604) (lf 8412580083304722071596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995960976) (lf 1103512766159634536) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101321375) (lf 1044953867785797700) (lf 15101321375) (lf 15101321375)) (lf 3162431)) (node (node (lf 10671546515) (lf 136351925076026) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028256) (lf 7453151215494289850380) (lf 175926223028256) (lf 175926223028256)) (lf 57731273498697) (lf 3424633)) (node (node (lf 53330676293661) (lf 112158642618444) (lf 53330676293661) (lf 53330676293661)) (node (lf 13893198019) (lf 7674701299961603538964) (lf 13893198019) (lf 13893198019)) (lf 2007251) (lf 15435874315)) (node (node (lf 783720904639398026) (lf 1103472077786349576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429731908) (lf 7674701308757696561188) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3383707) (lf 85770363551772))))))
set_option maxRecDepth 524288 in
private def p25539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2375c6850ddd1b7e34286de8d571a1435546bf8d7e1bb236ec6bf0db918f6375863c8d271c2c34945d58e321752387c7170ba91bde38785d48de71c542ea46bd8e2617522bcc6f70af117de379857888e31af4238400d8bee00322f8c5f1001917962e485e49a0b16946824cd380c2334a2e3c5910b8d32de2c88cb6998f00ec6634cab818632aa041c05d010513562c984d48703018c1c0420580c208120fec06103f907fe03081fe84030184100420380c2080a2dfc5910b7d020602e8080810b017404244d38b26134a26dc59309b5135e2c984d689b3164c26c440f8b2a103a206c595081917062c885c08b8b16442e245c38b22170a09ac05f026932e618b8cb8996700d46594dc78a8617726e2c21b1b8719bc32dc6f10cb536462a382348cbf090c05a82fb04dd193e32f864e9a27151c1cb4681848609ca321c24d008605846c886431a250ba61268161058e344c17486438c861be434046a18d0a1a82315c7090c55370602a80ab041e00ac0344dbf847236f605e827e9b77017c0b68db09b7306b46534d178182345a6dbc035199536d601a804c8c330efc051408d8c3202326d9c0cf020136c60628da89b5f004c0254d1b8146005c08046138062346a2f7c08d0bde184a6cec3bf1b3936b60628daa8d3b1c2c34e4dab80c2094c0514005807e023430987090c02012400281be9b530ecc0514da7817a368a6d2c85f10c615344354da384aa028a6d0c347078d367e04a80a104f93676131855e837712ec0dd4d9b804a01b26ccc09504fd185e04686170c0a012230ec61d01191a0e048809d04f90de6294837885cb023430c86eb0d060b926cbc6130119365604f84dd067d06fe0df81c48deb1c4437a85789b270b8415f4d91858e0b926c7c09f013a157a6c6c2fb04e9362e27a85629b13095c15b46558d7e19526c3c0cf1b0b04040b782b69b07033c6bf4d8181420f926bfc17102011a5637c86949afb064c11b4d7b861e0b0a695cd2b0119089601c82251af3064c0db46158c2a02326bbcd5b060135d66a585991ad319cc6b485b09a8300ec6a04d738b560b0a0f9c2c703e535c612b82f69acb02746b24d6f80b207ca6b6c26b060135ae17182fc9ad31a443834d678e3e19de38886769acb024413f4d638066332a6b0c09d0201355e05e8d569abf1aac34286109abb195435f860e9ab71bfc34545f98bf21aaa6acc2a1061d355e115827c9aab16bc6a9c5d50dfa1c443874d518cde1936378864c9a9f024433245fd8bfa1ad26a6c5990b5d1bfe38086fe8c37186c04646bb8d761b1439146af8e221aba676c285052919d667686748bcb168423a85e49a970a141494d49876a157a38dc71d0e3633ea6a3c367009935161da80a280ff02ec03f4d4384ca157a6a0c191036d34ee1428d3a9a3b07d40468d1d0c9d332601a8cc89a7f1be432146058df2181269ec03306ca013a30fc041011a187c07e4d3b852633841664d398e3a19d269bc29319f216ba69ac64f0cbe09c2305c70b0c1534ce68882709a6317fc2f245f3811a185c2f98643038d34be3208d2d8e16193a692c0431a4934ae30987090c1134a6055820f04e101fe02e803100fd17e604685f90c39349e30b808c9a4b063c0e24d2380d209bc690c60b0cbf1c2c32f46658066012a30fc61f0df2185a2fac5f50cc9346601c81b68c5f1bac31749af835a26ba31fcd190c7d347e384863e8c5b1c2c3164d1d8e16185268dc0bb0095188631086eb0c89346638486008c8f17d43234d178062012a371c7110dc5345612b80bd04f906fe323808d0bea186a0dcc1b9002606fa689c18f03853446046865d0e12184a687c2611a1b06440e84d0b993216b2684c015004206da2ffc71b0bfe1c3638685d48dab1bec2ff86d509c1326e2cc8c9a9a0f027c17b440b8b2a102a670cce10ce9066e0cd819d0b1d34162c884450a3216fa681c4010d6a16c42fec5fd0e0934062ca85dc99ff11a40bd848e99fb01cc1cf4cfb8b32339266dccdb0ce933e637e866b8e2219aa2fdc6ff0bf61a2c17e4cf784ce0bf22f7c5ef0d460f2267ac17305ee33ce050848099e3169c2c885e90582170a677c197004533b62ff868699d700e40dd4ce9830a0bfa673c6af0e221b02672c5c90bc919b633682ff0bf61a2a671c71b19c31c743344cdf852a32ee2ea8cbb0cd9337631a86b18e021ac2313c5fd0c4d336e38e86fa8d731c7435c4cd985b60b7414781fe99af1c0433644b9803a007c25c4cd580e6053a669c25b03fd0f9e2a1839687bf0f7c04a83e699a3164c2054ccf88360fac1ff4195832a064c16f4ccd85b60b7c030819304ba07fa665c0c1009533261b7804e998f034c07845c78bce171a662c0f1003a06f2661c2710c7e1c2432e467f8e1219fa660c4e309d6163a65fc09b004532f62ea86cd19771c043894197832a065c2c74cb9876e0cda65bc5a50b8932d61b6804c996703040264cb184b2158224cc4990bb932ae1d88caa995f0ec41b08338995b0ec41b0833699570d841f24ca98baa0bf438787110d11329e2d784c7194b1bf4365c7110d95328e2ea865b0de21c52650c5470bb9327e06a80df029932761ea83dd0145326e2d785e319331bec64bc71d0e3532562ce842b0b6132466488c93932a10744d94c91884610bc4c54c8f87de0fc40114c8d8ad60a4a645c53b10c5) (q (ReplayFast.packedGroup 6 0x19b46764f1d8d5e1b0478dc465091d180e19786930c053c662d382c11d853c5e2a285dc9e2b03a42034f1383a607545654f119d560a4a5c7c58908152ce60818aa08c431884084810f167118865a28105171d03f60e4862101f93c3e17e8f0d8d1e1c92785c1d315993c26096814c9e0f19ac14a4f0583b207545f74f038a8a136a780c0e91c8d3bfe1b780509dfb09040df4efb85120b6a77cc16902013bde0c5824f03893bae20580f49a6b34d4353469f80623baa196c375065a1a5434f4ef5877e0ce2779c4ed1a193bc604a80930ac53bbe02081670c353bb612381c89dd702ec0264ee99c2a16ca773c6850cd13b9608082be9dc7039407487d89dc31bf436584c49dbf17ac2ee4d239a460dc276ec033009d3b6e2d3851f0b7d3b66222840a9c6f0ca471b84030ae615dc2658eab052938de35986b70d9e19cc71b4ed78aea0a5a76ac3291da712a42624ed18ad215ac74f4ecf8bb20c3a766c5990b5938be1948e2e9c8711947214ecb829e053401b80829d7b12bc75e4ec98bb20e7c24d840a9d8f151c03e82369d8b1694761c5e90b8118fe31f80489d8330d4595820b18853afe23680e71d453af628b84d29d77018c02f845e9d73397c2474eb787ae128a75ac46b1c053ace37e866b19d93ac66b482949d5f11042054ead898e3aae367866e9d53335c6a54cbb9976352a753c6fd0cd6352a752c4a9098d3a5e031805f1d2d3a8e1f5841f08013a8623386bc9d3f100474ec2951d3719cc35b4e9980ba017c0a74e9787da118274ac00f003206da749cdf704713a4637986cf09893a3e370852c9d1b08dc04c808f04fd3a2e007801903793a26707852c9d0f17343734e798b9a39e2742c28519bd3a0e2fe84009d030264047827c9cff38cc1ff4e7d84b606640e84e7b84aa343210ac66b0dce085414c4e798a7607bc38681a19a720b2a0cfc19f0342163a73bc059047e186a739c0371ce539d61c2838d165939ce05e8221010539c62cf85e29cdf0efc19e4e6d84a609f2735c3b107c106ee10381ba8593173416486f49cd314244a64e678a0613f44a4471b8e361bea652cca50b5d399625484ca9cc70e1c1c28afc8e2714a43894e61807603d272fc6c30e1d3976030825d0145396e34482fe9cb316a42c7464f847e09bc3278d6e9caf028404a81d10026013271cc3b71c71395629682e103da0b62729c2f705a63762140c22f017a020a13dc281012609ea728ccd70d15393e175828905b1393603e81529c970b841864e49894e131a723c3eb08321002721c3eb1c85391623a85e5091e1b0c3914e438832179420086b10e4139062f485dc81f3034409a40f381f200440794e3f88fa0e0271ec3ed081538ee221840e8ac30f042b04e39862e0ce271bc2970aea132a71ac0bf010538ce35a870e9c6314dc7024e2f8d5e1b2c262857307fd38b61f6840c9c570b8c1674e138b32384a714c6f30dc214c2713c58909a519e633c8cd719d9340e20e8d029c4b18e43874e23825a1172710c5990b61387e19786930d4938762c98dc69c3703bc2064e19896612c4011414388d2050a70bc3ed08b538566ad82fe9c27105c2d84e1181d60512707c6e10de538362ea85650b61382e6a985ac9c130a141684e07832607fa702c05b00b237fa701cd530b61050e02b805502fe050a700c6ff0b6137fe25485309bfb016c1d586c49bf700440db4df9807606f26fbc593037937d601380b103ca0d340244df3806202026f8c16901ae04d26f7c547073937b604a80930abd37ae12b827c9bd302b4016838d00d9379e13e80a107c10dae1b580509bcb031413e44f387661202277c4ef09e6163a6f1c31b0632163a31fc63f038937861d88338872b08bc1ca4ddf802204026eec0c504fd376e1d286c49bb30bdc6ebc28905bd375615982af0b1d374e1de833e9ba3090426f85529b9f0ef419e4dcd82de36ca6e5c3bd066d372614282ca9b43352c67082ca9b370e340354cb5818632d26cbc3b1066d36362de8522846308c42ee4d4f8482137c66181c49a7706540db4d358c0a0122698c0350095348e1d8833e872b0e54041461984ca1862662c3611b69326e13282f68e3b175438cc68f05fd1c5e0b186c48e2b0e9c1e44713847e08240c68d3503e91c4638786c309191c2e0678d4f02010af6055802b041e1c2a15ac2b50b0e0af2385c0551a4506fe02181be8be7010c2f947098b9234c2174c04305d107ce02c81f28e0302cc6d046f9848636321bcc05b06f11bde2e48c9a8de300ec66246ef80aa366a376c5cd1a751ba601d81b6809300fc02445338b9614ca297c5cb0a5d14c62e585308a5b172c296452b8b9614aa0e1c043038501b602a806c83eb01640fa412180ae0482091c057024501a602a806886ef016c1bb41c9808607220e2c0430389071e02181c681fb010407e437580b60dd2035c05500d507de02c81f68bc317242f042cb8b9a0b2a168c5cd05a10b3e2e682ce859b173416645e38b92178a312c7010c491b3638086cc8dcf1c4437b46578e22195a319c7110c6517c637c85f08d8b1c246cb469b8e121ba2348c7090d351a3e348868e8cfb1a4433e46738d2219ca31dc6910c7518a634886288d871b1436146b58d8a1ad234cc6c50d3118e636286388dc31bc437346d98de21b62367c6f10d9d17de38e85f68d0b1c7437044718d0a) (ReplayFast.packedGroup 6 0x277c29f88be9f333e642b285711d6141ae6a68ca7994e1bf42ba8f22a0d315ac788506781c2105c832cfaf0b65418e0bd8140a0c306b414c505f9ef2103a82ec6350c76335c2ea85710529416e7558e489f1711a47c5480d835e06b440650598b5212dc2c75057835e06b4409505599a60b62829c2df05b6414612e81fe9f33380c35e856b1f31413e0d4884e9d5b3ab414c496f85120bcc16c496992d2119c23487ca92d325a423787e88fe3413c4b7846f0fe1413e23384690fa941361f6904b80761032824c5910512169c2c75047835e40d22fdc5fb0b5d329629b8ca51da5411629f86e6900f06bc0d68806880303a4200504381d23fd2646c6731919410629e832b1cfd40fe366868aa07b15342cf85e0a07710744db503981d23f2a81bc1ed047140d60d4883c880f3a7420350339e722bca80ac6bd19ae4052818c1ad102940be23a85e08dab140c21386d50b6140b636c84e0a05712b42a684e099ef0b8467b50299d560a6272fc1851cbd409e14490258b520aea811c68f1ad9407680e870ea043394414c501f99a63dd280ec6b51ee5406e74e8f72a033047c0a050178a1239aa7a2cf450ba940560d78298911f14dc4475013895a1534295501185120bac16d497192e214fc29e889092e322d42a08970911f14ec29c888e92ab03ac7e547c98f9225543e284670fad2556234846f12a91f26235846508da1f22807c7e108de257a485c90b08de1ee2806c17f0e39402e75582968da71b4436986730d6a402c14b4fcb9da23f2a3f3c5990b3a1f9a805c577080933e667c85aca0130fd4099845ca00f06b47245005875e0e02801c0650475400633886730d6a17542b784049eff3dfc2024f1d88ea3c747234fd99fb227427ffc317076e0e0238cc7190e493ff629b86e69ff70bd416c4ff98b9612a429b8ff7997a131a7facfaf0b613fce647840a9fe303b40114fef99f216ca7f6c17b0f7538062cc8e009fd73cc426d4f5f8b3a3d7a7f4c25304093f9e12e8fe582d60bda7f1c11f1c113f8600f801501e93f7e07082949fbb0f640514fdb8b22179c2ee4d779aee16c26ffc5371bfd3f6620c89ba9faf038408f815099c333846e44fd58b9a3a1266dc2e31a9a336c6e44fd38d6a1b427e8cced19f235327cecf9d0e413f3e219894299c7338c2f14fcd834a13627e5c5b11f931bf47e3c66b0d5e3e027e2c57708013f0e0d28f259e4a16ca7e0c5c91f293efe17085e29e6b1b9c35e86fd19ae3cd42d74fbd85c23eee08f82da9f7305fc0a34fb781d60a627a3c5151e8d38ce71984049883335c14c4bc9987a2f242448c409f6b15344a64fb38a9a274a7d8c54d13413ebe79686fc8bdf02e42f74db98a1636e27d0c3eb1f413eb600a81bc9a070fac6814e418b2239027d5ce0919c2352a7d4c71b0b6114ce256854d0a653e9e17188ee9f4b0ca46674fa389f2146419b4fa181d6340e2ce8d029f3f06d426c4f9d8dfe35327cdc80101d626a27ccccd705293e5e0d282989f2b1b9c37e8d4c9f270b8c3764f918b921b9c37e8ecc9f1f101c7c6ce9b05313e2e0bf81409f13066412d82049f0f05fc493442d885a10bc20c894094f314dc4e74a4794f212142458a469f0b14dc4cd4f8385c20c3a714c5cb0a6e38a27c0c4011eff15dc14a4e29895238a27b1c5c90b32380a6a9cd530b6529e6522848914f13d7e2118e029dc313f47704e938bb63a4a7a4c0b904e9353e0ed8d4e9ccf14dc7334f0180563d2276ac4651e01058e0b181229cd714dc76a4e6989fa39a26cdc0ad1b3509260628e6a83e709240f946f9816a1be27a7c3a31ec500a60148f4e9ccb14dc7324ef981ae3be2723c4651c8d0e5605f83949c0b03046a346ef814e1bba272c4e51ebd33ae7028f7f010506560ca8cea9eff004c00a81ff01420e02707c05700b23822702c093012a07fc01083808cb71e0470285cb0a6a1d24379805500b2196c10d81a90e7538162e585350a8a1df47078e049efb099c1874f7b881a3de607082989eef04b47b44f7585120ada7b9c0e91d453dc622185c29edf110471e41ab8a0206ac29f8e489edb007400881bc9ed7163415d4eed817e0212635c18f1dd903de01d80f6986b317c63585291869399e1958e6493db27b44ef853d12f527b629c853712e5252e2d1859d0b4227b24a3c94b1cce251a6f9c0bb1be53da61f6845c9ecf05b407c4f65896e008a685c5991a1617827b1c315070a0dd27b0c4e71de9334e0cc8cd28f1b00bc1a284c1065d156e2ad81a9035a1e922adc78d035e1e4a2acc5590142156a7afc5830afa16240cd825503a13d7620f84250856265a7adc0c11dfd3d66028804f012a3d5e00a83369eab14f42624ee18b36129c77085ae9ea7178464c85b09e73062c79c4f518bf616ca72fce5f092511262ca8591089139de24d85dc8cab35bc32a8e769e9f04f4054806a9e9b134c7a5c58908193d26107806c9e8f12bc26945f9860e17721e5c5f90795070e0c581c29e8b19cc14c4f438b3a16c27a0c5af1e7f33e414a4f3d831e06fa692c2471a493cee38d8d4c9e73074c77e4f37825a3bea6b4cd6919d93cd62b582949e6712a429b84c69e1712bc26a4ac39e162b0a798c5230a423cbe25784d89e5b19ac14c4f2b8b321782794c54700fa0e7a793c2e319f53c9637e8f238cd60a4a790c1ad1a953ace75985b29e3f))) (q (ReplayFast.packedGroup 6 0x3b364f7853913011c6e38d8ecca2b30174031839c9f9f017c03184608cdb0a14171866c9bb3017c0308097013237647e751578176020a8aac4b109a5454e2c5858305711d7e215843f0ebd4546239849e925f05cc17b492b92561194235892e9ebf119c7af4ee7896606cc26a49c182a6053c0688e609297252c4e0471188ea1c42671c2e319c6352a59cc1ef1c5508660f78218915322a445746218c422aa459c8a968a5b3b9c2964c81850a32028a0c1a9228123f62e685cb11f9453e1f7840ca29b150429d88daa12b14e484a490d8a8214ec486514b83da372263ec05f00c20b7a618c2e321592fb663e8c6c964705cc16d4b1d88ca211258acb1518622c8c1068bf2962b2c54104820f16392c5658a820b17d9320617182cc98fb31f42ef8c809e5704ac7954d9b8902117a165c1ef059500b60168d9a9bf7064c1014b91803a37ea59ec4b109b12a8e5518b491532042459e4aa395562a8c0878b909557040c0828aaaa29309741024d859b0a0aea854c3ed215119b63368292a28f2b5461f81d9183d451613081d0a2870b8c17f5141a15a39446a5513f86fa0e5a89ecc5118ca177c634513987ea04ac89c913ba17a118289cc45b08ba0e040958cbea26f049c22e51358b52449c2c7511f8a82087272fc4671cbd3c1688f8ab51e0a2f8a850c43d214144ce0d48d4aa2630aec897c0db0b1d44b6049809105ed44ae61f8bfb041230ca893c28b2255447e893911ea2570a34011512984c6074264cc59919313d4e2cc8f529acf307c5fd81d515a90b3e1718ce51ace0b3a893c1df03a62afa621cad718860764611439b80fa0e6a892c58d056d2f4e6288c3f05f62f4a891c2e3059544860748b48a23f30447828ac8a23b254c1e2898281a7034c06a858ea23703a478e5119851a0ada75aceb51822077456451179a960b8c67051159d4e35327cec59d12cd3cae1fa845c9383166c4e04eb583b6079455f4913883a3ad2483cf9d1e5524164828435120d241648984291209241e20f89069d5b27242138952928306bc756493b927610d420f8940a22726a420f89c6910f10ac21f8886a22310dc215898a92772634214893aa21f16642ce89c8a0d706bc835510d83da441a885c12d08c144261448fdd210e38fe86183ed025a414c0108e3ea10f3f7414490c3025a3ddc16d82df19aa421c23e8e5c9c7f3ddc71f8460a20f0dcc298452b895214aa27fc4ff13d14416284850b10513df61708f7ca20717242e589a69fbb0a247ee5101825a436a843c125210d104e2d084130bc1430609690c0a1ff3c342f150fd8d3a1a9287dc5a50bce111c28c85bea0d3179c805c4471d6d3d961ed83d3014539960d7900b1cc9364e83484c6896b12d47b246bb81f6364a209c6bb08253ea62cc8fa89c03179470087209ef7335c7bd50f98b523b9287bc12d202143d605c83c88d231a443044655847e1952879c32b065224ca878c28920aa3dd21fec4a90b960fac2fb86c90cd239941fe82969f673ecc4ed5031835e40c2877c43101d23f1635e8cdf0d623f12836d06d0a7614dc45b4eb9830a109475c50ed895214b2620c1af1882086a861d0c3025a388c2309087214d3f760968fdca1d7119444e50c387da430a874c1af035a2042873c1af1d4b3c4475246298c521b1a747c6f309523a3a872cce9215f394414a4fdda15e414a1e8c3d11fb9438e27d84c6a1c310147e98ed2a1bf13fc7244971835e38da447c88f12e143766f1833e9ccf172c65e8e669d3b03a474e50db829a053c86cc03701e9435e0748406927b10d420f893c993316c464c85e2a1ab1a246b650d38206123a868c44d1a45408e0c290230ba9265e0098996a18704b486150cf878a24e272fc3c51cbd433666990cb85420b62864c4af218f150c26950c5a14e1182857c013003a42ba80dc0e92035430e2c683f52183414c00990aea17f025424049f38b92172c4f950bd87720e02667c325199d42ee235896ca173119c4ae4651831a17c43288d6ea16f176426d50b5886e40e2859c4af09ad42060c283009cff39fc2a08539113539fe4ad853b1119396608f90808ad315a473f49378b2612bc72c492b9256119c49b4e0d9c1a19cc14985710ad6380a858c9a30a7622724ccc43d133142be07a814ca15b09ac17e5087812e421a7e7c05f2145265e00e80f4928b0a3c16c442d928a10b421e8f5d131925164cb8fcf1289265e4c28997084e24da4a2c945083626d2855c101056942a6228840aa14f0ee424050a58816176471350a385b60b74030828e9153109445450a1885610fc49e428f851e0a44011509f8966068a706c7071c19427605f83e4a137094c0ff5099a13214e429d8896a133230c2a0897ea12f27c429d88c6a0e341c429c853b1125397e21d8e5ea12b119c7b14e55895a153472a8e70a12727bc29d88c4912b424c29c853b1129424e460854112f9424628a85c4a11f0fa42bb8fde9e1f3c3c2f14ee585d60a24772508d83520a4a845c53b1159422627c83bf066d421e04e817319b142162a18ebc9a1711d42118d0a9fbf3f7c2065083832e06da620cc410cb14206070814ca0ff1b9c83ec689060141ee0bf905d028d3c7620c8f1ca0f312bc27d84d6a0ef150c26c4145a0ba051280fce4f05d6407a83ac47519fd41ce1078298a0e325ec2a088bea0df11a423387cea0db) (q (ReplayFast.packedGroup 6 0x3cf213ac0b502ba347a0e3c1c715ea349432486eb0aa614a422c8afe838f0ef40b98a1304ba397416a845715de05645758df1056647e40fe4087810e137c0ed8d250c921bac0e38529198a2bfa0e3c2e109be076c39a82411ba215441d383ad07562c045828aff04ea063c57a825d22fa2bbc5408d4f038d09d618b84df03b609040e28275195a2a0213ac6490dbe144c67d87250d1e34fc330827505fe353e32486df0a2604547d44d1f89be076c68f805900ae002457a8aed1a9e0b5412e82070401347e1208043037e34cc0c4818f040e414457a400389be000c8f64cc595de055c0ae92068c030edc26f81db1cba2bd40c78d251a9e347c104860115e22bf46fa8cc51501481e582845915d94816575863f85462be2001c003001218fa901ccb915fd48068fe8b0723ff075c6db8af0a3fb0d9c71051fb86ce014232fc6790599061e32f82fb02b6061a8fcc07102a547de8568e51211947d629f853d112d264621b843d13212cd60868113022a2cd28f9c0e501d21e825c3d1f3170e0e2c58051f3871a0e1457f4d35816634d41e451f1802a0ce28f7c385079214a41bbc6a50d3a0dda1e4c385079147b612781dd000947ae2c882c31451212641e885b083a212275ac3bf067d2f862c882c3140d2b0e75a8c42957b037409a4aaf95862af45f08aaf15862af45f08ab2904b201c4124abd958607840f181d715792abe0ed8aae9c430304028491388da11bc4ac47878b3a244a3bac0e51f311d567138eae8e6b1e1c3ba875500ba017c070814b0e691d563c387550ce61c1c710878a8eab018402f8ced052a1d5414182de8eeb10ac3ba473581ca1cd28f4c441081d376602e80610bb208e23c3c7871b37026c04b806300be366a00dc01b001e37628f3c20d04162d4a3c3c09b00361e1c19b90fb067d1dbe235876ea01b11a480650af850a42ba8f2c17901ca2d0a5f0c1dd03ca078c5f051e38a8645626a8c06100be375a543cd511a952a16235901c95072a148f18a8304122a1a8f1c20b041a2aca8f0caf109822bf23b7ce970edd477e04d809709012b16030805f05b92a165428ab1041e2b128eec27f0465476e28581ad1f5e35327a5cf4b20ed47662e5853908de1b9a8ebc2391b5608ea8eac01f07e63d262308f4908b5474e110825705be05ac05151d18ba630562858c14a39f473c0fd8944a39f008c09990a2a39b0dec23e845a9f3f15147cf51cb8472020605e8080a39312cc0d99076a38f01f4096814ea1ff0b8c87f914281c70a1c0718294a38b11a4373422b8b2608aa8e1c32b1da547066db8310a37f16442ca80e91351413e1a38a709e473c8c2ba84c89157368c27c480d901a413c45549af935e211a115c22b037146c62ba8292a08f411c2c985952362202a823c5930b2a411a8dec5930b22148a8d8c1ad1131467e1c980bf233d29d629f91b0948709040e24487882e291c5218487091629d2688c0b91a2146ee2d482be85a30a140f782d0a37306b488a51b381c246ca8dbc595236b0adc15d816f226204028d9cced082e3fba7b3c4611ece116a8d8c1af194d46be0fd82de982b06b46534beb8a8a1352591c16d16452b0e5f58ac315712fae5f581d903aa2fd25f5cbeb03be305215ec2fb04860af26fcc1911bf141ae2cc853f20d5455e0189156a35b00e471a480590e206b44024cc78076331c078813305b5330e1e08d428157083c0558cc2a357150c26d512581a2035422e46038b0a4492053c027062a0e2c30180a7009146a612f8204a34f0ec419e51a588da1b9a8d1c5e7088616fa7d3c9191f4e27228d0c0150099198e27e866310d113f68d0885909fa217a8d0c5050a1627725ccc0352105198e4f1850113d118f628689e2830f061c31e8662953f2a7c08a8b98953f2adc0858a9e85530744154819a8243065c6fc40cd819a04820fec19f03f913a60cc84e903a1467e1d783e0a33b024404f83e0a337110c678519986e6116a8cbcdab1c9d3d260b681349a2309146888f488c9f0634104864e86d7030c1b55195806a06f40db91938a8a134a8c8c5e70945463e257851509a9463601980f4a3170edc18b833ea313137c77b86490dbe144273dc2591b3232c2272c4e51cf613628c3c31d09ad12361d683a70919155e1d685569b2703a47834ca7994e159c6c94ca7994e16ba7e5c0eb08da3f2a1e4c3a3079138062118e008bc3166c2a685e0863b162422e8461063a42f28c2c2f10611460e2f384470b7d4606431917f8a7220ca66cc2db0b020b7403085dd0a8e336230bc03f0c2d1e361c2878ca2fb030c6d4c1731b51096e030825b01452e660848b98a2f733b474dce9b1c8d45e62ce8d68a2ef038471651758a8a3af28b9cf0d228545c623386e6a2bb04b416d42cd850a0b327aac43d22b932f665e8f54955b04140818aac8bef19ac2e68285211e17da741ce830b5945be2a28f4b09b145b627a91289e9309147a4516b80fa37ba295c5370a5543b629b90eca2d317ac250507d8a8e3e7a769c5371da53c060558f0084930d7c1244ee78a8a3b9a47ec5c911f941ce01a8cee842b41cc109c5cf0426085483e50738dce1af43448cd720e60c028b3c27904ee028a74ecf73050a3a728b2c441093d458e0758cec999f11ac667516183f20b7270ace150b5d457e142915d81ca3ac2857d0af2285456e0bf8469091d) (ReplayFast.packedGroup 6 0x2bb402b80db01b206fc00f861b0bea002457d86f915dd002633f80a10126347c58391fb00122a020b1c0d715da055c57740098006284c0048b0719820cfa046c08d02c318fc57d408d81ae2bb406c80c9003a0b840fb808d0c5e058c1e081611609058e0fb80db01b2284c277856303ed05860b182c70be502360fb863101ae2bb40b08cc515e6010c02b80db01b206fc509808d0aba0e8c57f84ef2315157600f80d901b607dc06b8aed02c2015c0df8cc515e6010c318808d002e000c1d080a30ca62c1432282e1003a2c046d880c315ee2a040ec855d09ba34942f9465394260e9427792111de918c600b8003014a0cbc05183b5160107de00b800303ee029419780a307622c022f9c20515e913de1d5921283ef2c2406b8aed02c20b846628af30086015c06c81bf019200741028af5031e0b1c2f981f70a522bfc31884f7011918c600f801700060e841d3838116020f446cb45f38192194c27bc62f0245081616d8204849b13c427b858e837f09342f981bf161117ce1df824d047a362a126c23d15e6093c584855f15e6091c57a823d003a08141278b0907762bfc1e08b050be62c041238af5049a2bec06482c505aa2bb40b186310d423d3c57e45f3849e2c2400183b51b590dde1d383c315fe2e1c2f98529062a0dda323c35f1b2d185e1d382511a4d180600181008be70cbc1e18aff170e0e8c1e342e7877e000c12c8735241905de12080b50316071432086470d2605dc58283a51dde087e02d920282ef0efc6e78cb9066e139c57f8afd06261e34583415584b23512043c0c300a1002e6e5801500162c1c65a80151c0a2bdc57780b5062e2bfc02d8afd16022e1c1d180871606122c1a18089878e1a9434e8f4e810f2bbc05a91f920663324578400b9b960c5c57e800b07322e1c58083451265002e6e580c32341001e001823d048a483457b400583ae076c5788cb315ed000e0018a81000a0d042f94003800a000c580834715f900160018b01000a0e94582817115d62bbc00381091501001e0018b01000a0e8c57f800716060d9465c400780062c0400283a5160a05c4575810b15dd00160018b01065e087c57780051502002c57d816f15d6001c0018b01065e0b9c57981550122042c58183651b6a38845788f3915ed002e0028a81013e02446a78176800f000c580832f05ce2bcc04f805b00ae022457f8aed062e05a40b5816d15d62bec582800708220cdc1b28b02800b2bbc002805715da05a46d7400580062c04197821f05ce2bcc0aa800b160e07740438004865f02dc577421f89ba000c580832f15022bbc30b836706ca2c1c57e8b03091618048c5800316020b9c579804302aa027457f8b87062a0f1c35386a30d2a1b143c6824704822bc457a8af70326087c0ff4617813e0cf2197c4dd00062c041738af30086055404f8d9d0f2a0ce471c831315fe2bf402d8e63004e374469386170d2a07741978af9160e12ec6c64d9d85ce2bcc043c24d010d1e5626e8dd105ce2bcc0aa8363160e2bf40ee80270c2e180602d921280070b9c5798003150218045838d9d15ee47fc3ca800306c22a026cec00315020d841738af30c022c1c0ed879580062a040488db50c022c1c8f0919d23562162300c00315020db42f9c09100a1021e0438afa8007000c583800b813e18046e84003800602bc577400385ce2bcc0ee879502aa002c57f805b1b3a000c584808715f609342f984dd1cdd021e0b780869b5f04245754d9d86ba3742657c19f04091e563ca8b0507522bfc005c00b1ba11e560b88087810e2baa33fc0b515dd0b9e6628daf1b3a2bac020809d23da074465785a909e22bdc57c8b09048a2bbc05a879502aa284c150829d15f6163c17d86f90cba19fc6fe82e715fe177c22a8b049b5f367458480031501353e1b28f5700991e566a787951b2b021c54047958f2a024427680fb160e32bc57b81e11a622bc23cac091013a36bc0e841bf84a246220bbcb0315de042c5758af924122c0c6e88a8115de042c575816915da015c0a58091009600d45788155049a062c77e8b0723c2075c6ca81bf02ee1e4c85987949b2b37445408091009600546ca4efd822a47ec540400380063746581811515dd000e04f8003160e180657c85bd06c60cdc8a7844e80072bbc08a8af9160618040018af3010e481a300c3a707562c0457f800b86ba32e2001c1dd049e055457780af0016000a043c10915dd002639a80a31cba08f4130825715ea2bcc57b8059031e00240e280b11dfa192404386eb06a6374458085290c022bfa8c4c6df15f532be57580c1241e014230cc361234232ba07ecaf123c24622005c34d15f9002639a84df0c322c22003c1650082001c693861f1a7e002c0e44007800e002407e5215841209c2897c0d9225d484e8c58afea40b099c1e180c7241e4812908cb0101860d745778a81022a2c0a907caef06ca042c5814d479a8e2c1a906c0c1014536b6120824715ee36b457a4cad862e32b2905caf924130a9c5795207854e2baa8fcc15902ae2bac77c8aeca067373c26e84ed206513a611e823f0482091457a8af309d22c228f6c19115e236bc0cec19d03322bd40d2809501822bdc119820922fa0d9c58384d723c20784407517d80420cda828c0b300913cf605c83cc9a9f2bac662c2a715f11b7e1508af88aa70c5457e455180b2)))) (q (q (ReplayFast.packedGroup 6 0xc9c4ae43a186d20f7a07ac44101e90e6e07280e90f710de625385a30af10dde6f1833686eb0ea41ba432f829e00dc0a6431b807600e40a843138d7a15b4262430b86564382174cde30675013602682e90a12140c4ee42e989fe278a173c47f226d0b1e010820283ef06b40fb829884eb00d402742719c32135a132c6cb0cd63b5c26342638a6e3a3a129d0111c9e0bac06b8e7d057d08f6257851709ad087e0bc8ee883ef3aac26441c9803e005407841c781d203943ef419d9eba067421b843d130907160728800837f1764185419d9eba06744da41bb87ae0e7a0cecf5d086226320cdc5850b1a0ae20ccc5eb061906262d381779df20ae20b3c3bd01f905866e1829282470a2409141578a8a13620aac0b51a65048e711910b1646429a07ec173090101e603c839c81b7151c1cd408d8b16160c15b408b816e376a026c9471cd22542005c0bd044239b2004c027068e4142001c0fd15d6000c6ca4007804e0d1c69a400583360742001c155160e001458482e715ee000c0618b0100162bc40f08aef00121aa42fa86f915f6001c1df92050679002e0038155160e001458482e715ee000c04983bf1a1a2bcc0ed80090d5217d40b08aeb241e0cf2004c00702aa2c1c0028b0905ce2bdc00180c3160219fc0058eb4800f0554583800516120b9c57b800301862c0433f87350012137427a8af30482076c00386610cce34fc35581c50312062c57880350046002e18b8afd15fe0d141e44007800e2bd40028b0905ce2bdc0aa8b0709ea2bcc0ed824109ba000c0618b010cfe2bbc37c816104e22bec5758207240a002c0bb8af0801700d46bc4007800a2c241738af702aa2c1c27a8af303b6090426e80030cfe2bbc6928d3f0cc205845758159011a1542001c00516120b9c57b83bf02aa2c1c39a8aef0006028c11e826304be09945798af515f6076c0c7800709ba071469f86610df1001e57780051612099457d815b04be2bd402c82e715ee0554583826315e6076c021823d0cfe001c58086f90cba1b141d18aff062e3ad2002c155160e1cd4004800509ba137c5798e7d15ea001c580832f074e0134578803503223434011809306260c5c0058afd15fe0d048f7404d82aa2c1c00284df15e613740268093033a0742026c155160e001426e800716020e9c19784df15e639f457a824b0e6a2bbc001800b06820d9457e8b0309160f341bb86a9076e17d46d18af703c24852005c04d1cae47c2003c0c30c3100160aa8b07000e0ec41db8b0115fe002c57b8005066632cc57e83991cc642cc8f08345126100160038155160e0ec4580800b15ee022c57783bd160a12244e9849d06ca001472b8af28117217c1db8aff07622c040aa8b07066632cc8f083991cc642cc417400b800e0edc57f805b15de0ef4582815d07622c04244832f0742091400587391cc60f2a005c267012a02840aa8b0703b607845798af102460ccc6da400782aa2c1c39a80090016001c57b81db03c22bcc57880350322008c18d9194800f002c0aa8b070e6a001c5778003018236ac9068da315ea095c5798059031e2bec021800502b60d8458081c9065e34fc30b400b8e6a000c0458af300162bdc0608da28017022c5798aef01b62c1436f8afb02b60bec0058b01074e2c0439d87391a21036e39a800715de46241d685df0df2155434d865c81171cd40038aef01162c140ae80db15f6055c57b867f02ce1be20abc08b160a036c57d85df15de05741d68735000e000c0608dab15ea34942a88649065e1bac58085570a5232b457f40db875a0554583873515de000c13a8af704ae4832045c735000e2bbc06d808b02b6055c57d81c715d9036e0aa8b070e6a001c57780db15ee19fc0b386f915f6347c1d38b0100170d84005416780861cd400486610cba34fc6fe81c51dee2bfc0c48af1062e00d401140db8e6a001c00180c11b56483457a825715f63494320869d0332036c174816681b70be469286411a5a063c17180da8333190c0b3caed08b22bfc1d5855306f1058657786f902c105560aa8b0906ce3d8400a804e82ab0d9c10f836702aa021c580832f074e03f4575804123fa2bdc2748aef02b20d9c24483cb2406021c7318b0082c70d9c2768e57067905560058b04810f0db4043412395ee19fc1df83b716122bfc0e8819103322bc457a81e10e2503f6004860081bb03140aa40db9ade081c13d40c981ba037c126408da41e030c0058b01074a2c12004c00915d601040df801f011a0e841de83b707622c1457f8b0102ce016c197861d0d56032419d834107922bf2064c08d077a2c140048aeb0742059c1d88b01065e03240df83b715fe016c30f84111606010430e86ab0c361afc1df8b09012a004426e8333009a2a0457c80db160e16f422783f10819036e1a983cd08ea1552046c01f066e0024575920f1b29002600f800916123ad40048b0901b6036450984ee8013023406d80d91426002457b825304aa2bd457980fd0c82048c26e8d2524022a040ee8cc1160d048e04680a1003e0cfa07ec0d715da02340048af704ae2bec1298af5058e058c064862d02450026905808d0126004400481d903b6351c54040098cfe06fc00f8011003a00241d383ab09ee2c0457f84dd1b2e32b4323834115fa2a045838df501fa181c2fa86dd04e206ec2884009808619fc0b1808d01ae) (q (ReplayFast.packedGroup 6 0x1cd479c88410b2a0fb471680e10d2a163c1418eb09e730f0428585fd10a53c7e2c68e1b224d2e4e21e842b136515762a0855c87832e4c4dc83c10b5618f43f986011e3e266a1e5c5a907953c7e22086bf081d0f2e12b825907953c2e6a58e519ca235aa700c0e120da39344f64b93937216741e085ab0c7a2e4c7858f6f13352e4e42c8c950e0e1a3c21589e517263cdc09682e11f5211cc7bb900921b52e4e48f89e511ea2e4c6ba4d699cd243dc40d437f88fa116c8e6916906fe40121e0c3c1139d13f677c82be8783216427e89b90b3a108c70083c111ea1bf41428d690cd6038484688b711ea1734726897313da3d7a785ce6921ee23d2700c289025a0b6c4f282e11c0136be2329038979b0b8c64c44fd939e21643f984691e1613f46b99011023e10f4072817b028218d466b86251b5d1bc60f1811c89fb13f42d48f0b05121bc4175817720211bc63f98859123e05fc21e80e5168a2f3437881e117793c5e80c82da93c317242e589e09e17273c3f988f5050a26e42ce8f549e0f16a427c83330abd0bc617880a29d8f253c2548db91051186621b86189cdb01f40a74e69886e39b26f5c5eb061d316e2358fc098a739a479d42039d8e25220cbc237032e34a20cfc19f04052efe2348d54971b10ac49f4aa783de37fa54fca9f154e2efc0868b8c954f2a7c5534b279bd60c32592cc5b164e0e1c1c28b24964f314c1c68b2698b72ca462d838b18a924b6215892c9b7f36fc11a4efd9df2053277bc41708153bd62c683768bfb3b542fe83c09ddf16746aa4085817a0212774cf8d1ee53b5e0bc83009d8f14fc4454ec59942442275ac17901ca3c7a753d19d09413a9629b894e9d1f0bf40f682671d8d35762a38e40841b151c03e823883e70a44078418d8b96253a034c0f101e60354205402b805608340c680691aba07ca742d12f02013a0e2f583109cdb03a46b44e6988e624f2733c1d31401398e084810313f1395e2c985451dbd2d6e5ad8a9503aa2d4a719c2e122b9388e1f584029c0b15146804dfd80fa151c11d4df18a8a3f6a65ec53d094e32f2560c1df15810b5e6f880d702d23b920fec58f05ae07f26f1c8d5078a23726eecbef0b7a2fca6edc5431e99374680082950ae215dc7194dcb8a36111485285be9b63174c7c74daf823a078c14c4dad8b7e160c26b4cd18b0a11146684da78966064426a463d8c7a44144a4850f10b118f64a8863d10d12c3e02a805b161d368e20e89aa9b3b231c13589289abf09ac462406d87460e1c1e38d5f00d92c6e02c805500b62c6a6cacc8f081936362c78d8b87ea35de1f9802281930cc406480229adf058c01a804b012634346adc19109e246526a7c5470375351e20e842f108d35163fd85390fa134d601a81bc9a5b37740508cf89a5300e40de41c5838a23fc4938af113e9240e2e485cd1205349e4e789b908ea27920fac18f048e07d2692c46d01d63d12690cfb313a92c0e58187d108d225b21ddc3bb07011c5e02b87169a3f05ac1698abc87cb024404f83e49a3b3a9c2d647d3a01e11b423587d28bdf0e9c2f74d11a3ce000a67cc0c507c915e62bc89f499df3e2c2348e24998b161c2c584f8996b14fc29e8892995b06b4790850120b5328e205858920ed310667c8cec97b33c046908d28979b0c046bb86890ad63c1a5d7c5171e152c1e1718b069753268c29c895c972b2fec61f81d3183d2e4e0f08d6a970f12bc0ab4b09895207da546c10b15192c1e17f8d5b1a992c1607480e50fc51a8647d853911b909860cd82610d41171e23680eb20ba171a581c46708de1fb2580cbad172a13045d44aff992e39c257ecb4b151e07945a14afb96962ab45c94af98b16142257bc2850f7306b43dc4af588da03ac7424af3935611944ed4af182f242ba577c8e915db03ac3da4aeb96de2f340818ba6955727647c38800950306947c941398272450a509c2e31f5125563f9899b12aa278a129c28d04a526d62d0902e931f0df48ea42198a7608624c6c50b237126161d390f48e77007439d494b8a860e7a4a3c46d1c211a6e2be869a927b17ac24f493b80ba369a389c5ab0e2524d61af852292630a3489847b98a6e3a923cac53d1ccd1b562ce86d48f1b16947d1473b802244e239cc53b21cd1c6e29f8c40820f041c55547138b32252a380c55512751be6218893c8dd70a2c82c46df807633ba35fce3d01e50ea61d4838509123d3c87e87008d5300ec7f98e60860b0c142ee425f84be381a350c5851ed51a6e2c1858b05d11a5607780ed09691a4e2a183d7072d19fe2398f768ccf3284861465d80e2031a329c5191d8919262228e3c8c8f06ac81f8d6c8c8b07340d146438582066231fc5a105c635ac318cf0d19c918be36584a50989187e2a38d008c3b12bc83b461b938208ea30cc0e71d05185e2c98f168c0311b47d045f38a2a3c622e3c0eb08da05022bcc9e90a9a27ba2b6cbd9175e042456c43b5876a0f92055c1d30155158e0ae815b0e351576033846f194608722abc437131d155621f842b086e24d22a9c0591a39154609690528a2340a4724450985720aec130800489ff2f0c5ce8109157d13de22185c6899306b437985d50d9e19cc26444e98a7e06bc365866b099346c4263411b808200fc08d44118aea441a1e6c46521dd0f2e04684f88783108c7a143bf85c617921dbd0f31272) (ReplayFast.packedGroup 6 0x1f323eed0790fba11ac3e7507988da11bc4ad47938f2611bc41748678b92219a82ec46f0fe5416e211884aa07740ec3ef8469132940ee232846d0fd940a64b285391385368e6d1895d08de1f7a7fac0f11b29331e6638e2c93332664217903a88c704c4231494582621182097c01f0022251485181f9025e028a471c8e308d623627c1cf8320521f627d0c9130fb522c644b84671161242e48587e308d61f52485c46d08de25823dbc90b08da11ac3db4f8388da11ac3e548ed8076008a3f5c42b11d91e3e83787ea8b631e3c23685b09e9b1a1472a440788da03ac203442d8b5610b2783c4731e99380e487846f0f7923c6478846711b137962cc85e29bb703cc0014da388da11ac3e84d8f8ade0ffa25ac4b509f121ce2e685cb10e535d673e8f069a8f10dc5d44aef95de0a6264cc8410a0a26825e4d167061d264e4f3853912f120ee0d4889c8bff119c2ff89b48eab46ac4c1455185121542281c2891ca90f061e090b913290f0623290ba86e317242e589f085530f0427d82a906e220ec281875523d2110475785d907de348c25183dd0cc920ee1e08371107615142d490791a122e441f68992971f404c41cc47323310dc61b88505107226844f585990a0a0f0427d843701d239a47e58ff511f21fe40d2812d2356461a41cc371078220ec2a18545221e2e3c4d5898b113a10ac64a81a91aea1bf47fa88e901c220e25c7cda3034a24ae21b910f208520ee4d883c0907325744d191d91e121f7a1b8c3c109f620e4420843701d2218c3898ff5034a46ac8bf879106e120e63c883c1095e13ec26990c70a6a0dc23c8c841083a212a3c7c82b08de1e422d8c46b0f1d0dc6419886b108211ac7b142a986e220ec28289d30552108c4df42a990760dc428289eb0b32274c1e08839055216ac27d85b10dfa2e3c6b78bc912560b0a5e4cd6f006a27ac4e98db7009626fc0618fb308ea2f240ed8c20971f279c2e591ab09b625e429a91709077211c5c785ab055220e4161883b1ade24aa5c7c2a9107635bc41c8e03108f10f4215884690770dc41e084fb10720aa42d5886109ae136c20b85890bb210344c48c990586358c7c1483986e220e46a385fc85530dc428183c10552105c41c84fb10c220ec6914861971e135a154c8610b560aa46ed82c31bca24ae71681a506e20f0439a84fb0076363c4958e4f05d635e47d091929b1f00ec0d283c109f60dc439a8c9905c23e8426985451af2393c6c74fa18b16160c7d08e189bcb0dc41548ddb0b560b0c0d28e7d1c9e24ac6c74ddb85520f0427d837110c2376c6f28e030a0a274c4f38979212a27aa701c4fb07820dc46ed8e0320ba180c2064e0386e20f0427d803b1312134c2a28b9101e2417415a90ab1df202447654de5832220ec82d81d09bb7431c4c48dda85530f0427d837110c216ac26b84db0b12162c2c185d90a8a10344c482c30552380c15f80cf02021a0c18742a989ae12c42c4859320b60aa24c4c5830b1616242c98509019e040404e816f131117f642985fd1081363e4358d75103d21861b88d4710c117f62fe884a90c30dc443185cb1bca140c2d583c109f621846c784d2a0bb0b8464c505b81420cfa7d0c0cf057d380e1708303155e3262430c5351c06218264cc86b1b4a3262433c5cb10cd20ee00f80151a12151441d4f0783a2095411a4e038a0a3d8c4f548619ec6380c2cd88609bdb17641864de5991614144d0846513a536be12a8de49b1f12c48684d478a0a26846d789d29917214c23288409257141447c8d7513d5143e64588108a07140c41485051299140e287850310bd0dc61e0892b06e213ec25784d70b52164c19983311b1e13e46a3858d051a264a6c7c92b07820dc427d8331095e135c39a81cd209a3e8a6a3c5a91b1e350c74291ba87c7351c7d0437187820f8c49584af0b5216ac27d84d7089a0dc401a804b1ade37b427c492b878212bc27d91930b5611441e084af0b5213ec49590791a1242246a0840e92570f0425784fb1b46069426990c71256428429a8e0c9b4741e41e049938b261cd46d1492b9256143c416c82d10810f8e1e084af09f6464c27d83c1076212bc2d48593132642141f180930122030c783835d09ae3a142d58d41081e067455149b1895e13ec269499389f643241ef483b8e6a13ec70c84d29073264c41c84231075264e217841d13621414423498989660744046483b9326141441d48399312141441c505982d6326a829c27509b5414623a915aa06711bc7b14987885610dc4c347cd88d61f32817c53d22e1118e6c58462a05311bc4ab501983360012807cf69077240061f68f669a37334c68d482d88ca11ac4164fb3812242fa68dd01102623b9215bc5a9056e0ae40e780ff1a353ea62ca83ed0b1d3e8e2ca8c8f22693e8641c842310753e1e17982f501453dae240816d08c13d865d5810915a53d7e1f7840a82ef0a240bb82da9ebb08d469482369eaf11ac85a4da38dbe10322abcda30aad3d5623690b4936f10ac21e89b69e9b0dcc70b4f4387620dda79cc2e11e6d1dd664e84a287830f042d5863d0eea142c425842b1e723dbc42047198e32178a79cc3eb01d216747a186fd0d5e100c2608ff49d633cac86d47758b56198c1e0850b1d622e4c429884b08d216740728775097e3fd2758c3c10a161e6442583c10a1616a442984230b3a))) (q (q (ReplayFast.packedGroup 6 0x41c4229864f010a0aa42d58521143a208e6d18d528c9f114c2d58e4f213612cc8cc4453a3da12bc0ab864f23da114c41190c30b5612bc2c98e9704021914416c451081e03bc7f948238b5212bc7418deb05363ea2229c5ab1fd61764188864f0b5647b47f58eed2186176483882a908a6208c18782a11582455c85d4823905a208a776ce831bd60a6c49b8c9f21b6115c227893c8c9f47b425781570c9e1ece8f691ef2361193e8f691ef20e2193c3e487b28c9f03cc2c991ed23de0be42d585eb216608042278eed0946021c327464585161912100c5a90402067c0508ef4a3df16a414482eb1c9e404416bccd305ae46ea8d8d1b11c591e9e3d3915f229920c68a6853b0a8244cc41851ed8b561a6c8cc511985d645225c4c7131c152db688c8d7f05692d9e29081c717112c562a28fea8c9f0aa458a91f316da2a645ac8b670162077c3278fd11029479e0d491148f8310fc21587c0925b10fc4964dd98a8a37628f0c4671f8137666808dd91d4147768ea91811aa9475642984671065474e23388dca39f24047a98fc09d43055c85c916e90e7430c4399071115a3a8444951cb8a7227c27e4c0eb1da23f242d6491b8ade354a3d3c91b0f4d46e65818d52a363072407c48239f82354c2e6882292ff1b9c7c885cb12fd2e3621f8b8ca33b368c7e043ff87fe39fc7c889aa9b1f363c37341cb9cfa072c6df4bcd979a2452865ce7d2195466629084d6996b426c18182d8901f32d440751958b3217246a68d550dfa203c822853d101141d62129074901f203c2a0882ea29b453443a50eba1d622b26afcd5f10d146261e8839e94f329e44ea4ae195c2218a89cce191b19068e0d1858e8133018402e808f01324772789cf131db91ece15487b28347068c64748a9a27222a2697c6131b6e08da0facd2f03e93bb677684a2a30f088c6f547a38f3620d403388128f3b1e7c3d18ccf0f39357e6af8926a27744ec42c47eb887a1faa8b8c53d12b932f61958cbca27714f44195139887a10ac4504b9b9736042455c4f139e26012a4ebc09f02691ff63fe846913ad33764f7853713c5274666e8ebe915f1eac23488ae8feb1fd423489d0a007099c8014fe59fca053a5e9c0fd17a5447e6bf8ea6925f24bc75382f695c72b8c4c04fd99fb226725a8cd1116a131e663c82da92ef47d44bb4bcd935631fc5e688e89ea7237423588e88fdf23cc23288e8891b06140bc87ee88ef123423b8f5282ab0eb40aa497792ee150445d51139c72373c70b510d88d625ca820c46b2081431617380a29f6344448894bdf97062ed40818bde954b242c6a94a93952623121a5c34b154a2a6a789c3dd09453aee1b6839e990f3aec6c5845c91d731fc2328d20913f269444f88ea98ff26ac63dcfb1134531be63d89e292af2cc4639838d18dd22364ab853d0a7e223263dc53d13012eb68e5823492af22642a08956974f042c5d34b3f8bce170a57dd0c508b92b8e19589a895b72b5c5eb810917592a4e29f89e2846732bc1194355876e2b7a1a9cd9f19f10d3e033911e86972bec0878109167d0d261a5835306aa0d241a78ada95232a440e98a9286970d4c63d834b06862b8a63dcadf06a231ea570c53710b12ab642983c510652626257898886a70d4c5568345068e2b92556cae1069a321a552caad154931e677c82b49827102c8f18c8e97d344344a7435398fe31e41a98adc95832b047898ab703b22fca560cc1315822fa2275c4eb06ed44de1d9849e9bcf03146f34c5598aa44dc1a9834515a144de56b834718b144c62a18d00a25f1684815510d9f6a254a44fc1ef113d43b61e289809fdb19340f54c5598c62b4c1a68c54931f192c0f546298c52047246cc0ef1c5922963d0846f11190cbe096910b065e362a3d8c8d908de1ec21d5c289131e449a196cdff21da0c541d5832c9073174c80988392079108e2ce84231c1504e6640813919d9226e8c5839691233fb48b748899122226c4528ccf11110c4e2d786fd0dfe1b2c1894e8d80c2017474645738ae61012883c32503190c76096831ca20b3d2c8e48fed836a3652328c4a91fda3cca295d0711aa9092e718852b1bfe092c328510188d6260a7fec5cb1ff943f62a18f319e6246aa87ac3ed22763da2879d0ad117d43be3bb81430e65439e0bc87eca1c309ac45350d18e7644027f4c2391fd208ea85fc69f21773b740a950b981de03b470c48cb8a76220a43dc53910f521f646581ef10f93fb60d284aa923714e43cf47ed8f7a06143f647bb8f7605e47f6891a825f3d7c19d4017802e04ba1e5c2550795429e2f584a28e77007c39d4b0f80ae2c3a055c24101553a262e58e8883130b040c4430b8a7a0c2a2f7c2450bdd413e02e91d284c7172c131408b82ba022a0c3c0b5030d32ee1a9904e958b173465d479588d61e52262cac5239d12ae106910d22d50c7e18f84ab09891eee3dd81850fd113562a184d491c310dc21588e0a01f32e41cb40f9a0020e0404f80f9201d1ece3d98d528c3315bc2e591030c321ffa837c8fd1aa5271620b84a3033925ae2e59103083a27123d9c2a90b9a15942b785cb0f661864473478fa0de1e3c237896a943b17342e58873143a1ecc03388daa14b054c84ac0d1029d4226232884ea0f3176411a4fa19366119c4b24f858f0238c43be49139f0a268a285c99b0a1621023e6cfa11226) (ReplayFast.packedGroup 6 0x17242cc8d4d0dfa19ac04188b709ca223c6aa8099010a44cc203409980ce02641548d4d0dfa19ac2f582610882459462990a705c20ecc1ee88591bd644cc341919711e9098615480670b56098487b881b19da03840a681531df2455c291834a84c3148c13040998552353437e866b07e20262272c8b70b520aa46a686fd0cd616642e4888f1aaa1e4c89987b107ff393c80881331a35020e1548067116e020c0338d4d0dfa19ac2d5851d07fd101e87b88f087ff2164130c1a905322f040708153029a455c77c8b9a8107019c45b82610552353437e866b0b3217241ff888f0106355422087930352417a1ffc067116e444c130c2a91a9a1bf43358067013209841f8c88f1f8243dc89988e284c3353437e866b0b3217247c18d55111a15043e581a91f6d0806404880b08d61b9a04cc82f107a11ac8ca4085909e20bc2339194810725a4373406781062e1c041823d0106021404c84af055216ac16190710402105c03390a10816163426c85d904c1019e20b85ab058616a42578289126e46dc3af8ead039a323c2cc840f01de00dc03342618b5212bc49b91b707e2073c49782b9223e0402100c083055216cc37e866b013216a425783ed1f520a0c7ef40ad955a20a204cc083047a02142d58083055241c42aa85b30df6325c37e86af0cd612bc2c9827b058602b404c820104c2166426c85d90782113c619912b11120ffc42391ce87ff0ffc43e40998aaa16a414491b5013207342a843ff88d639a4464428188d610cc1928556815b41c43e480ac84c326ac235883711be44cc44b40ad8b661bf4357891b07fd02668388da3080d020e14080831bb202b2041c083172602620cdc1a917dd02660418281055216cc37e86ff0c321392041c281010a16ac0568099088247a475780ef01da0b0c2c285890b1a46dc0ab84d919a6176427e85690336098489680831fc915a66bf849e89fb006c8788ffb05e61dd204cc085015a0a0427e80991d4113f614080ad05522e3427e871320e223f46aa83ed1c5a038438985af0df6325c37e86e30fd615a44e49179120115a641c85688fd726fc8bc88f88ad33f4447d44fd851238fa094c28909fa0b6a056d111010a164c2d580ad025215140ab858b0b0612cc0e582c30ad202346c280ff1045072e0e58d74825302b404282a9179a1c4c7349071239d02b614080850b56006c05681570586262409440ad85121cec860406d815a01b2094c14d02a604a403b8e188f9b44dc25147c78586319a140c7c7082e38f414047c785020aa42d986fd0f8e1fac3e680850b5614d483884d9058626248b747eb85021f1c04282a90b661c1436187eb10f6172c8dc487b8f1e21ce8bb8f988fd714e48e589232052351482889d48f9b2c0c4bf47c785023dbc3e389830f8e0a0415485b30dfa1b8c37d8c970f9a25ec4bc85e11e0e404a3e6c7c7132625ec256854d20521b5449947c7855216cc37e87c713e2476440147c78e2616ac15485b30e061b643e38f6308de1fec81587f88f8f14d47f547c1921a21ec4404569858620c2033c5ab058624b43e0888700ce11bc50c8d548aaf155c37e85ad0aca15a22abc6af1b1d10762e685cb11cd0a0615487130b5e1bf438186d9050210745d485570fba1f34815890a883b0a0438982a90b5e1bf420e8d470aae11ac23687c685030aa43f58280908f45447934823a29235c411a47eb8ba628722abc6e71f8225aa203cf911aa615942b885cb2206155c20387fe8f93354c2b285578b5a1bf4705897f220e440a229c0a11a0d0216042823d08a6155c6ec80850aae114c15485ab1ede430c3e480850aae114c7b78713055213942d686fd0dfe18623e4c8a9136e1fac8f388468f4f162485c840c8c3319ac86191d510e644cc8e988f28aaf155c2a286191922155c2a286190f4e0aa41e088fd1046354a3d3c55708a6393c80881251cfa04a40ab85831dc9155e22982a90b5643dc7d887130b5a1bf433b87a71ea61cec86d811f1cd2268c168889c89cb41c4861906e88a7021411e845309ca0bac8d8445389ca1c4c22987c905d60aa42ab87c911b120c62c48af889cb2c54272864f882e38f2272c2a9010a08f42298eed160620c4327854509ca136a327cb890c9d20c677683070c2e0aa458a84531dda2c0c3418d9f0c9e0a2465a802110613bb6042823d1e7e3bd47764f3fa3622c5277ac23d051240448658ef9057e160c76784d889cb15142728156962b114c648845305522c541404eed8512393c73e8c78962b1f24411d03917510a0614085651045155e6a38fc10aad114e22984171c7a4444229c0851ede114a46cc8fd143a382a229ce5708a518662c98ede88a7021411e871320e20aa4140cda310463e4430c4085971a16ac04290a91629021604284530b562c542f58e990552164c39d83ed11b217741408e1902a603848cc893705063cfc2d94b158b562c54042907105523bb486183c120dd3bb622985ab1bce17ac22784a28f6744044d54085810a12bc0ab87b2943b42d45d447b38f6602148f788fd20e20aa441140858b562c540428a1d23622e2614482eb1c9e334c63c4a1d810a114c71091b1055216ac29084530512404465a8ef900260074078834a8c9f41bc84c85991fde193a418c4810702385a042c5ab162a02123d3c8fd20e22e22272c4e50119193e41887a6810b)) (q (ReplayFast.packedGroup 6 0x20940d4887e9113222448d478f8b4e16443098153029e03448c6878f21b924be4978963088e225a4b1c92f0bce258c2d385be92c722944974955980204445ab492f85821fb2496cb5702062e5a492cc7502222e0a48dc91b0206042c5c0491b967604445d947ed8fda05ec873891c922f176413d8d651b5608e2488c5bd188e04445e5490d8a2a2faa44cd03511311c8e34a840c88330aa47ca43499bc20d22209c41908ea11941f589b508261c7c39186af0d86434c75148f183523d12471c5eb1c39237e2738e6e91b703cc5a248d981a63982083caa3166a236408381111539236659a8a8d151d234e44e826b12292346116827a90f70ddc7a1887a9197438448c48c99ada222a454c0a11b3122960439190912f0cf419d8095234122362d38b3e91133be40a54887956a1304568462f8b0a18ba0c7c2a90ded010e021818e910314542e0487d90b209ac45b487b877a12822a9c26b0ab90b9625988391d5d091e0fd82e4831f063c123855290af1e9c269484f888a33c2423c5451fd11ec673e914505b11c467738023036a46aa26cd18506121c4417787b08967151425981b309b120e62c48f9f191d20de6fe8066905f169c2f385c09057373c8c5833b10470c6422d4815a316469c1cb47d58b4e1f52407d08523161a4a405c3ed10151fde1be87f690171654826908290131a6c26947ff9196248a3fbc3f3227e13cc22d45638b52158a3f8c85510da1e6c83a884c8fd71c942f247e793b211944d447d58bce3dc23e7c1ad1ff11f2e48c8e4312511f267238ce720e91ec603a80a28e1311d42d08e4b0e111e7e48e846512291e4e6c28d0f1a1a358415c478f8b1a102a3bdc53f10211dd62d3859120320ad23afc0031a22083c5b147319b663bf225cce85097204020c4c28905d6062480847138392453a388c2370476064c88c46ef8bb20c42322c9d908ce2602317c5890b1a46d2306c46b197917c629f85f087fb06bc14283fd1cf117ee2e487108be306bc7fb45b199720e722cec9d921da254200bcf87002d15a658e88568ac7361c812455781860e7a2a8ccab073113f603d8d4e89cb3f3c8e680a2898719ac33b83f087b30f6467e44b786c613e223bc3371b2e0ef48b44463880a1b7a1b4c3691e5110f606790da880b00847d643f199da3964166438984622702190c16d1d4d0c4e1f6861885b707e4051421f9c922bfc364404980ce01244b9804900ce417416d82a90aa23bbc10f42db8092019c4f0421f855215447e0804900ce26f2100c6fd0e0e07c633586770d1e04e20aac5ab130e255208dc373049502c61958404809305540418067016207c44f68c1505520a2448887d512ce167464a842b02361bf43828707050e1b2c31986270d1e01220f8c0b102aa0aa43ea88df050a3e7408dc0e51e8102c60f881550552020c03389ed1f8246c414487d11c0638f46a686fd0cd6038c7e091d10e0e1a3c38286270c661b2c20b8049994e069c0d88a7502f2039410f811b0602047417080b105b6047c09f80550dde183430285f1063e01220f8c1f1121607c40aa82a90faa080460a83f101d620aa100c53712b618044b141f182aa0aa40f885d3040107c66a686fd0d5e19ac7e0853712b61f3c0aec0eb0532130c7bf415582aa0a2429e831308de07c41908ee10552057415487ff0fee35342d486fd0c5e3ea2190c2a90a7a329c0d88a7508de119c162832706420e2421e87f10f1e1cc42cc8d4d1c5a1bf407086e31e820a1c125443d9ede1f0a0f8d1d10b61055604191b102a905763f38ca482ab14f4154843d182a0c4c53a846f08d61f7448587af0e5a1cbc2cc8cdb05c62c1c0f88f3b0dee17ec0ae8154887b14f43db8fc111a21efc48b892523863aac8b143138a7a305415483f101c238b429e82a906260cac7e0884486270c4c2b385651d21101e452846b08da1e7a1f8cf350aca15c47a0430b81d23ba2172c4b70c890ade6688dca81930a3415b405f80be0322132c08f1791084e2e9821284c3025c231425188d60c2a0d0c0bd209d060e0f781a0810b10cc7e44083855202140418183182a21aa0c1c53d13050216041806713c9020e04280670306155c04191e107e220ca041c0850306020c479898d10a5060e20380851a9a1bf4335806711ea02668bb8cec810b020c03389ed0ad202142cc85c9013212a46dc91dc8133353437e809910c5021617c8973058a353438286c3139e1df43bd8d2708ce10f479d890708ee123c128856303060b92041c2611a9a1bf433b866b0d96020c033840713da021427e88f5103e06b427286cb1e661334132832701c247a446944fd8bd633b40708153029a047c16682e11bd608bc68044079a9a1bf436585c90ad21c4c3af840709f91d7e420898d035a3ccc473471380ce27b44b98fc108d6266a30cce9906fe43122b4d0d104c1101e23584068aaf14f41f8913a8aa3019c4f644fd906613964c681ad1e66236a130c06713da09842728c151065139660a8fc108de1e62130c97320ba0982203c53d0dcd0fc64c688dc84c316642e489ed1aa9080660a85b11f8102162f58d0105d6461c727408380ce020c0428977055229d460a8814810b020c0338085111e0aa483588111a9a1bf404cc1ad22ee0992042c2a91a9a1bf42e4808300ce41ac042880f040102164478c148107019c4f282a900ce) (ReplayFast.packedGroup 6 0x250c499826f1292254c2f9818d205e1c7c2f2479592a60ff44a185f311120bfa1fec3fd0f2a24221fec3fd0f8617cc137894901ca05e441482ff035a40821fec5910bce220476283fd11a9220644088c9888638f2440c93f04de2524499818d12720fac20f90408f2b0ff40c488d48be70b841378949031a17cc46a8289105206b4464893901d20a6433786e111020b644a78ea503da1e546ff8d2512660dcc8b587c2919306244848efb023e09bc4a48829035a169c0c6894f1d4a12a479b87c301ca33bc14c89430cde468c36790e291030a242d38efb1df2415415f48578b4a2202137c9530be6235442b89430312242413782e119d222263438c970bcb179449f426f8be6235413785a702ed215e2c885e710ae24e4444893f10520c2c0d48df1111522262358dc71265215e3ea826f84de1c262f988d484df09bc42b90c30e1214542d3818d0bce468c7ed8e1d127e24e429a8a851265215e38484af20921454160890912a61d8c4868ee71be206d46478943127224fc3ebc185223509be38484af0512145416089090b4e16443b187c301ca05e4137890d1dce06d46c6426f9052222c13787b983524082384c2c10e121ee44a185e71212254c414888b04d606a478588d5129a167c0c68e1d126615743e18be91e723c3a3dcc2c11212254c414888b04d606a478588d5030a09bc344866b053203840728f090f851c2616089090b4e254c49f8df11286061432088d507920b846748f0d0bc9190e07489388be7254c321888b050a0ff44a185a70e1224241608ec309f617cc4a48739129d17ce49f84750be62534414908d0cd2325c81e894e8c870ff44a1864312a6185c2f487b88c870ff44a189530c861ee64848709830a190449f464392a625242f482c11d4a24fc38484671aba24ca320d173077d0ff649f83fd1272466c32043fd81d20a1414a86691a72254c2f385911d3a168423589331942222c3dc89090c86253c70e82e107fa25223dcc285224607bc4a746419212254c14288290b4e468c27d85e705c64504445894f0c2e1ee44a4452d92a616644a48ea51d8d0576357866b234a11b40ae44d5834a020a267c53b03de14b467644b584d60aaa1e4c289219604a219cc2a91f810c2626a8066855706a410c8dc322650a7e43e891e84df232441441c38a72404a0c5c68f0ce619f409c4163836a131206bc1b50366008a06ac5a7058502ae1c283c9062a387a00ec6130316244406a826f003a035c1b78eff009e024400881c3020602ac0808b0a8157062c48880d504de007430980d71dfe024404a836f009e004400a836f02c6040419c8889125a137405541c381aa184c0c5891104de007406b836f009e00540088eff012a02441338163067213744b381011111035e48d8955054e1f5c12081d30386190469f860b0cc2035c59781110005007613780d5031600d4664804b12360244155801d0afe1624742401d84de035466480350096062c48d82ab053e0244080801d1bee163c2678f6c84df03541b38edc81af02d41078dc102f209ba06ac0d501ae3b741b2892e81af03544ab8911031624945ef82a7185a12d418440d592ae24440c581e103b6035406b8d6f096a1f5a06bcbe5054e24b206ac18b01ae0b0c488895703c2076c33280c312d200cc76e82a90e6a099c06b861301aa0c3c6f585d913b2209424488571f66198c6158d5b1805035607880f310020354757817b13b125a65ff8d6f184d255e06b895712d20dac4b58c7292d32444133818b01ae25a4061804b0cca00d44bf892512aa0aa4260885b09b63b3c161496992ae2634638810b0e162ec24abc6130786035c488896b12ae099c4b488330c26258c187496b855221a2184c1d3061124464b589111ac603046db805112ee0d844c6cc7102222dfa4bbc97f0316246c15387d712aa035c309897706ce24924bbc4fb12ed25fe636811116f925de154897707063ffc73a497783ae130442d91ab106924464b58911188e04443858b6a92d70d947108edd00a2013c5b580910022040c0808ba492d3062c06b82c292c717641cf4911988e042c5d2430983b630120c5c3091a7a2bac1b28051009e02446ef40d78316035c184c91118a204443858b6e81af34f40c589630c260304184809115d6040400880d7009e052c22387ec92c7062c028804b00662dbc088836518a124465d38c508f1f169c2e2418b8f1e24440c5492f98ea04440858b830e162ed2488c03500960244047827521f614646b785a5096a16fc2f483310fda1cc44b144b586ca09d20c5c92f03161cd427d878f0b4a184c2df85e70bd21fb40a98033096a07347f98824896b062c27d878f0b4a16fc30985e70bd21fb40a98665012a024c0a780d100661cd42af84b483171e3c26e8613031614642de8edd00a2246c06082a70fae259c0888911165e02ac600496780062dac0558b568faf30a40888b5e83171e3c26e8613166230140c58c49015630b43eb892f86ca3d623ebcc7502160a9c5da418b8c262cc43c78d6301822f7c5c180510096044409e90fb002231d41b58d7f088a31cc63b8ef90912052c07487d68157062c05581d31485137e26f81db10bd1e3e49790bf0f1e24bc30984451049258e89382be91132d7c0818b9e8f1f24bc309878f0cca22223c7c92f012a1e3a412c153029e03448c64807900e))))) (q (q (q (ReplayFast.packedGroup 6 0xf4460e80a5018202ec6088b17071a00b4036860f0c2217d43558985184a330c60b82fb0d0102260ad8159182e0abc5ce406d8012162c2c3858d01262954103820b03fa303a004cbc300da2afc0048115183d01b60048c1f000212d41e88c1d014a02ec58b8bc3091630641c6806d08ca306c1d1808880db02ec58b83d1183a30641c68009183e2f0c24584b5014a00b430886ab079d00a65e183c1157d002600084b507a2307404a8a55183200246118029162e02ec05e8abf158630446fa8607000e1b7460d918b09ba0aa42894029812a306425a83d1183a02941c680291822030455f806d0e2a30946588c1907a230741c68001096a029452a84ef08aa306c1d183c709063eca036cbc30d4a182c1c381aa80530f4403284b504ce00bc1b280c680130d8c2758dce800300041e88c1d184212245e1400187a2307461083a5000201b460d831700522c5c05d80bd157e3044122823f0116309460786a70776181403a825f18323c14004402998420f4460e83a500521844355808b1822030410c4029984200040368c1b062e023c24e8abf018230445e18245047e309460783bb07063c040148be316ba44940c988ec893b2f0c1c3810f16b90e1e0228091093901b61e88c1d074a01b4352869d070d12766d984fe870f0f4460e8f4f183101b625a83d1183a02941e38387162e02f479e8c1080030f4460e8c21074a000458b80bb017a30440458abf007e0f4460e83a5014a1a8c38b806d09fd022e25a83d11e7a3072000c001178501b677c8bb8800301541e88c1d18420e9425a80930a0a022c01f8001157e0304608849d183601b4103820f04162f8c7038c0e893b00fc55f83d11972462c1b28367093a308c65b82a90ef1141625a83d1183a029435183c7071a306225ac3d1183a12d460f8343183112d61e88c1d096a308c1a28c18896b0d0446f8c2507a230741d38341014a02540488cb91832306c19b834700b60e1400f8abf018202ec0808bc318222c5c5ce84b5048a01040ac8d2a896b3c046648be288cb04ec22c8bb887a3030c10ccabf1786024410c43c189fe043c6c18b5c843313fc0878db316b906ae0148b5c82c328c42ee40dba07e06aa03cd03b01b6081c86187ef19160f4403c80db096a1e7a03cc3c100f20584154903b01b6081c8618465043215a453a911521122262232c50500f3186c23290851972036c103903b1a1242142a185930b52366c03c91271e860e5a30dc61d08cb1194645450582c247443844465a076036c10390c30fde2bcc0b080db08ca274c28291e688cb2bcc475816108ca3264685898a82c305843f385930bd2371c1e041618e12058472087e682c31f9c06d81af040e40ec86187ef050a0f440f7816105c236820b0c16104ce0b040df42199032119440b4161850a036c0d781610431136610c8ea90cb10f464d1846513a9036e81d875f078243ac03e854707a215fc30d807d0a8e09e413b8e6d1382049c06d837b23ad0f4681d90eb0782151c03e8d9b09b2028404f837b07a216c226cd03b0ebe43ac1e0854700fa13642fc861a89b3366c2a38e6d09b2049c8b3415182a207b47f1475fa1d640ec1e091c70ebe0f023b0c1b3036a44e23afd03b0f3e1fbc3af84650caa276a3afc65513551c264cd8465139d17862e98b8f0bc11bd60dc827b17e912ce2d285be81b7036c6dd845a80c712cc8b580631c9a39b4068831701ad12ce736807d096604b4423406380c645aa369c17f0d1e18ec18090031f711a4672680e119da19a43358d390d123a3c6e4465585c601f432a86890cd619dc6768fd7059919566b582671cda37f408f8a8087a30f4406d4297852e1b4c33884cb0ae71ad42b945418a821af21c4c0e91b6238da1bac38903710c56778805080d70c541c583750d2201aa321ce1b1fe117de3af8b508be7386486345e583720ff4528452d85d60a2463c44a59fc2054a1fed05710b606a445c432d82e63972101c5a5212100be10189510552254c10189510a5a0ff4484820312a2353437e866b065a06946a588d5005e43dc3e1432d840625446a687030db216642f284a5095e0cb22f2c20312a211ee83b806687fb00bc3e183fd05c20b8c79b88d487fb0ff410189511a9a1c1c34786fd0cee19ac37b894f0406254417e8267005e1f0c3b18fb5105242b444583f111aa0a2449b8837034a06cc0da8299191e190a1fec2030a5a2542017c137040625440178049034a0ff40728b8d20c905f62ea8c8d1aa900be1018951005e05f21fec20305522542017c20312a20aa40178949040625441f68e2d221e03842d78f410e0615d414186d9126e0cb64a68be909c105f6154820312a224e4236817c84df3384676418d834a43f20bec5551f9100be752820312a2254c1548d4d0df6325c1c1818d0dfa057449c826f128600bc67d84731bca0eb42ca8a751116151c383868f0dc619dc3b08ca7034e385c7b48edf127e253c1b9811f121211ec2548531059a0bfc17e817d0ca900be0c6820312a2254c1548d4d0dfa057449c86e30cd61b2c37d859905c2253c2548ca51e6600bc84785f7065a1bd446a81ed05060b62137c18d040625444a982a90b323a945df420387fa250c1018909030a1e52101c5e50b2217a410187c31d8a1c22101c5e51aba03941fe894308d209bc4a4818d1116080c80a45e587fa) (q (ReplayFast.packedGroup 6 0x43a486f885f10220a1439e9135058e218c0f78e650e720d3455845ad903e13fc07082cb10a60aa482d8eb28b470b2c87b886b104e214c2d188410fae212a2d1d0f710d6209c2c3c2cb10a613fc0708f3705c233a487286870ad6325c33f8ce4842308444134569830a1902108c2110f3113fe71684ff10d20b2c2fe451380f242d227fc513059601e427f88408a270b2c435884110a6209c2b4879902fe03ac2894569904e21ac42082cb10a603a40c290af1e12207a2b1ce47109502c623580b0886f160c21b42658bd609921d1c59b0745057e257890c819b057c066450fa3c64412285ce9700f107160e2880089d300cc7894495a2b2462221fc5c90bfd10de2be883088230a74865440393223f62132c09104c90b2e0c1879909d2209c108c0e50421060e20186ad192e1acc36782cb10d2060c435843f10822234223802f1096168441784fb0822207c79b82e10bc6218c6d28e6b0a2a2162208c4030d6e19cc21f884101d233b2201c2cb10d2060c21f8841111a111c017884b07d6105c2f380e90806333c194841110650b2e0c1843f108221ac07484b50dfa1abc165802f0552210421b85ab1096113c4158ccf14ce319c5bb85a91066148c25788d921f90b2e43584e9104e10fc42080e9096a1bf437186af0cee10dc4258f5710660f5c75185d31e52218c1658810887f060c285886905523dbc017843f1c7a20ac2878523217e315424a8adb1df23da2287c3ed055212bc49b847b05063f0a285c7d5030713a4413850f1082142c40880e910d6218c884881f050a33b417181830cd1104670e885885970b2c884881e8597284c17181ef167211cc165811f0822117a285c50b0a1e21042c885e70c2e21645708563194220ca2b1c0e908d60cac6e8450f9192142e27482c28a0b038471d44e98a0a143c4348563082e13a4420910f055216b437e867721ee207c6208d1d01c206940418f4b027a142a2b1c4e91c7a2102287ccf1088613a442045058a0a04fa274c84b09d221a428785eb0ac620cc834802f083603a46ae8e1d102225c442c44e987ee1e442748fcb0f3113a61fb8791221e212c28788670bd6218c15485ad0dfa1b2c37187871066387442c84e90ca220422b1c46b09fd155e192802e89ff062427f881e8a1f2b8472b850e84871b9c66f86fd050a12d440f818910d1084609f82110486232442042438f3205e42ab8243103d155e2b186890aad158e3cc86af1d7e212a2abc79902f20bfc170884b08da3afc80d86b7050618ec78b42118f3205e44298211108221ac289cf1d109510ae36986b684231e644298179027e10ac40f828904220a64338866b0c721a247c58fbd19d108460d2821088571e640bc8243a15e21aa108c4690512218c2e582110e3a3ef467742118a6a2b848bf8d01235616dc651420f88d2083c108907a827f1e6443480e5055210ac413817910d204fc37e8d4d10d504fe413879910d218cc3358299052a33b40d282830ad6207c02485af1c2a0e0c38382e10d1e0c041218bd91f7604fa215c8690f320394154886b096a3f4437e881f0c66404408f842b01ca11a4831442b90a61e64434884b0856443c2f582a90b5a1bf4072866b0d5e0a6475f81a51082020c30f8e1d0a1743a442c45058f32466c0c48841103e11b427fce9d109513be29b865089d70a640d286d2896b0aa46a6408580f202144ca44b3a19a04a224ece3d20ce38b2244cd9d10d5119634f855700a1118e80d85712039115656485bd15990f460d6826b09d2263a1e7c99500f20c2a1e3c9f505c6249a1e2cf8d08050f063708aa6877714542594069a3d2110401d806887533a8c78a8325127d0e962cf8f0e8747167c2d189ca870f31145fe81df15b10c5e176830e855f40c442e81a911750a2e2368fc884bf08ec83c807b03f6008a11fd0c723c61e9a10ccf9b1bb5082e8ab882483fb1a7c41241f38b26150c76f90111c9e0bac099813103f207cc3fb84c483e7150c00a807b20fa1c448c484af0a4106ae03190868337047c1708efa82b70fb48e681518e260cda01bc03701a20524078413d80fa0544106413b95b2076462240d9834a463a063c2e1025102ee29280af85c6063a052c1b9014a22dc16180ae814b02ec05290e920da329a05dc2a9014902be13d829f03362162052c27b1abe06e41fe82c317dd025e84589d481172d545b481df152d0226044808b15d2077c606408b83ca078455d4089989a2b3c0f18bf680db176459386ee80d7024c12c88aa805b0f14017402b8a1626a2000c001178500a67458462804b011c01740098c460472000c009157e00945ae8111183e0d940008050804b002455f80010cc90026022810f022a13fc5ae8c1f019e00a461080090202158c04f918b067a306460d835d07523072004c045022a307c0148c21021e2d7427f80af0b1a161c2c58009162e009415782890516305c60c80cf14aa040477c8097177204ec0358c1b062e462c65c86df096e2f8c8d4802b181d00260228029021e2d7427f802d02d200dc1458c8680030024000402d89fe03640804009843201b45e18009012202ec58b802d027604f45dc8b5d157a00cc0f9402d98320f4460e80bb162e01b40048bc3011200b4304862b01160abc68f8b9d019a2ee2045c0090b0e2db2036c06d043202ec0a7406d843204dc60c8bc3096a) (ReplayFast.packedGroup 6 0xa620a1c1430f11034606887328287050c3c0415f80ae01643a98e2b0eb1050e0af81431c1e1d4a0afc14300b6016433d86e11c6214cc3bf87530efa1e1402b80590a8a463c0d28faa828709740af878102861d9c3c282cf01a2016c02c873308de38a430b877c859f179c3bb414381a21c442e482910e6638940a142918a721d9a12ec7090eb1057e38487590f0a151c7ed825d07ea0fcc0af425d84ba0b3c3c285471fb60a440998b2315f50b3e3c285471fb6057c1be89450fed09763c285471fb6402422d837d02bf1e14068805300b6016439987770f0243bc23486371c521b843be853301ae057a068c0d10f09060e2208ff281a31c24068818284b7169c1e4418781d226520c1c1870306430a0c3c05700b2061c3c487590ea60b3c2d08772830f1ddc3c484750ee5060e0c18187029d057e0af877e83071ddc3c4875900ae01640c1818700fa01dc029873b051e0fcc0cacfff08c1061e3bb805700b204b43ac878903071d4c71582e30ee619f43f540d180ae016c02c80d11fb6061c1148183177605245b28bc5032a044461b41958bce06520c3c5910bce32840c38fff1635061e2f38187032b110c39441878bce127c02a805b03062c3c7ed82271626088c59082070bce06545968b0f02da015402d8483026e097458c8b110f9a128c0c3825b03be030c545425d890604dc02d805503a6061c58841958b22115c12e82d50b4e08ca0c1c5910bce32847ff40d18306111c8c8819503060f7422385e7093e3b2c28280d102921164019836d0bfa16fa22cc45900b601545998b11022a2a2a282c44707ba3b2c0a991571c6a00442f3849f02da040408341958bce402c0c1c7131fb6196c2f38591030638f428281951d8a1d9a0cac05700aa11ac3a1876b0eba06bc193812d176e065458645058bce387439341839fb6196c2f387170e36060c39f85050cf1060e3a9805700b23eac0d481828e27110c2f38fdb0cb61c4c38d871788d603a433c873f0e96387438b471b80ae01643a1874d1f5606a439b471780aa0164074871b0cf21d42389c4431fb91c2638485eb0f0a164467884430e2e1c4c394874301d23f6c33c865b0e7e11ac76287408e5316447ed8ca10cb61c9e3b6846b0ecd1c4e38487850e261c5c2f587271aba1cbc395472780ae015439387290e891cbe2c8846b0cb61772395c05700aa1cac3b2872993a2251a389c7090f0a33c4221872f01ca19e4389471799e2110c3b68cf1082e1c5c103805500b203a433c871b0e521ce4235865b1fb51ca60c487288e7333c422187391fba1d4239cc5eb1c3a3f743a5471788da1c5c31a8cd70d6203ac7c0471788da015c02a8e108e2706243a646798cf2383a384c78503121c22388c46908ce1caa384c5e90b2217743bb87530cb6119c70787670cf6150c3708f848dbf0aa453a46dd96d22e8c0828ac885e30bbc1784197832e08d2369cd7d04750a3e011828f235d1ace8b386ee8d5b412c0de46a7979e2f5c2608bbc8d4b074455746a38baa337c3398285053220840d488768d3b42d4858469599ba3b3403190928d033564188467f94521772332c1911a5119461b38f588c9f41a42a1846486930d240174641883e10944ca463b81e618ae30988248c3b39846508b908c37024c6c0460f835206b445b4435886a00ba288c1ad0a021442305cb4116b2042c59b46079dba103a14bc46b035a14f419582968b5f06b42d7441b883600ba302cf6d1cc117fe20580788bfb161477545f587023d222f8c0d5234516be0d488a28b5b193c88845a3834a417a2c3cb5b1522077c0ec8b4e8ae72abc06c456384d622b21c4c329071113fe6a588f2892310842fd4419894e17c21f4cdb901b1036e06d90ac871f11b407581f7835a0a640fb85730ce10ce66548ac50baa099c0d2867d229608d2163c1ad01b1090e6518066842314f423384c882f71b2c0d68f22828f3c1406cc13f0422036427f818901e6213c65c9000827f036409f414181b21e64165885302f6084406c84ff01c20504676881f031204fa0a0c4ff01c20b2c42986710d6a05042b18840828303641088141028e357409f41478ce603643cc82cb10a611a40248869028e44ec1634147842217a4702414189fe038406c87990596214c23486710c72050408f81470ce61c1c361803b048620cc19c838f09220de62398f68867319cc06c87990596214c23482c790ce1752121c21101b21e64165885308d213fc070886b0b92090c570821110d6151c8e48e411826384c434421184220366163886b01b20de4434913b0596475419c4379858e21ac06c913b10b217241658379103e475441984ff01c206244138cdf0e1e15dc35a80b10b0e210206cc2cb06f2207c86182c706f2207c431917f0a8a21ac2e482cb23aa13fc0708cdf08321bcc38686bd050621a43708c9719ae395414c80d910bd0de616582c723aa13fc07085cd050a460466f42c78b46207c27f80e10596214c6768669192e16b443482c70bd2209c43583bf10950b1e2d184ff01c2207c1658853058e21048bd884a858f168c2d6886909fe038440f8ced0ce60a142e6884b058e0adc76c8d0510b20fa41bc885e858f13fc0178edd0c3e44c427f80ef0b4616b4434859101c2207c676866f0d9e1cf442c81b90ef643a486f885f0d2a0fb427f80e1103e33b433786cf0ef6))) (q (q (ReplayFast.packedGroup 6 0x2ea437342d792be26948ec87e08387091c37182d70b0a169c4af89a513d226b4881853903861b9c1b9910b0fa50b5e1448d510a8a164c2c783f51b160fcc3b081fb051e04b45d642b18a2a389a123c247036a2e1a123c289048e12bc2d48d510b26363214bc5b90b762b9211ec5a920220bac72790f705ad082e22c86fd0cd60ac418b820b047a0a5c03381a50532038478484590dfa19ac03381a5052615c437f82a91b4615043e8828b12b90e06123883884170ac425785a905123ea41058297837e43242d482b107fe16ac1618296841706fc10582b1062e116437e86af0cd60aa403381a5053203841c08e0d1cfe0a2c784879c87033c24203429789da0a5a0dfc5a9095e06fc1588d510b260a246c682478366091a18bc417095e116437e866b062e168c23d431784161552158c3170a8612bc22c86fd0cd60ac47e68d4a85630c5c158806310ea0e042d585b2870308f449588e8869721d429d88fa862f116437e866b062e019c0d28d4b11b90c5e22c86fd0cd6019c0d28d4b047a082c35788e911de333c01742b1847a116437e866b062e019c0d282b08657071c67643178a8612bc7e6823d08b21bf433582b19a962bba11ec4590dfa19ac257847b034a16a411e420b895e16a422c86fd0cd6082c23d81a5047b0a4c1418fa8841745d411e84af08f606940138517210a16a422c86fd0cd6082c14482b1199a04b414985710f6e116437e87c10dcd0ac614482eb0965082e22c86fd0cd606946a588e108b21bf433581a505522e441498e610ad6410c0d28d4b053203943d7820b029a3be41a5423d85f235cc01341bf836a41f4033417d8372012206ec17d0aca15c469b40b388722652029c0530bdd0036029800c8157014c30a40a780a61b1202fc0531a65009e11e84af0a2e464c02f8dfb09a6176442b80270552421405381cd1ade3ffc27a8d19015637b41588d410c4102ae6af88d1187230bc61d8c45163e0e2c294897c814f145c257802700be134c2ec8857232608f40d282a90b2616a427c83331a86157c30183cb173206fc5618d5f10ca204c26c882080bf12bc28b91930b5243c402f82b109f20ccc6a1405f895e145c269823d0b52464c80f802711a20a2466685d910ae0aa42c982bb039a35bc053803b00bd029e6af86dc804f145c01380ab210a3ffc62f80a718c613d419984af01660d942698c590bb20e1442b883515860f2c2af40b38a2e32dc01380ab210a3ffc62f80a718c631641c28980814f13d428b9085068212bc25d835d06c232dc56b90b3232631648d68b2b014e0e2c56187690d060372055c0270a2e421425785a909f23ffc055835d196e42cc8c98daf235a334c7608c35118102ae28b8c63095e13e48428fff0a2e317c84284af2326134c62c8cd30bb20e1461a885712f9009e28b908506660cc418b8c630b5a0d0425d8c6706ca316456b8381004e02cc0558c5e862f0d742d68c66852f16a425782890b2646d2058c32b035a14f414b85750aee132c7e980b08627400471642ed90ae17648c742cd8532174c33786cf01a10a7622a8aca852303a47e3421ba1b603ca054c2a91f35000e14e8003238217640548d31012a45548ba833e8153184c0018db723821764015c6d31a69000e14e80d90682184c78c8207052209e410d804b00260054019802b0a8e054c0418e2d1f3608645aa8b71000606b4802897507162dca015c613052209e402580330436036478c80a906d60b3417680e9081e00aa176cbd70222319a166cf1916aa28a45bb81ad1dbe103c20140a98c260a4413c804b0066004c14e80d90682081c166800396f22d145aa8b7100062dd40eb8de901520e3400086110d5645b438a8b7a859b184c11c829104f2012c0198013053a0b344b1911906190b3678c808301d226a41b2840e853b184c710827505231bbc11d421b9b6e3c0a0f9d0770a3906ae6848b910be9050e74d8298827b02741768125062e05340a78cd91ce60b72062c0c521ee23fa062c14322d203140708153017e04f48b481ab07da0dfc1f041ab927a45a41eb844f0356054c07080c48357467c70b4143935203a40a180c511fd050e0968eb0818b33b433886b50cd234e449e9169028606ac062813e83570b84166815f823e3da2062d1690bd60c3c13380c5035627bc70482ab023e39b446240c5a2d217ac18780c5027a057c6f341ab818a27bc0f788c502bf09dc1894143938e26a42278ea307ae11ac4c0413d8bd64592068c501200d016e070813c806f3b2424b80371ed10166170817680af17242a9405380a60344154878100ae38c2029c78101a20aa402980578dca1bfc0a1405380a60344154805b00b21df43b380670a72069429885750b5a3c92029c0d100a60be402b877f0b521df43c484af096a1bf433b815f051203440d58fa90ee61ccc300876c80af016c02c85330f11015614e90cc80a7034422c87590dfa1b8c7c285050dfa1b8c33586570c6640443c0821b0e92014c0d28055025a1cca02ac05700b6015402c894705260a643b6857501c214c4287829080a703442d5805303e6019a10dc0d10b56015402c853b043616ce0d4813e8a0b1d4c37e86771c1d116615481438b5a16ca068c7090eb203440a1874881a30344167c1a901b1097633a8d6a81a3034410bc26b01b10346068805500b2085c32c8cd701ca) (ReplayFast.packedGroup 6 0x81c0dc800314ca29441048a5c807f01ac030800f0b2613b427a8a0f14ee29fc01f80d903be29ac5288cbb0cca0a841538a71143629b451d838d02ca014a035c061000613b45324061801e000c2c985db00d62984041866514be0e7c0308a168107000c0358a050b2229340f1813e80d702a40078a0b0b26176c06c81e113fe19941cf89f7141201861c682a90acd003e001800f00c2020c07f8a05141a27fc03581e1020903fe0418061001e000c07f8a63149a297c0f184c1020b164c2c88595109103fe03080a983ca012a041c0610b2616441ae863c80d727fc2608a0880c301ac1ae806080d701ac2c985910106148c524810914d60a8c51d40838b2616442918a0e80d701841ae91bd14d6000c2eb85911af501860828a0f14f604545244019800607740ed8a04801f0184035801906ba2834001800f14c501ae00c835f06ba29ec030c5910b2a3ec202ecf5d037100662c983b1080a0cda007c1e501b1000e00780190006164c2c88e210c7a283a00cc00f000600bc2c885950e02113c537834d14f5003e8de80038006003c030801900ba3a4c740404b8b2204fa001c595021a18ac08680a9000627fc51e804b0aed000e001810d09f601ac07f822b027a020a07fc003021a16442c9806b07fa03fc08685930b220ff425a8082827b16442ca81ad1086213441a80e907d6094443240838b2616442ca89bb12ea26742358e9d21a223da035c0a90b2201ac1618593010604f411580ff0432086c157422b8bae16442ca84171d6e067210dc5990b2616546b4883c8433164c157859909f6411c8358e6921ee201209ec591015201ac16180830b2a13ec2c981ad130e03fc82382af01d23f4487b852e81ff0da47268a45141a03fc0848a388153165411589c080d702a4035410d800604342ca80f3038e175c2c8859513f2030477f8087138a28ba086c59501e61644086844d033a29140878a2e821b000c2eb810d06c6128a086c003020b164c2c8893481ff165477c843c8153281c52085d70b2a176c265810f02d219fc067821a80d729042eb85db140e132c0878db30cfd000e05480030552292403585d70bb604046d9801102c2332c0878a0e8153165400185d70bb60aa405480f3038e0582054c2a91492165405490db02d201aa054c2a9149203fc035c5531475012e51e8595021e1554511816901fe086a001c0a9066635942af85d700d6012c001830d02de132a025c5930b2216544d480e90cc635942c085d7060613dc8dd804b0c7603cc082813d09fe33b433886b5043228cc4fe81e3021a0b9a10cc59101d213fc67686710d6a164c10c89fb03c60454173c85b109a130471142198b2216542bf810b02122834173844c809716442ca89a901d2288450f810b1cc628bc68b804b06d62094226821909fa28ac516838d0acd13de2bf816902e21172199c5910bae16542ed8a490aa628ec0b480ff21b603cc7cd8160815316442af859301520ff428280a30666198c27b40a98aca02a4282c59104aa09dc1618504815316442af85930b2a028c2ba8d571eda34c473089c1020202a47cd85308aeb164c2c88a510666198a2b2c06b0abf16442c980930122025406080bd0aea09e42af856507fa28f44ff85778aaa043c6d98a228acb176c2b24575818202442c882c314822f8408784cb1b6647aa27fc5930b2223dc0d6882080d7164c2be857b0b221a0c6cf827d09fe01ac33145678b2226022b2c4950105157e2c98e8b22ce06e2082c593020a27ec4fe89ff1bf2398a082c5930aaa28cc51e81051bf228822aac5930b2a043c0848a1f0c0a28d2265c4cb146d154e2eb85db0212040c5078d6302c114c64fc8109144114be2c988710352206a054c5910b2a28ec0548a1e8a0b15ec2c08d8889ff164c2c885e489ef16442ac857914fd132e5038109148112d60d681408967277c2a689e4892f0ff451140e781ce1f2222ac2891e9910e62e980d1035a3c42217c5f109ed0b6e17183f0847f148411f426585b2099416d4085810a1fa206ec6e70b9e0372059c4330165101e89980d88803116437e86af05521a746a9856f080210721f0d0b512250f2e37e84588717352c350432f889e1f1a04bc097085e42c218bc80d09fd0b5e0e3906085170aa43f9828b13350ace29d87fa848f16ac0fac20b0a4106ae1f68d09172206ac4eb90f483d301e47a241c383ea31aa0d0c51b2305063e54381e881bb0aa406e40f781ee063c14489370dfa11642a28e270a2a26a20c7c28905be07b477d82e101ee1bf422c871f031e01e45d48c7f1356178c73885671d12267a0c7cdf118fe27a473889ac81ef35442a286e3048e03dc0f681fb03423bec170818f13460cbc5d48c7f06e614ba0c7d10303860acc7ed8ba918fe0b5c373818f12150ace48a8079132a0acc29c86e6856725644b087c50b3e15340bf87188387440c3ee831683430684033812d01ee0b540fd824705ae0a242d3825b0f623dd20d0c12d026603dc0fd8247051235442c981b50ec238646c585970386440c22c82a90b5a1c0c37d86d9192e06844d387dd17523d8a0d0c1a112b240ac4b041a18dc614e48ec8d530fc617843ed40f7851235442a28593122a0b6416f82e1025a04cc0d081b50ec203dc70c82a50566070c15485ad1ea2099c11b8df30c41068616c8545046a08e445481a0862f)) (q (ReplayFast.packedGroup 6 0x169c22289e5096610fc4e78fa91c760c7435f416393ba27b44f184590dfa1bec3718c970a062792094c5cb139e119c21140f7826a04a407b9175134212b40b189a9055211642cd870318fe40b20b1c12922ea058c4ca8189122a146c2ac8c7f030a0d14031831682c704a403589a9037e04a44d0828913520aa422c86fd0df626ac63f86e3192e1bdc72a82e117520b6434981ed06e614ca07bc1350252151401780f7031a26842568fdb135231fc0b1418d8a8a06fc7ed89a881ef04d4094818d0a8a172c144834101ee0ac449b40f7932a24542ac8c7f030a0d14031812d01ed0d1607981c716990d0603c89a9055210b46a985ed1c3a2ea20c6c02f025206244d481bf134231fc25681638daa262a094c545064a04a40c6834105d60624290915502c50d06192854506823f6c1a1c52110110d061448325068a0d020c6cd51056e0b940c683418bda38120c6c12905d643dc6634129864a063472782eb1cfa055c2c18128831b1514192818d051203643d8834104760d3430982c31e090d062a28b3d064a22a419f41b392de36fa0c6c5450512063209ac28913be268c2a28325026a06360d981fb213e393c0e541359aa220e41a1850f01920d0407089ef031a04d21a1c32506860d3615b8289068b169c17443439aa227bc03381a5026a03844484341881644c428790490b762622192cd5105120e0449b4249834a10aa0ecc02f035a14341c183270a7a13343688699078600bc8d38359180e09242768bf103b22f9a165c5e71db5012e2238443082e179c192804b1392036400c83eb078a06a430b88c68097105c223802f13ca012c1654325805e0c944c141ff8126004c0ff433981d22e12199cf331c92279a18bc31d232508fe105823e80b7352c67681a500b5000e001861c832f000c0cb430780060dd2182c00310f50c0e001862e85f3000c25c400580060012014c0030051068e00181a285d3000c1744233800608ca173c0031981067e001819e8543000c742427380063b12128c0031ba909360018cae8487000c33342418006142211ec003060908c600183768457000c126412180060482112c00320e5086e001893081a7000c069421980064372104c0030dd508160018e7683fb000c2fc41e980063b7a0f2c0030461078e001849883c3000c2ee41dd8006163a0eac6c120ea2002082c13104090326064835d1c7903260ea85471136000c2d4908503aa151c1cf807500f645646898f291c7a38b41f68649227e0dec1d584410dd6008c06780171eda0774161810501910776178861f05720afc1838f8920f107560018e971c7a38b41f686491ede105c0ea908506621bac05281db0c8623f483683ed1c5a077415484591aa61bf4335831708d2156c24e41dd9ece0dcc83680e107fa23fc14c86a30cde22bc3fe83c10fe9076e144823c83ab3dbc1f6918b0307385c1de8f6a82cb2b1c5e38109174104d67d78458820b0fb467a81051ed2449409a4161a086257209fc5b10762427209ec26b1125044e00185eb194104362d385c0820b03f40b5845c81ff0fdc07481e8818710ec01740b3a2820362054c2e30671021670d818281070ca4017406b8a36169c8c140618552090c8d98f4a80bb000c650405385221b02025c1ad0711003e29b85028007165400185911f61000e2c9859100a6000c007863d14f5003e8de8003801e0d9c029859114f6164c331804b0006298c53d800f0afa15ec27c8d6f149e078406c405380a60d9400740538b221654227404b801e164c2ed804b006a06e46fb81931a5d012e029804b237d014e00785950c76176c00180530476012c2c98591092d012e2ca854b009611cc03082a9120e0174582406180c2003c2ca85db04ea07f4232804880c30aa4035805d00c228bc02584730b2a152c00785d70bb60584483836d09462662035c00f0b2a0dbc035805d01e501ae2eb85db05520582025c04b00bb1654315800e80a7184c007404b801e012c1b080530b22165422680530b2a0174035808314e6291c0c340838b2a0fec243899480d701842ca85930b2228bc1f1840323b6266202eca6f090e0172030c59501e501762ca8c928097014c2ca802f0166012c2248a6f0b2a02cc2c98a73148e0d144ca83290109012e025800e80a7003c2eb84a106d6127a025c0c3076900fe1a1802e803303a44d5400f8b2204fc0258053007e003c02e801900c2282c5008a03048202e42c981b9040e13745f082f918d634fc330827280c3164c2ca81d90c0a28940878a3e8033000c2c9803f00ba16445028a5300322994291800306c6298c00185930b2a044c3028a26809700fc007800300c2064c6fb803b009601ac5308a0514a6297c5138019068e2994017811306c6298a035c04b00c2064c6fb803b0b2606e4103822500a600fc007859100d607940ec8a59142a295c5128a5b1bd20e341a385230c221aac089898509ce0d8c53e406b801e0184112804b0b2606e41038053007e16445058a0113ee282400c8de9071a283c30885230d560d044c284e71421018601f8591027e017602e806113fe0764525406183be399a02ec003140a29340ea8a5280a700fc00185930b2214743318a0f14ca296c0ec813e807f000c2c985910bb600fc28e86631cfa283c532805300ba294411a81df1021017600185930bb6064402e40538b26) (ReplayFast.packedGroup 6 0x1664154800d0b5a44540b1816102fa316c07b417d9ea63d8a0b1c2a91a9a1bf433586a105320384784415d82aa0aa40238067034a44546a686ff0b9202ac08288dd1ea6150443a415582aa203c023413b84f606942ac859901b216ac0db82c30322000409d904318fd022e023855901b216ac13d82c313120e1c04580e918fd055602380ab0b5605060fa8047055216ac2d688e3065d049e02382a90b56082c2278b668157011c04c804700ce0694154849c808f003409387f302aa050415480d9001a02ac0178047117606a424e4047808e166422c87050c4e1c0c36c86fd0cd616b4154800d01ca457c14c811d035216bc0bc88b510e244bc43f81db116502ae0aa8141024e02aa0aac1270b5a0034145414182fa00344ef8127028205740068163024600343f9846d02a9057600688f5024e00341548d4d0dfa19ac3f980e519d905060a08127001a1fcc1548d4d0e0a1b0c2d68d2719fd049e09390f702ba049c0be82a9001a23d46a686fd0cee19ac88a805b09a9057606c812702fa062c1548d4d0dfa19ac00690c302b9062e1548d4d0dfa19ac006802921ee05760ae9133116d05f600689e4824f16ac052812708b21bf433b866b00b6471c0ae4127801a279409389ed08b21bf433b866b055200344b982db1f820574235812282bb003447a40bb8176448a0a0c00d139d032e2d580cb0091049e006891e820b04b403e40619a96069403040f583e60c22065c54301923cc204cc0c90a86082c40a407d863634ea03dc5ab019208fa030c06100cd0036006853d182a036200bc72303b9003600689830b32003425d89ed12f612a41f4400d801a005c03e802f08b21bf415485ad09760f8471791030dcd003607a800d00fa032c22c86fd00f606948bb8f2c80f703d42a3800d1a02354403e85ab0476364403d81fb191e062c205818d08a1005e00680f500fa0aa42a385d3194e069404c81051bfa08ec6c8807b03f6062c0e480f50a8e08ec03d8d9103f601d46a88c8f081607842d5825f002e11441e9900e820b026407a800d00fa032e2a381e11aa216ac065807b00ea0884093817d072d032e1ce839f075e38f41028cf8813303d4006807901320aa42e98ca7034a0a246a8807d005e151c06581fb03f2050411d807b00ea362c8e684e51f0e04120a0c0f503f2151c110839f040a0f4c1ed81e31a923e1c4d189f108660ca45f640cb8a8e01e40f481b281330aa42e98ca7034a003414480f500fa00bc22c87070d1e1bf437186cb0a8e405c04c807903d2245406582d919ee08d2065c0790a8e35440f681fb03f237fc1b98d13073a078c7b2807b04c1026622c86fd0dc6174c07a82a9194e06942a3800d03c2354403e85ab0132032c1ce807b024e07ec647840b09361142093c2891c9e25bc7fd8f650bd9032e2a38373072640dc6ff409981ea151c1cb839f00f601d40be400d80fa00bc22c86fb0d721bf4371866b0d960aa407a820703ca174c18f8ca7034a06c404c84a9095600340658e2d0626423c2d680e106e60a542b582870496010420a874e8197003404c84590dfa1b2c03e802f202e23a2006c09908b21bf437181e50ba612a407a82a9194e069436584ab00fa00bc80b81a703620c7c8e886770cd61c1c1c18ced01c238b403c8113122a049c0068ced01c6032c64087e2824f05743b8400d80f2120c00684710402211204cc1e50552174c65384590dfa47442e886770cd603d4093814108b21bf4335809911f5049e02d812683cb08340f289c2841b11647fe86fc83cb079422c86fd0d5e01f40178fa5084e173c439841c83cb116437e81e50dce14dc47d41e588b21bf43358d4b035a12ec5708e86831745646ca415d83161cb20a0c83f02ba1e5a03ec4590dfa03d42a3814100fa079472680e11e5a069410681f9025a3bec17a849483cb03d4064814108b21bf433b866b00b61b8c36582a909de079479680e911cd079622c86fd0dc60aa407a81410cee19ac02d86cb09de049a0a0c0c9028105f62a3913f098a0dec7c34141838e116437e8f2d035a050407a4127835a207207ac6df08b21bf436582a921d23ccc45f40ab819205f2019c62d015500a672b85eb0052049c30990a502a613a401980f4824f049c6f581e500523a6410781e5077a049c32e8deb04273a64178420f87660f7417841e58052049c6f58e9922d20f741ea82f0824f00a413c827703d208bc0a78e99024e186464e845722d100a60148213058242fc01485eb041e1a040f285230ae5083e107802884273a0c107c22f03d100a608985eb029e0c8410785eb03c242940a98e9921ee0fb41bf86b322ce37ac15282ef005208ca107c1531fc211da09ac135042a41ea0c6c3ed006d04d62e982131f7218d431c8cd70d1a0a641078300825309746404123826a03dc4cd81290a8e26e40c6802f02c6273c21090a90312247c69383ed02461fcc072846922b61b04363866b09d504a60c6802f02c6172c4f689730562278c15481288563273c0c48e5f123d058e0c682b1062e058c22182ca862f151c40a42b1831a0ac42d4828907da473411842b18b520a244f689731f5238f44f2831d082e110c3f9903313c506362e580c913da25cc0c682b113c60aa47b78129825226e2158c0c912e626e40c490fb123e273c69384671d710636064897313da26e414489dd02c6)))) (q (q (ReplayFast.packedGroup 6 0x129c17784188017002c18281c6801703842f5815306920b04062802901c205342f58153001602f4187831103d201cc0378e99054a0a6c22b81dd025638642a4400b877a084c07081530332184c1608305005217ac187827d01c205340b68d9f04b209540a9800b00623be48cb844f020e16a405f4107861e002c15f858b096e02fe0fe816501d20852018c5eb017e0c3c0a990a7029a07a41ca80311df2041a05fc153214e02fc2f587cd04250d2618881e1017a08bc03643058bd603841a4840d0b0a1634182434981c247a21a3cbab02062f421a0c1ad00190cbe08f84608657466c2174329863e0362017c357005d0c9e1ad802e86430d1c017431f8a0e00ba18ec50d005d0c6e1a8802e862f10a40174313884200ba184c3c902ed0bc625785a900c10b56677819b20190b2e0758f1c856706b406e415b85aa0b2c064815b05650bbe2e9894085cb150c40a42db897603da16ac18d08de05f2165c0bb08da05f2164caf702c10ace0be846902750ac6193802e84c7098c00642a981e61eec7718b488517348c1a44287892200ba006c00d13c5075600681d4818b00340624281801a1a8a13cc00d078d09de006864484c300344f4425d801a1e8a129c00d0fe1092e0069056848f00342ce423f801a2b8a11ac00d091908ce0068894843b00346374215801a227a107c00d152508360068902841700346af41c5801a0712102c00d155508060068f9a83fb00342bc41f5801a1dba0f9c00d13e50796006909283c7003466e41db801a1da20dfc00d0f0506ee006875a836f00344e341ab801a233a0d3c00d124d06360068980831700343cd417d801a20020b1c00d0f55058600689ee82bb003442a4155801a21b20a0c00d110904ee00689d8824f00344fa4105801a23fa07ac00d0ead037600688348197003442640bb801a26a2057c00d1cae3372055c00d1d9902660748fd4812f4584051408b801a1a5203fc00d118901ee2a18b3c80d30b547f3406789662772030c28903b901264b98467139d011e03b815280571a7c659802a807722f41358920801b02ac006403981921142006c047041600e40068e4f051231f401d804701b216ac73e80f3038e14b4033804900c2150c2c184b104a646ac2908e1d03fa097c2c3807f1d75019e0e384590dfa19ac7cb40618b5603d4024400d801a116437e803b0cd60cac474400d801a144a01dc047001a01e401c85ad21ee100487b88fd08b21bf4335807900c6019c0d2838b0dcd00e6023800d007216ac2f686168073003406c803900c21ffc01d809721623f2c034834b21860acc3d4406988b21c1c34782a9186202bc66d8525117d00ee030803b20e101861548039001a3f040308e2d00f1018602382a900723f040308067034a116437e866b1ef101860068079007702640234039801a116437e866b008e036484b8489007202ec373809900f100e684b84590dfa019c0d280dd00ce0694458808b13050036023800d0a8601a40dd806522b200ec1ec83d707ce018401c80d908b21bf432b807b04ce12246f5916907720bc203dd097118e06a410e40698b560aa4023820b001a14842a185ad007601ec0f4832e8077018400680470b5601a406580c91c5a478c105803b172214842f940698072018484b80d900d2116437e866b0dce02ee2b885cb211a230a034c3cb0ba2425c40191a5135501860068039008e018c04c85ad13563f2c401400d808e018403381a50072260c034802f08b21bf4357866b001a27246a58ccf02462402034d1cb00ce06942d6878b1c1a0b943d940618072011c03381a5130601a403084890117116437e8657069e19ac6a5829901c2200c784890080d3011c01c898308b21bf43358067034a230c8ec8d4b0f5a041443c406188b21bf4335804700ce069401c80d91a9642342b885ad00c20414480406180724264023806705522a9482681ab1af2393a01cc1550072012402385ab00c2032c0a04061807201840aa80470092150c0dd807f175e11ec06580bb011500e60238127048e055403480bb00c2055401c8047024e091c2d6851709a205740dd807f027500e6023812709a201840aa85ab209a00e40ae81bb03e90576154817c824f01840aa804702c2413401d815d02aa16b40934161817601840aa8047055216ac0b085ad02c60cba0bed0712339058e06c804702aa018405d8161036e064413d82a91016035413a8c4282c33dbc0aec5990b920aa44078da30a5502ee0aa82a91a9a1bf4335804701760a640d288e3009102ee0aa80e11c5a071a030c0471cae05540ae81610ba6018405d8aed1a0623ba05dc2a91a9a1bf433b866b22c60a143fd80bb0f790186023815505523534383868f0dfa19dc335816300c2011c0be86a082c3011c0aa815d05523534383868f0dfa19dc33585990b9235540b0816308de018446e817d813223a2030c061027224520b1c7b500c21f7a0b0c5990b920aa46aa8d4d0dfa19dc8d287fb0f7a1ed47e88c81015e336c1fc852705910576023800d01ee05541548d4d037e1c0c36c8f550ff61fe489787e482ab011c154800d02aa019c0d2815d02c200bc88a817d01ee06fc0b182a91a9a1bec64b86fd0dc60a044bd850312f105f60238067034a0aa488a8d4d0dfa19ac1c588dd050202ac474416182ba011c2a280291d1a0b940aa8067034a) (q (ReplayFast.packedGroup 6 0x7e036801f020e01cc2a2826103fa022c8aa800b02c212b406480ab03e60e8c27d836309c2022436b408b8016462c045408980160fbc2ff86e680e715141a1401f801601cc00f84fb011217ac22091e91d5e0fbc274828a8113007c03f806d001601cc27d81fd0e6a032404484d70b12160c3d384b1081a0ffc07c401f803e002c03980c906c63d7c7ff800b0117374c70b408984c2058425681f3034a002c03980c904660fb4716904b01c235e4727818d1e8a133c23388f2803f01cc036800b03fa1564641826102c212b406483a31ffe138464286db0d86007c684833f076232241c2818c803f002c0fe85590e6a218426b801f08820d943d38d9f0112094a039c06d0a4201cc34d84d680e7342419d406d80da056c3318071801a03643e7816080db01cc331800d00ee0364164810480b70274679400b824e016c0b1800b027601e405d808b0b921c3c35a81b70402391a02dc1050176016c0be85cd01162bd202dc1050b9a002c03c807101161754339867d00b6002c036800d020a01e4045824b158901b60458071020a002c03c80630b9a1754339806c801701c400588e30145002e03880a30bd602ec005810500ba02f2005c00b02b63a740db400b801a17ac0058113221201fc125810502c207bc26c8f7d04dd01c606c80d3040e02ec0c6846b0116049c2e485d50ce6035c03880990209035e05d80a302fa458c00d810481a702ec0c6846b0116049c2e485d50ce6028c03f81a922660a6408282010016430a051c0d30146056c04582011faa038c08240d38116028c05d817d02c2172c03f82cf1a4902ce07180a4815f0b8c2e485d50ce619f41f840a3834e02ec0458163020a09e4051818d08d60262051c1050d2202cc03f409b88e63caa047c1050036038a045c09b02c214ec2e98535017606dc03f808b027605f404781050146069c1008e470492050a051c1610a76006c03f408f8116026c09d81b7011e02ea04dc1610a7606dc03f808b015e05f40718105024e09e42d0809b0bc614940b6409b834e1c7c0f88724811f08048bd407ba26606a46e2406d880e01fa00bcf1f002d00f667885bd2336146401e83a11aba0d4c3778074807b023c28c8cf10b7a17a42d284e300da187c188830d04ae00f420480d306920b9c04d81c91a3e01ea04dce9901de053c0b580a3077a0cd41078cbe807b33c42f485bd007a0d240a9403d8bd233c42de85a50a32035c04784ed09c601b4188840d02a239041a4858d013608b4111803d034501b60368d00811f146428a8cf10b7a17a40478091012a32e468086b306920e642a440d799e216f42f48f5b062103167ae819120f102fe65c839700eb04fc1ef401b831202fc062801b031201d2062c189018a01d66a88074818b02fc1928e4f03f60fb435640bf817e0054008818905d6393c0fe820700e205840f6815b1aa20c242c180d704c502fe0c48e4f03fa1564103807103f640446a880750266089c0f48ff501e208040ce844d1715006e0718e4f03f640446a8801b037a0bc406f8d768037069400d81b503c608040f980be80eb038c03a8131202101d6071807503f2393a03ac0e300ea395c1448161001a12a40f485350016044c72782eb03da099423e80c507da116c205844106e618f46ff86e50d9a3b4c26382b105650316006818d018a036203dc16508c101d614480e30036056c09385c902c205f409d811b001a151403a80ab0de64714370871f1caa09845d781b7048e0a1a03ac54500f6185c03a823d22ce0b641bd82211bdd01d611d825f00ea04cc1fa80a306f6118208dc1b7003617240be81610a6e47140ea40e38316078c0f98161001a006c0ad8207058a05f40df81a70de61af43708cd70d62038c102820101760b547a28f7f027606c4041823f0646151c1eb811b072d08161f682c71ef5062e0c5801b02b605840f980bb040a1b9c386871f0d0a006c0be81271a4a140c0d28b8704c1081605d8289003605f409382151df60b640fc81b704520814165813a845302ac6a88131045108560d3801b040202ac6a882e105ea0bcc10a82ff040a08a67b2854512960e5c03a837b0145085609386890d0e19ac64b8299052a06942b585e3170e07f20c5c01b031504d60ad817d034e04d409d41f58a72248a0edc1f503b503d62858fd501e9084e3479080841f116c1048e3883bb038432f419980fe0634237823303e63d142ae800b0415062e25d83f7024607120b6c20104dd059685e845c824b02440928eca82c7006c884409799d633541be8e5d214501de00d90c280e301fc00dc12d029e0594014801b00ee01c40b6847d02c611fc04b416382ca00a400d807702da01c40b1416d9e5611741f9828e82c7059423e832d02c5059609690110bda078409681630452053a0b1c12d1bad055e16f82dd02e6394a0a2c10504f21a440d3412b958a041206bc0d702ad041e72b8073820e044c3318261001a002c1078072820f003410e80d904c2002c28840c5816202ea039c4a700e5007e19f801f002a09c205ec0bd03d214d4005901103e604b40ad818b11e2058a05ec16103d214d400585cb1712404402a811f017a031408381a900fd041e09b815b04ba0512062c137017f056c7a240bda02204c409981e90a6a002c471800d017a43e433140bd895201ce4a0807e80df11ac21a83a88063) (ReplayFast.packedGroup 6 0xa446640b9845e078205ac0290fd902ce29b89a28157002c27d91830639029601e87de814700f43ec409d8052246204cc6290925025e21a8083064d02468c8800a811f00a40e5408b88ba11841dc80fc805700ac0dc408980ce020c63f401180222f42042c43501862652008c08500222b4c0878f6116ea033c6bf8ef91b66027c7b48fe1066d0216005802900222b4c5e88115021e3d846308b75088a033c6e68e6121b202146d98c4f17f22ca409b8d65187a077c15e408580222b4c0798bd1021e2dd2008cbd100223184085811117561c2c5ba4011801600443098445010a0d1c5ba918d212a03ca042c00b0052004422280850c262f443858ef916ea052c0c3818507350216005807f088e004676e804f00a22dd4008809102020d1a03fc88d001501ee18f89ea80e300a4012801b15ad019600583ed00ca38f42228cb903050196464800a80bf00a40dc82af091209ec5f940579dba38b201ec0d9001600a4038891500f626542f380f3038e26ac0bc85c900ae266c02f803d22e2017444e4057801600a448a89ab15e223a42f3806b00ae0094032407b8052262c48a848302fe01ec18980f30896071c5a4407b80f601fc360898b20ea26aa03fc0290cd6071c4698ced053223a40d6812280f700a448a817f06021a243458625005224540bf84830cd6262c03d800b01e6146c0e38b4b05321904378407b85ae266a038c0711b46036401480e5122a01ec76b86890cd60a640d6899a80f7002c03c85e700ba01de01488d280e3002c03c85e708de38744ae40658c9e0174469827b1529015e014891505b6257444e81a900ad007e01481c7003d017e0d681c71e8900f682290d48053002c1608029007a071c06c800b19e2017c014803d01e6019444b807080bf002c06c8653005200f407981c700bd01ce04181f680e3009454b406d8b3e16844df4029801601b401e8cf100e200a42254071801601b401e85e90622367c1868d15094a0cda036c00b19e201961b18f1880bf00947ac8a96807b002c78c800b19e211142f485bd007a0cf41888d9f1c0a147a02cc1ad0615007e3f688da8037002c27d801b0bb2043200dc00b09f6006c00f8059005e140401b84d30b06171420b84db0ab201e40d2804d131210dc48c89c913863bf40c2854d0689013600585a70099002607482910011016600584fb196e007c03c801b0896009c01b800b09f6169465b8417035a01344e4898b0b9203a41e684bd1f1d0136026891501d23a743e58059119901360c2830b135615a4722805911d100de4cd89b9123e1f5c4f2401f8016006c27d8037005e169465b85c1088a176418e80391a4e26e448f89e50ad2168400f88f480733d1c0054037801613ec19484450f1d00be00589eb124226fc23a85690b4223e42d3801f82ee0b843188ce88037006c00f80788037006c4ca801f801613ec2d3810d0b8a1764222831d0652273c4d889d28037002c4d984fb13b6172480e830b0a6a12fc0d281d70352273c00088ad05da369c6ba401780160adc1ef400d9db6002e00b81a7024e0034171800b07da00bc08f81dd081900360478065001a006c00f807f02fa0b3c0cc401f8036002c00b807f024e172471680e1046a04d200dc00d002e00bc00d820d046600dc0a980e1003e082c13d818d050230e41c88b1e806f3be4006801722ae05241618620805f003400583ed0329006e00583ed002e01dc7bb812d024a386c23e84611d96053c04b809302ad0036006800b07da10342059131006e00e2006c04d043a006c00583ed005e013402f815b03b60034036808504ed01b600583ed04110036130801701c604140068cad01b1017e02f813b00163dbc017405f802e038c0828065024e17243868c97077e06da017c0170166049c017810500ca0b8c006800b036e092c7c9806d023e1c84039402f80f6049c082804d031a002c006806505c6081c15881b7037e168403880890d121c7c01791430bc601cc05c83a702ea091408f805f06821bb2044c2e3098500be2d0831705c61a2434b871f228600bc2f18ce5016a05d418e824508f2017a03dc20d009a08740ad85d50d1e19cc0be812700ca013410e820d0e1a34e409c8104809b005c026801b01c60712026c01b00f6013432a8126809b058c00b814502c6005c0d58285001606ec064800d028214fc0d782930cde19a43678d3907da386c20680ed009a0824011816106fa0cbc168404d809a003203dc16302090136130804d1c9101ce2d0837919c901c631f812908e6057a01cc0390015019600b81a6803f005c161401b814a005e00f801b002e02f400fc00b07da005c00f807102c216a4104819f00fe041406c81e5055607bc757826700f6009471680650dd23b74541407180160fb400b8e5702c2003400580d9020a2bdc757863c802f007c2d4801700360ffa00bc0d9002e01c42a1854504ee083429a85d50ce60414899807e80e3005c29a807104ee01ca038c00b003e022410480c900e21cd4416408987da002a039c0730255005e00b808a80e70d0406c401780e6022410e800b1c5a038407a801f048e0cc471683ed0b52005c07c408b80160fb477b8073011208740458341019603740aa815d08ce17ea045c08900e60874082827715890226005801f1d7a42a2039c00b019202fa038c15b0c7a01c2036c3ed1ef5))) (q (q (ReplayFast.packedGroup 6 0x16242c6830306320734225823108123e8c0da804721850006002800109da0c0a000c001000e10342254001800a008c2768303000e03bc27184ed017e0044093812104a2051c02e80ad00023c12015c3df0c360f9412181048047008c85f8007023618aa011c007005a001c015844a802f02840da816c800b049c00380170976001408d802f004610147458f6d0f2639842c682250c41008e0178005000e046c00b836316021a9c0848103007618ac31d80228077221c56b402f9df200bc0028007023600de21e814c805f0014003802d8236007a00bc02f006e005c172803a802f015c02f8007005e112c01b812705ca005c008802d021615a46f1828905d100be02f8057006e001c08d8079005e0dc407180070236105c03689ab13e2013480e81a50a721d52036c06d022203d42a6841280db11d40938007082e15a40c28e45091e0b8436081770d5e3b54474405f80ae00dc003805f2226112a02fc0070236038c1e7810d034a42da02bc037136627244df800700be046c04e818501b2009402b806d0a9a270a036c06d013a43fc1f68f6911de052477c843680bf001c2258079131602740c280e30b92001c20b83cd01d20a443118689022e0bfc81480fb05c2454c8634035806a036201bc9cf00b6001c08d803680b7001c032844a800b001c225812700be016c1f6800516da04ec04582d31df2090202fc007089638e470b405795523ecc028403f9972117a01dc9db07be4474008400181ca081c0088025007601c45508aa90082056405b8ad109da139c000856d074e093c05386091bd202e4544401b8036036201dc007017e42fc0384035830a3b5418580090d6e077c109402b800e046c02b4023816a2d12003c02b01fa001a010c03b01b1001e0038125027203b40c680d6802b36d474a8d09172200d404a8022800f00ac0088015024e01fc06e800701c606e42ac8021077a060c4068d2117f900868c5802110460cfa010c07f00b6017a00ac015013e049c06e802b01c600fc0628021036a0a2417c82ba8043049c06b80150332028406e802b01c617640628f750c0609340cb4015824e0374015802106be0052010c02b024e0d9c06e4015802a00ac01f80c503260cfa00ac12701ba00ac071803f01ae1764062819123160cfc10c83970042005420282891fd205740408731056900ae03f802a832703645618f0501c610120c1c48b090a2f52062c193018a06440cc893a818b069c09380d70bb2037403f81830189069e09380dd00fe39f4076802a8327049c06b80dd0bb2064c2768e7c832708e411b82551de50636095802a8307038c01540fd86be077207cc97b130615344bc40c1835222fa047c21b2155017e07e808f090100fe0768138805700ac003803f07be1a7c65c8b2512ca0c4c4b6403f80561a7c65c8550805700ac8d3803f002100ae09280d70bb200fc0604007800e017c01540c180ea0042015c12501ae176409c80ed031a036401584ed228d00ae61f869f00562fec11d90e90345017e003813901da049406b81990306004401f80c119661a7c0d34007800e31947d9805b03b603e463480d900be30cc0c980c303de317429489f08327001c6328fb300b603e40ed8c6903ca036402f8c33002229a40f681ef18ba348429481e3024e319c06b81930bb20e5c4bd4193805a0844071806680bf30fc73e800100be451c5ca84df006a064c63380e3037907be1dc8bd283db001c63281db18d203c40f4c54d01e907967d9805b23be13cc6d4808f82e205b202fd1471b6a2e52003c55903c6319c239918b024e035c2ec81e5067a0cfc00380e3004210148a2808f227a017a0f2cc5718ba0ec40088397070a25b44b284751305001e62b918b18ba0cf419f80e306be0d9c202801115aa359c00341e389f6077609380dc83b7016c2b0403f83b600fc18d8ad083b7315c1908ad48313076c13a86510311076e2ec813120a5075e1ed8090828f03940a34095812a45f20eac03d0fb500a645b805d12e5006e014801a809b00a40264037805200da017c029005d072e014839a839300a4154406b805207d2005c06b001506ce01481b2807700a401d404b8096002a086c10d001506860d0800a838b0cac00541bf852e002a0ddc29d001506de12d800a836b00a422941b180524162034c02900d106be1dd800a835700a424441a78052245a06ac02901a9068e014829e833f00a46de419d80521bd20ccc0291151065601488ca832300a46b2418d8406002a0c5c8a5001506266d6800a830700a4696417f905e002a0bec857001505b63ba800a82cb00a43ff4163856e002a0b0cddd0015057e6f8800a82bb00a46b8415b8052201a0abc0291cf505560148fa682a7460c0054151805244b20a7d0690015052e01489048293412400541458f1a002a0a0cfdb001504fe0148c9a827700a467a4139996e002a09ac447001504ce2df800a826316e4005412b8bce002a094c5b50015049e2d3800a824b1694005411b888a002a089c0290f7d04460148914821700a4487410780521ef2082c02905ed0406014891e81f300a413f40f58052248a078c029124103be28a800a81db146400540e5805209ea071c51b0015037e2de800a81bb171400540d78b86002a069c02910fd033e0148882819700a448e40c3805224a205fc5b7001502f6221800a8177) (ReplayFast.packedGroup 6 0x54c21a8025025601740a086170a6a01842358da312e642fc18e808315bd019e2368179001101067a98060804f009421a90af19da0604338866b0c4e1ad4344811900de35ac020896504d2009a025c065005a00d44ca812b024e054c09984171316029406c85a1004a012c03388e905c633b4334865f192e047c672809b21b5019e03289a301b204ac02e8123076e0c74584404b80ca03640938037113a06a414c8f0b0cde19c433588e90c9a189c344828903ce046417e81c10d7501160328005008d00b601a802d00ca120c03c8185006a10c414880090fae1a24022908119d2099c17081550512457406c80f315f900b60328185215e120c03c802d009619ac14a8283131623a40528e331c89012e032848300f21b042478475131500be032808500f20094004811d0132029431383c3219e1a340178f2912b900e618e8072806b01944d580c3006a04ac4e483eb083e049c0a9813301b20094025805d01b2231c0d581a905320f1433780830c9a27940f58543007201ea01ac9c900ca01e420f803513b501867e2856f0ae23a7a02bc0650149012607083fb081e01da021c3671565003601e87ae8017002c02b84fb0a9a153c26e85c9001a012407180d901ea019c0d6803100c2010c18488fa80c3002c024854d0b9213ec06c80f509ba038c0338031117e06b402d8061053219bc367833300ba27b2030c00b0092153406c80f509ba038c03381ad001a043c336806111f500c61e88647021e00c2024c54d0092002c02a84fb09ba03d406c88bf004a09ac0d481eb0c9619ac14c80e101d2103c63f404989ba002c02d805500d10036024854d00160364170805b09f613742e480f511f60034071806701b622fc03889a30c1a017407c40718016015471e400d81ea016c02a84fb09ba003401284bb00e20fdc09189c30c0e039445f831704d606ea038c0f505c2268c0748071117e1ee4879407180aa016c26e80698c2e0032024c54d00160364170805509ba0a1407a91f71d6a22fc3fd869112f6012425980e3025e268c2358557086a435a024c53d1959010e78591170cda063c13681750085002e03480d900160c7c02481e900e201d407081c7004a03a403f899b076e0f44726889c80eb137406c831f112e01d44cb833d01420664352407fa17e2b7a03ac025153501c6034800b0092181406c831f0a9a13740448339134501a606c800b063e01242a689a301d2009421a8071034a09d414c8069153619c400186b500de25ea038c0d9004a0c7c26e8897157206a478188be8017002c02484dd18f5002e038800b03d2012403c84dd1a42061421880530522177c72d4053830a10c40298f1a80e3012406c81e90a9a137403389a3024e054c0d680e91a423cb40c284310d121b0478d85df19d1012606c854d09ba17240e2804902c603240338d2100e225ea024c54d009201d406c831f038a13744e180671a4206b423a8dcf181501d626e84050675012602481c507ee07a425d854d09ba03dc4e18d210ad223ea024c0d903d215342e480e500920c7c03f80c100e901fe093880a80eb2fd413588be8093071406c81630192046c4478075116e273c024902280eb036430781b9111e1404264819d18123e84212856280e31404108406d883e229a000c189000101a60df800080c306dc000405f8822000202dc1310001015e094800080ab037c000404d85460002023c03d0f4100fe012843515b900ee088907f006f0444019c217113900be088889d042e0c02016c6410862262a015c02515322a5421a807680470154000401f842e231c0ca800101aa085c01188ad003e0684012812b0e8e09a41368317004e227405e81af025d009e2d082e31d6a0a140748d93215e197c311871f02ea04642f18ce5019a0eb401940238ad2065200fc21703463c843348c97003e22b41df8194803f00040d18f210cd2325c171860f222e06e41628217024e02ac57b801f01be04d4602802502a2014455c401f8002049c0958091093e04cc0438473153e339415382a30b3e070c5f2401b842e21d2008c9e102f211b44f28af111ea004438e819b0b8d0046095853503c1001600080f301aa081c0e380050022039410b80d9002e06e43078b52802f081c0d08025152a1a7c027805104ea07fc2fb4011800a071c0798217040e039405a8b42800f050c04e400581b2071c0d482990ce21ad4088809d1d7e041a000c00102fe19440038001026a05fc06c80050a3e049c27684e309ce0c0c0308011028a1014782819102ba023a008c1270606018404f81b5011d00160008007026a04ac093817d000a0cf4174809f05120a8400b4005825605f400381350d350006003805b0236007c00080050036008c003801102d205c47b4844a8023004427881270541004609380108047006c0008023000a0ad4276807101b1006e00280ed004e3be4011801b15b5009e003811b0002049c86d8037051a0ae2008c08d054100060028007000203b408680110e6200ac81381cd05e6176408d8027005a01a48618f5d0366067c4e0402d800a001c00080ed00221cc401590270236436c64f802c8057041409f81cf198a4092008c001000e046c0b9816b1d610006000802b0bb201d2000c0050002059c008802d005e40948138cc5036200fa017c16f0e6100b6156822a80233a640028127000e)) (q (ReplayFast.packedGroup 6 0x62c0af802101ca06ea005c007000603bc00089d3000e000c07780d9000203c400880e9030a00ba003c371001a03a4003800b001a001400b887d001d005e00d89730706155c4f68dd0801f000c06c8055001a183c0dc80e5086a2fca005c00301b201540068005005611ac4b980231372075c00d826b0836009402880e51595001e06c800d000e000c27d808302f61a5c02a800f005602441e1800a801f000c27d80391c021322006c01901b2005c0018055000e024406c84fb000a00941e8800d004e076400d800e802f000c27d802b0f9e005a011c023005100c60328640805b01944ca402b80ca01e2013c02300ca0c1a00fc0650221007603281d4802f01944d1401180ca2682006c0651139002603288e4800f019400480a3000a036400387f28013008c03280090006015406c84a30786029400184fb010605ec34b800b804a025a004c06500f2036403280a500ca071c01c40058202001406c800900060194011811109f603b4041838f020e09cc05d8af701e9002600080f0800b019408081110216036407480b080030034002810100ca001408880d90026000400480630216155c0018055217e00fa004c009001a0014080400980120194002811101d6000c02a801309ba03cc00880170016030a008c0650295002603280d9000601540098005022213740e580f30226009421a800b15320c545c54005800a0044000800d0fe6006c00489e48037008c02e400993da0024886801980ca266a004c9e1015e1b9c38689df11ea1c7c22a400580ca0014000801302be0212002c00102be019406c8013004a1374004800b003203cc02b81c700090066009800300aa42fc7378ae68013019403c8013004a276c0c280091355004603281370006015401e80d9001a006400889cf08620722008c065001a036409b8019007a03ac008401980ca04dc01e8013000f10d400340178ab22e2a002c00300aa02d437c8b48800303640328001000a033c00087a900ca005c0008047002601b4003401780ca000400687a501a6068c07280f323c9001e012806680030004463800d000203640d581a900ca000c27d801913ca0a64009866f004a3fb2000c0d9003e002c26e801b002e000c00984fb00aa000421a801c8003000c02a801309ba09ac000806d004a001a00bc01b003e003426e8017034603a400180e50372183c14c81610cd6010c34481150601006e013801f001603a4032800300aa13ec072801309ba00b40d28435004a006c000802b15ce2b044cb9128805b0194001805509f6039400984dd086a009400d800100562adc4cb8b911d2a1aa2013c00d0201007e06c801f00ca20ea00fc0650222002c2cf8ce300660e941708f3711d1003e032895c801b019400f8111004e002c2cf80d9035a338c280802d09ba003c01e800d0f8a049c02f853d018e087a007c065003e00b48b88065003e0444013800b0b3e03640d68ce30a0200b42e480d109921b2421c8c970d0a0a0c018895b001e235a018c0651ea614f40058e33043d00b606c802300ba008c032801f0222009c005859f035a338c2e4802d04e60112016c0650a020444018886e804f007c03289aa803f03a400f402380b6000a00fc0d9004e14040d68f2d094e008c20f89c90b3e007a013c1ad0599008e28081ad1e5a129c76882990ce21ad47b989c9003f1b5c00584e0803b009400dc01b02ae3884573401b98960c540dd40178a3e000a00ac0ed0005004e0718002800f156457340018002019431d4001800e019406c803700060154074804d000206e4307860a8003000c02a80e30001001e001800706ce019401b80d90006015400a804f00a2004c21a80930036005c0748b58802f074c00b401b8006015417d9120802f0154074815b16c203bc0e8400781b2000c02a801d17ba2d1c0248bda80070194093801702a6000c07480e1038e03640128007217e393403281530256185c4cd80ab06a9001e03280d90006071c00380e90222038401b889d03523c2c78488e8802f019400385c9000603a40888079030e061400b90b10075005e0328003038e03a40888187030a01e400385c9002e266c2a2806305b623a45d480a8802f019406c80790b9204440d6866d11d20a2400b8e330e39005e03280b2800f019400c800380ca000c0888007025602741f5841f024e054c06c8017019e06a41e285570106042c70e8100802f019406c8003000e049c0a98111013a107c1f5801702be040200bc065022206b404183c4800f01940018111002e036400d8101035a001a00dc0650006044400b843100f2018400d803500d6042c031810701ce027200dc0650006044400b843100f2059403040178196000e032800300f2012c01680350b92007c23180170036228200fc003009600b401a89b300ca14d403c841f0b420f3c74e8291034a23cc38f801f1e5e29e200fc127061234847df401b80ca01e407f8463034a3c0c4d7401781b206a407f400381b20194095804b006a049c0a98435004a019c03480e500e2008c013801f10ea23bc00d81a907d60f1404188f5002e150c00184da803f33b400f8e50804f019421a8027229a0102011c0e50256049c0a9802300dd01c603280050f51008e85f8e1d004606e4557406f80ca0394838806108d6368c449813d025a42fc0d4807d156501a6032804b024e) (ReplayFast.packedGroup 2 0x180150002004400089bf0006001c0028001083e03a40a789ed00c211ac4bc40058002002c01589bf0012001400389cd001200ac02c8850800b001c23a805300090026018802b003e007401681850ad2391479c8008801700044f540078026000e0058007000603bc02a84fb01b200040128011086a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25539 : (runProg 6 (evenMask 217) (s25539,get4 s25539 0) p25539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h98 h99 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5054 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1073 u117 117),Z5978,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2159 u58 58),Z7535,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3351⟩,⟨⟨Z295,(R Z5243 u117 117),Z295,Z295⟩,⟨(R (R Z1234 u84 84) u120 120),Z6713,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7814 u98 98),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3609⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6896,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2670,Z3861⟩,⟨⟨(R u12 Z775 12),(R (R Z5750 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1920 u117 117),Z7141,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2953 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5113 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R Z6110 u80 80),Z1105,Z1105⟩,⟨Z2247,(R Z7594 u28 28),Z2247,Z2247⟩,Z3427⟩,⟨⟨(R u71 Z332 71),(R Z5278 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),(R Z6754 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2504 u80 80) u110 110),Z3670⟩,⟨⟨(R Z621 u45 45),(R (R Z5644 u56 56) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1718,Z6986,Z1718,Z1718⟩,(R (R Z2717 u84 84) u120 120),Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5780 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z7237,Z1977,Z1977⟩,(R u57 Z3030 57),Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,(R Z7694 u28 28),Z2279,Z2279⟩,Z3500⟩,⟨⟨(R u71 Z366 71),(R Z5308 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1427 91),Z6814,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2576,Z3759⟩,⟨⟨(R Z675 u30 30),(R Z5678 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1818,(R Z7068 u80 80),Z1818,Z1818⟩,(R u62 Z2792 62),Z4211⟩,⟨⟨Z917,(R (R Z5810 u107 107) u127 127),Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z7409 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3119,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5186 u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z6514,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7759 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3547⟩,⟨⟨Z440,(R Z5542 u107 107),Z440,Z440⟩,⟨Z1553,Z6874,Z1553,Z1553⟩,(R Z2634 u35 35),Z3801⟩,⟨⟨(R u7 Z719 7),(R Z5716 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1851 99),Z7103,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4501 u56 56) u120 120)⟩,⟨⟨Z983,(R (R Z5859 u117 117) u127 127),Z983,Z983⟩,⟨(R Z2079 u120 120),Z7490,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3232 u64 64),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5062 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R Z5998 u98 98),Z1077,Z1077⟩,⟨Z2166,Z7562,Z2166,Z2166⟩,Z3372⟩,⟨⟨(R u7 Z309 7),(R Z5254 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6721 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2463,Z7848,Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u12 Z551 12),(R (R Z5595 u56 56) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6900,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2680,Z3866⟩,⟨⟨Z811,(R Z5756 u107 107),Z811,Z811⟩,⟨Z1929,Z7168,Z1929,Z1929⟩,(R u121 Z2961 121),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R Z6130 u28 28),Z1112,Z1112⟩,⟨(R u12 Z2251 12),Z7601,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3439⟩,⟨⟨(R u7 Z336 7),(R Z5283 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1376 91),(R (R Z6783 u28 28) u80 80),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u57 Z2512 57),Z3694⟩,⟨⟨Z631,(R (R (R Z5651 u56 56) u120 120) u127 127),Z631,Z631⟩,⟨Z1726,(R Z6996 u28 28),Z1726,Z1726⟩,Z2735,Z4067⟩,⟨⟨(R u26 Z875 26),(R (R Z5786 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),(R (R Z7249 u28 28) u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z5159 u84 84) u107 107),Z164,Z164⟩,⟨(R u7 Z1143 7),(R Z6342 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2289 u107 107),Z7703,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3506⟩,⟨⟨Z387,Z5510,Z387,Z387⟩,⟨Z1464,(R Z6829 u28 28),Z1464,Z1464⟩,(R Z2584 u58 58),Z3775⟩,⟨⟨Z683,(R (R Z5695 u56 56) u120 120),Z683,Z683⟩,⟨Z1832,(R Z7078 u80 80),Z1832,Z1832⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z943 u27 27),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2053 u56 56),(R (R Z7434 u28 28) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),Z5005⟩⟩,⟨⟨⟨Z268,(R (R (R Z5190 u56 56) u84 84) u120 120),Z268,Z268⟩,⟨Z1187,(R Z6555 u28 28),Z1187,Z1187⟩,⟨(R u62 Z2364 62),(R Z7765 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3563⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z5548 u56 56) u120 120),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1579 u27 27),Z6883,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2646,Z3818⟩,⟨⟨(R u71 Z742 71),Z5732,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1861,(R Z7118 u28 28),Z1861,Z1861⟩,(R u57 Z2940 57),Z4548⟩,⟨⟨(R Z994 u28 28),(R (R Z5866 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2083,Z7497,Z2083,Z2083⟩,(R u126 Z3303 126),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1089,Z6026,Z1089,Z1089⟩,⟨Z2196,(R Z7578 u28 28),Z2196,Z2196⟩,Z3380⟩,⟨⟨(R u71 Z320 71),(R Z5264 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z6734,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2478 u64 64),Z3620⟩,⟨⟨(R u12 Z559 12),(R Z5607 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6940 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R Z2689 u56 56),Z3875⟩,⟨⟨(R u65 Z840 65),Z5768,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1942,(R Z7198 u80 80),Z1942,Z1942⟩,(R u126 (R u121 Z2992 121) 126),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5144 u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z6162,Z1121,Z1121⟩,⟨(R u12 Z2255 12),Z7639,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3449⟩,⟨⟨(R u7 Z340 7),(R Z5297 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1384 91),Z6794,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2541 121),Z3710⟩,⟨⟨(R u109 Z641 109),Z5657,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u99 Z1794 99),Z7007,(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2744,Z4093⟩,⟨⟨(R u26 Z884 26),(R Z5797 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7260,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4973⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5173 u84 84),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z6394,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7737 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3521⟩,⟨⟨(R u65 Z418 65),(R Z5520 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R (R Z6840 u28 28) u98 98),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2599,Z3782⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5705 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1836,Z7083,Z1836,Z1836⟩,(R Z2847 u56 56),Z4399⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5841,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2057,(R (R Z7448 u28 28) u80 80),Z2057,Z2057⟩,(R u62 Z3182 62),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,Z5229,Z287,Z287⟩,⟨(R Z1205 u56 56),(R Z6622 u98 98),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2370 u45 45),Z7787,(R Z2370 u45 45),(R Z2370 u45 45)⟩,Z3569⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5566,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1585 91),Z6887,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u99 Z2655 99),Z3830⟩,⟨⟨(R u71 Z749 71),(R Z5739 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1870 u98 98),(R (R Z7129 u28 28) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u57 Z2944 57),(R Z4585 u127 127)⟩,⟨⟨Z1038,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1038,Z1038⟩,⟨(R u121 Z2119 121),(R Z7514 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5108 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z6063 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2243,(R (R Z7589 u28 28) u98 98),Z2243,Z2243⟩,Z3386⟩,⟨⟨(R u71 Z325 71),Z5271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6744,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2488,Z3658⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6965,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2700,Z3879⟩,⟨⟨(R u65 Z849 65),(R Z5773 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1972 u98 98) u110 110),Z7211,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u57 Z3019 57),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5148 u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z6218,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2259,(R (R Z7689 u28 28) u98 98),Z2259,Z2259⟩,Z3456⟩,⟨⟨(R u7 Z344 7),Z5301,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1390 91),Z6804,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2556 u117 117),Z3716⟩,⟨⟨Z653,(R (R Z5669 u56 56) u120 120),Z653,Z653⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7043 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u62 Z2780 62),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z7322 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3115,Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z6430,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2336 109),(R (R Z7746 u28 28) u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3530⟩,⟨⟨(R u65 Z427 65),Z5536,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6847 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2611 u98 98),Z3789⟩,⟨⟨(R u7 Z710 7),Z5712,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1841 u35 35),Z7091,(R Z1841 u35 35),(R Z1841 u35 35)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z976,(R (R Z5850 u56 56) u120 120),Z976,Z976⟩,⟨Z2069,(R (R Z7452 u28 28) u80 80),Z2069,Z2069⟩,(R u126 Z3201 126),Z5015⟩⟩,⟨⟨⟨Z291,(R Z5234 u127 127),Z291,Z291⟩,⟨Z1222,Z6690,Z1222,Z1222⟩,⟨Z2418,(R Z7808 u98 98),Z2418,Z2418⟩,Z3593⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5578 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1606,(R Z6891 u28 28),Z1606,Z1606⟩,Z2661,Z3854⟩,⟨⟨(R u12 Z770 12),(R (R Z5744 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1897 u45 45),(R Z7135 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u57 Z2948 57) u58 58),Z4665⟩,⟨⟨Z1051,Z5958,Z1051,Z1051⟩,⟨Z2143,(R Z7526 u28 28),Z2143,Z2143⟩,Z3328,(R (R Z5048 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u117 117),Z5982,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2160 u58 58),Z7536,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3352⟩,⟨⟨Z296,(R (R Z5244 u56 56) u120 120),Z296,Z296⟩,⟨Z1235,Z6717,Z1235,Z1235⟩,⟨Z2454,(R Z7817 u98 98),Z2454,Z2454⟩,Z3610⟩,⟨⟨(R u12 Z547 12),(R Z5586 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1637,Z6897,Z1637,Z1637⟩,Z2674,Z3862⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1924,Z7143,Z1924,Z1924⟩,(R u121 Z2955 121),(R (R Z4721 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5114 u84 84) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1106,Z6114,Z1106,Z1106⟩,⟨Z2248,(R Z7595 u28 28),Z2248,Z2248⟩,Z3433⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5279 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1373 91),Z6760,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2506 u80 80) u110 110),Z3689⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1720,Z6988,Z1720,Z1720⟩,(R (R Z2718 u84 84) u120 120),Z3885⟩,⟨⟨Z859,(R (R (R Z5783 u56 56) u117 117) u120 120),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z7238 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57),(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6330 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,(R Z7695 u28 28),Z2280,Z2280⟩,Z3501⟩,⟨⟨(R u71 Z367 71),(R (R Z5309 u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6816,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2579,Z3762⟩,⟨⟨(R Z676 u30 30),(R (R Z5690 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1829,(R Z7071 u80 80),Z1829,Z1829⟩,(R u126 Z2815 126),Z4215⟩,⟨⟨(R Z938 u27 27),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2030,(R (R Z7413 u28 28) u80 80),Z2030,Z2030⟩,Z3120,(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z6518,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7761 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3548⟩,⟨⟨(R u26 Z446 26),Z5545,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1557,Z6876,Z1557,Z1557⟩,(R u99 Z2642 99),Z3803⟩,⟨⟨(R u7 Z720 7),(R (R Z5721 u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1852 99),Z7107,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z986,(R (R Z5860 u56 56) u120 120),Z986,Z986⟩,⟨(R Z2080 u120 120),(R Z7491 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3233 u64 64),(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5063 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6010,Z1079,Z1079⟩,⟨(R (R Z2183 u98 98) u110 110),Z7564,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3373⟩,⟨⟨(R u7 Z315 7),(R (R Z5255 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6725,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2472,Z3616⟩,⟨⟨(R u12 Z553 12),Z5598,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1654 u94 94),Z6908,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2681,Z3868⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z7169,Z1931,Z1931⟩,(R u121 Z2962 121),(R (R (R Z4728 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5138 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z6138 u98 98),Z1114,Z1114⟩,⟨(R u12 Z2252 12),Z7602,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),Z5292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1377 91),(R Z6789 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 Z2515 57),Z3696⟩,⟨⟨(R u109 Z632 109),Z5653,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1729,(R Z6999 u28 28),Z1729,Z1729⟩,Z2740,Z4079⟩,⟨⟨Z877,(R (R (R Z5787 u56 56) u120 120) u127 127),Z877,Z877⟩,⟨(R u7 Z1993 7),(R Z7252 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071,Z4935⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z6350,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7729,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3509⟩,⟨⟨(R u1 Z392 1),Z5511,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),Z6835,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2585 u58 58),Z3776⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5696,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1833,(R Z7080 u80 80),Z1833,Z1833⟩,Z2825,Z4379⟩,⟨⟨(R u91 Z954 91),(R (R Z5816 u107 107) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2054 u56 56),(R Z7435 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u62 (R u57 Z3129 57) 62),Z5006⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z269,Z269⟩,⟨Z1193,(R Z6562 u28 28),Z1193,Z1193⟩,⟨(R u62 Z2365 62),(R Z7768 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3564⟩,⟨⟨(R u26 Z459 26),Z5549,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1580 91),Z6884,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u99 Z2647 99),Z3823⟩,⟨⟨(R u71 Z745 71),(R Z5734 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1862,Z7119,Z1862,Z1862⟩,(R u57 Z2941 57),Z4567⟩,⟨⟨(R Z996 u28 28),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),Z7499,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3306 126),(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5071 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1092,Z6030,Z1092,Z1092⟩,⟨Z2212,Z7584,Z2212,Z2212⟩,Z3382⟩,⟨⟨(R u71 Z321 71),(R (R Z5265 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6735,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2480 u64 64),Z3633⟩,⟨⟨(R u12 Z561 12),(R Z5608 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1659,Z6953,Z1659,Z1659⟩,(R Z2691 u56 56),Z3876⟩,⟨⟨(R u65 Z843 65),Z5769,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7200 u80 80),Z1954,Z1954⟩,(R u126 (R u121 Z2996 121) 126),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),(R Z6174 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2256,(R Z7648 u28 28),Z2256,Z2256⟩,Z3452⟩,⟨⟨(R u7 Z341 7),Z5298,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1386 91),Z6795,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u121 Z2542 121),Z3712⟩,⟨⟨(R u109 Z644 109),(R (R Z5660 u56 56) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u99 Z1797 99),Z7023,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2745,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨Z897,(R (R (R Z5799 u56 56) u107 107) u120 120),Z897,Z897⟩,⟨(R u71 Z2012 71),Z7261,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5175 u56 56) u84 84) u120 120),Z194,Z194⟩,⟨(R u71 Z1158 71),Z6406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2294 u76 76),(R (R Z7742 u28 28) u98 98),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3522⟩,⟨⟨(R u65 Z421 65),(R Z5528 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z6843 u28 28),Z1485,Z1485⟩,(R Z2607 u98 98),Z3783⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1837,Z7084,Z1837,Z1837⟩,(R Z2848 u56 56),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨Z971,(R (R Z5844 u56 56) u120 120),Z971,Z971⟩,⟨Z2058,(R (R Z7449 u28 28) u80 80),Z2058,Z2058⟩,(R u62 Z3191 62),Z5010⟩⟩,⟨⟨⟨Z288,(R Z5231 u117 117),Z288,Z288⟩,⟨(R Z1206 u56 56),Z6674,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2401,Z7789,Z2401,Z2401⟩,Z3570⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5569 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1590 91),Z6888,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u99 Z2656 99),Z3833⟩,⟨⟨(R u71 Z751 71),(R (R Z5740 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z7131 u28 28),Z1871,Z1871⟩,(R u57 Z2945 57),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z1044,(R (R Z5871 u117 117) u127 127),Z1044,Z1044⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7518,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3322,(R (R Z5044 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5109 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),Z6094,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,(R Z7591 u28 28),Z2244,Z2244⟩,Z3388⟩,⟨⟨(R u71 Z326 71),(R Z5273 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1368 91),Z6746,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2497,Z3661⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5632,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6976,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2706,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z5776 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1974 u110 110),Z7213,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3020 57),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5150 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),Z6226,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2260 12),(R Z7691 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3458⟩,⟨⟨(R u71 Z361 71),(R Z5302 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1391 91),Z6805,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2560,Z3722⟩,⟨⟨Z654,Z5670,Z654,Z654⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z7044,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u62 Z2781 62),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z5805 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z7337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3116,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z6442,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7754 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R Z5538 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6858 u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2612 u98 98),Z3791⟩,⟨⟨(R u7 Z713 7),(R Z5713 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1844,Z7096,Z1844,Z1844⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4464⟩,⟨⟨Z977,(R (R (R Z5851 u56 56) u120 120) u127 127),Z977,Z977⟩,⟨Z2071,(R (R Z7453 u80 80) u98 98),Z2071,Z2071⟩,(R u126 Z3204 126),Z5016⟩⟩,⟨⟨⟨Z292,Z5236,Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),Z6694,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2420,(R Z7810 u98 98),Z2420,Z2420⟩,Z3594⟩,⟨⟨Z493,(R (R (R Z5581 u56 56) u117 117) u120 120),Z493,Z493⟩,⟨Z1614,Z6892,Z1614,Z1614⟩,Z2666,Z3858⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u109 Z1899 109),(R Z7136 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z2949 121),(R (R Z4681 u56 56) u120 120)⟩,⟨⟨Z1054,Z5962,Z1054,Z1054⟩,⟨Z2151,(R Z7527 u28 28),Z2151,Z2151⟩,Z3333,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5059 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1075 u117 117),Z5986,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2161 u58 58),Z7537,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3353⟩,⟨⟨Z297,Z5245,Z297,Z297⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6719,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2459,Z7842,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u12 Z548 12),Z5588,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1641,Z6898,Z1641,Z1641⟩,Z2675,Z3863⟩,⟨⟨(R u12 Z777 12),(R Z5754 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1925,(R Z7150 u98 98),Z1925,Z1925⟩,(R u121 Z2956 121),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5121 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z6118,Z1108,Z1108⟩,⟨(R u12 Z2249 12),(R Z7596 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3434⟩,⟨⟨Z334,(R (R Z5281 u107 107) u117 117),Z334,Z334⟩,⟨(R u91 Z1374 91),Z6762,(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2507,Z3690⟩,⟨⟨Z628,(R (R Z5649 u117 117) u127 127),Z628,Z628⟩,⟨Z1723,(R (R Z6993 u28 28) u98 98),Z1723,Z1723⟩,Z2723,Z3886⟩,⟨⟨Z864,(R Z5784 u117 117),Z864,Z864⟩,⟨(R u7 Z1986 7),Z7239,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121),Z4931⟩⟩,⟨⟨⟨Z141,(R (R Z5156 u84 84) u127 127),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z6334 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2282,(R Z7696 u28 28),Z2282,Z2282⟩,Z3503⟩,⟨⟨(R u71 Z370 71),(R (R Z5310 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,Z6818,Z1447,Z1447⟩,(R Z2581 u58 58),Z3763⟩,⟨⟨(R Z677 u30 30),Z5691,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1830,(R (R Z7072 u28 28) u80 80),Z1830,Z1830⟩,(R u126 Z2816 126),(R Z4219 u107 107)⟩,⟨⟨Z940,(R (R (R Z5813 u107 107) u117 117) u127 127),Z940,Z940⟩,⟨Z2041,(R Z7428 u80 80),Z2041,Z2041⟩,Z3121,Z5002⟩⟩,⟨⟨⟨Z247,(R (R Z5188 u84 84) u117 117),Z247,Z247⟩,⟨(R u71 Z1175 71),Z6526,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2360 62),(R Z7763 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3550⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5546,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R Z1574 u27 27),Z6879,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2643,Z3805⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1853 99),Z7112,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u57 Z2938 57),(R Z4519 u107 107)⟩,⟨⟨Z989,(R (R (R Z5861 u56 56) u120 120) u127 127),Z989,Z989⟩,⟨(R Z2081 u120 120),Z7492,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3234 u64 64),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5066 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z6014,Z1082,Z1082⟩,⟨(R (R Z2187 u98 98) u110 110),Z7566,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3375⟩,⟨⟨(R u7 Z317 7),Z5258,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6731,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R Z2475 u64 64),Z3618⟩,⟨⟨(R u12 Z555 12),(R Z5604 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6924 u98 98),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2682,Z3873⟩,⟨⟨(R u1 Z817 1),(R Z5759 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z7188 u80 80),Z1937,Z1937⟩,(R u121 Z2963 121),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5141 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z6150,Z1115,Z1115⟩,⟨Z2253,Z7603,Z2253,Z2253⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R (R Z5295 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1378 91),(R Z6791 u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2518 57),Z3707⟩,⟨⟨(R u109 Z635 109),(R Z5654 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1734,Z7003,Z1734,Z1734⟩,Z2741,Z4081⟩,⟨⟨(R u26 Z879 26),(R Z5788 u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1997 7),(R Z7255 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3092 u58 58) u64 64),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5163 u84 84) u107 107),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),Z6358,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7732,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3512⟩,⟨⟨(R u1 Z398 1),(R (R Z5518 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),Z6837,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2586 u58 58),Z3778⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5699 u56 56) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1834,(R Z7081 u80 80),Z1834,Z1834⟩,Z2836,Z4383⟩,⟨⟨(R u91 Z958 91),Z5838,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2055 u56 56),(R (R Z7444 u28 28) u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z3131 57) 62),Z5007⟩⟩,⟨⟨⟨Z270,(R (R Z5192 u84 84) u127 127),Z270,Z270⟩,⟨Z1199,Z6594,Z1199,Z1199⟩,⟨(R u62 Z2367 62),(R Z7772 u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3566⟩,⟨⟨Z473,(R Z5552 u107 107),Z473,Z473⟩,⟨Z1582,Z6885,Z1582,Z1582⟩,(R u99 Z2649 99),Z3824⟩,⟨⟨(R u71 Z746 71),(R (R Z5735 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1863,Z7124,Z1863,Z1863⟩,(R u57 Z2942 57),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z5868 u127 127),Z1023,Z1023⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7508,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5072 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6050,Z1095,Z1095⟩,⟨(R Z2213 u35 35),Z7586,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3384⟩,⟨⟨(R u71 Z322 71),Z5266,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6737,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2485,Z3635⟩,⟨⟨(R u12 Z564 12),(R (R Z5614 u56 56) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1666 1),Z6955,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2694,Z3877⟩,⟨⟨(R u65 Z845 65),(R (R Z5771 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,(R Z7205 u28 28),Z1966,Z1966⟩,(R u126 (R u121 Z2997 121) 126),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5146 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),Z6178,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u12 Z2257 12),(R Z7650 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3454⟩,⟨⟨(R u7 Z342 7),(R Z5299 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1388 91),(R Z6796 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2547 121),Z3713⟩,⟨⟨Z646,(R Z5663 u107 107),Z646,Z646⟩,⟨(R u99 Z1803 99),(R Z7038 u80 80),(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2772,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z909,(R Z5800 u107 107),Z909,Z909⟩,⟨(R u71 Z2013 71),Z7263,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3106,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6410 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u109 Z2332 109),(R (R Z7743 u28 28) u98 98),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R (R Z5529 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R Z6844 u28 28),Z1487,Z1487⟩,Z2608,Z3784⟩,⟨⟨Z705,Z5710,Z705,Z705⟩,⟨Z1838,(R Z7085 u28 28),Z1838,Z1838⟩,(R Z2850 u56 56),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨Z973,(R (R (R Z5847 u56 56) u117 117) u120 120),Z973,Z973⟩,⟨Z2061,(R (R Z7450 u28 28) u80 80),Z2061,Z2061⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z289,(R (R Z5232 u56 56) u120 120),Z289,Z289⟩,⟨(R Z1207 u56 56),Z6678,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2407,Z7792,Z2407,Z2407⟩,Z3589⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5574 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1591 91),Z6889,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u99 Z2658 99),Z3835⟩,⟨⟨(R u12 Z764 12),Z5741,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1893 u45 45),(R Z7132 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2946 57),(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨Z1046,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1046,Z1046⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7520,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3326,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5111 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z6095,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2245,(R Z7592 u28 28),Z2245,Z2245⟩,Z3390⟩,⟨⟨(R u71 Z330 71),(R (R Z5274 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1369 91),(R Z6749 u80 80),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2502 u80 80) u110 110),Z3663⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5635 u56 56) u120 120),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1704 65),Z6978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2714 u84 84) u120 120),Z3881⟩,⟨⟨(R u65 Z853 65),Z5777,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7217 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u57 Z3021 57),Z4925⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5151 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1129,(R Z6294 u80 80),Z1129,Z1129⟩,⟨(R u12 Z2261 12),(R Z7692 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R (R Z5304 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1392 91),Z6807,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2572,Z3749⟩,⟨⟨Z663,(R Z5673 u107 107),Z663,Z663⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z7049,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u62 Z2789 62),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5806 u107 107) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z7401 u28 28) u80 80),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3117,(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5182 u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z6486,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7755 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R Z5539 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6859 u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2613,Z3799⟩,⟨⟨(R u7 Z714 7),(R (R Z5714 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1849 99),(R Z7097 u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R (R Z2874 u117 117) u120 120),Z4475⟩,⟨⟨Z980,(R (R Z5854 u56 56) u120 120),Z980,Z980⟩,⟨Z2074,(R Z7457 u80 80),Z2074,Z2074⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5017 u117 117)⟩⟩,⟨⟨⟨Z293,Z5237,Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),Z6698,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u109 Z2429 109),(R Z7812 u98 98),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3596⟩,⟨⟨(R Z519 u27 27),(R (R Z5583 u117 117) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6893 u98 98),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2668,Z3859⟩,⟨⟨Z772,(R Z5748 u117 117),Z772,Z772⟩,⟨(R u109 Z1902 109),(R Z7137 u98 98),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2951 121),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z1070,(R Z5970 u80 80),Z1070,Z1070⟩,⟨Z2154,(R Z7530 u28 28),Z2154,Z2154⟩,Z3337,(R Z5052 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5060 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R Z5990 u28 28),Z1076,Z1076⟩,⟨(R Z2162 u58 58),(R Z7544 u98 98),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R Z5249 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6720,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2461,Z7844,Z2461,Z2461⟩,Z3614⟩,⟨⟨(R u12 Z550 12),(R Z5589 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1650,Z6899,Z1650,Z1650⟩,Z2676,Z3864⟩,⟨⟨Z782,(R Z5755 u107 107),Z782,Z782⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,(R u121 Z2957 121),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z6126,Z1109,Z1109⟩,⟨Z2250,Z7600,Z2250,Z2250⟩,Z3437⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),(R Z6779 u80 80),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u57 Z2509 57),Z3691⟩,⟨⟨(R u109 Z629 109),(R (R Z5650 u56 56) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1724,(R Z6995 u28 28),Z1724,Z1724⟩,Z2732,Z4055⟩,⟨⟨(R u26 Z873 26),(R (R Z5785 u117 117) u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1987 7),(R Z7248 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5158 u84 84) u107 107),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),(R Z6338 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,Z7701,Z2285,Z2285⟩,Z3505⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1461,Z6828,Z1461,Z1461⟩,(R Z2582 u58 58),Z3764⟩,⟨⟨(R Z678 u30 30),Z5693,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1831,(R Z7073 u80 80),Z1831,Z1831⟩,(R u126 Z2818 126),(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2052,(R Z7433 u80 80),Z2052,Z2052⟩,Z3123,(R Z5003 u107 107)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5189 u84 84) u117 117) u127 127),Z267,Z267⟩,⟨Z1182,(R Z6554 u28 28),Z1182,Z1182⟩,⟨(R u62 Z2362 62),(R Z7764 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3551⟩,⟨⟨(R u12 Z453 12),(R Z5547 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1578 u27 27),Z6880,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u99 Z2645 99),Z3806⟩,⟨⟨(R u7 Z723 7),(R (R Z5724 u107 107) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1854 99),Z7114,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u57 Z2939 57),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R Z991 u28 28),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z2082 u120 120),(R Z7493 u98 98),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3302 126),(R (R Z5028 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5067 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z6022,Z1088,Z1088⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7568 u28 28),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3378⟩,⟨⟨(R u71 Z318 71),Z5262,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z6733 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2477 u64 64),Z3619⟩,⟨⟨(R u12 Z557 12),(R (R Z5605 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6926,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2686,Z3874⟩,⟨⟨(R u1 Z823 1),(R (R Z5760 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1940,(R (R Z7192 u28 28) u80 80),Z1940,Z1940⟩,(R (R u121 Z2964 121) u125 125),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5142 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z6154,Z1118,Z1118⟩,⟨Z2254,(R Z7633 u28 28),Z2254,Z2254⟩,Z3446⟩,⟨⟨(R u7 Z339 7),Z5296,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1379 91),Z6793,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2535 121),Z3708⟩,⟨⟨Z637,Z5656,Z637,Z637⟩,⟨Z1735,Z7005,Z1735,Z1735⟩,Z2743,Z4083⟩,⟨⟨(R u26 Z882 26),(R Z5796 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2007 71),(R Z7256 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4969⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5172 u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z6386,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7736 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3519⟩,⟨⟨(R u65 Z415 65),Z5519,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),Z6838,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2590,Z3780⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1835,Z7082,Z1835,Z1835⟩,Z2842,(R Z4385 u107 107)⟩,⟨⟨(R u91 Z961 91),(R (R Z5840 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2056 u56 56),(R (R (R Z7445 u28 28) u80 80) u98 98),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 Z3181 62),(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z284,Z5225,Z284,Z284⟩,⟨Z1203,(R Z6614 u98 98),Z1203,Z1203⟩,⟨(R u62 Z2368 62),(R Z7774 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3568⟩,⟨⟨Z484,(R (R (R Z5556 u56 56) u107 107) u120 120),Z484,Z484⟩,⟨(R u91 Z1584 91),(R Z6886 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u99 Z2651 99),Z3825⟩,⟨⟨(R u71 Z748 71),(R Z5737 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1864,(R Z7128 u28 28),Z1864,Z1864⟩,(R u57 Z2943 57),Z4584⟩,⟨⟨Z1032,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z7512 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5105 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),Z6058,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2242,(R Z7588 u28 28),Z2242,Z2242⟩,Z3385⟩,⟨⟨(R u71 Z324 71),(R Z5267 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6738 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2486,Z3653⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5616 u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6961 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2695,Z3878⟩,⟨⟨(R u65 Z847 65),Z5772,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u98 98) u110 110),Z7206,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,Z3018,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5147 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z6194 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u12 Z2258 12),Z7674,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3455⟩,⟨⟨(R u7 Z343 7),(R (R Z5300 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1389 91),Z6802,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2548 121),Z3715⟩,⟨⟨Z652,Z5665,Z652,Z652⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z7039,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u62 Z2777 62),(R Z4151 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5801 u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7312 u98 98),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3114,Z4980⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5177 u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6418 u98 98),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z2334 109),(R (R Z7744 u28 28) u98 98),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3528⟩,⟨⟨(R u65 Z424 65),Z5532,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z6846 u28 28),Z1490,Z1490⟩,(R Z2610 u98 98),Z3786⟩,⟨⟨(R u7 Z707 7),Z5711,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1839 u35 35),Z7086,(R Z1839 u35 35),(R Z1839 u35 35)⟩,Z2851,Z4416⟩,⟨⟨Z974,(R Z5848 u117 117),Z974,Z974⟩,⟨Z2067,(R (R Z7451 u28 28) u80 80),Z2067,Z2067⟩,(R u126 Z3200 126),Z5014⟩⟩,⟨⟨⟨Z290,Z5233,Z290,Z290⟩,⟨Z1210,Z6682,Z1210,Z1210⟩,⟨Z2409,Z7794,Z2409,Z2409⟩,Z3591⟩,⟨⟨(R Z491 u90 90),Z5575,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u127 127),Z6890,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u99 Z2659 99),Z3841⟩,⟨⟨(R u12 Z769 12),(R Z5742 u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1894,(R Z7133 u28 28),Z1894,Z1894⟩,(R u57 Z2947 57),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z1049,Z5954,Z1049,Z1049⟩,⟨Z2136,Z7521,Z2136,Z2136⟩,Z3327,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z6102,Z1103,Z1103⟩,⟨(R u12 Z2246 12),(R Z7593 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3425⟩,⟨⟨(R u71 Z331 71),Z5275,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1370 91),Z6750,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R (R Z2503 u80 80) u110 110),Z3665⟩,⟨⟨Z599,(R (R Z5640 u56 56) u120 120),Z599,Z599⟩,⟨Z1715,(R Z6982 u28 28),Z1715,Z1715⟩,(R (R Z2715 u84 84) u120 120),Z3882⟩,⟨⟨(R u65 Z854 65),(R Z5779 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u98 98) u110 110),Z7218,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u57 Z3029 57),Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5153 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6298 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2262 12),(R Z7693 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3498⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1393 91),(R Z6808 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2573,Z3756⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z7051,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u62 Z2790 62),Z4199⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7407 u80 80),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3118,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6502 u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7757 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R Z5541 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6861 u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2620,Z3800⟩,⟨⟨(R u7 Z716 7),Z5715,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1850 99),Z7098,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4480 u107 107)⟩,⟨⟨Z982,(R (R (R Z5857 u56 56) u117 117) u120 120),Z982,Z982⟩,⟨(R Z2077 u120 120),(R Z7459 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3231,(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨Z294,Z5241,Z294,Z294⟩,⟨(R (R Z1233 u84 84) u120 120),Z6710,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u109 Z2431 109),(R Z7813 u98 98),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3606⟩,⟨⟨(R u91 Z531 91),(R (R Z5584 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6895,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2669,Z3860⟩,⟨⟨Z774,(R (R Z5749 u117 117) u127 127),Z774,Z774⟩,⟨(R u109 Z1908 109),Z7140,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z2952 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R Z1072 u117 117),Z5974,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2157 u58 58),Z7534,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3341,(R (R Z5053 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25539 ok25539)
