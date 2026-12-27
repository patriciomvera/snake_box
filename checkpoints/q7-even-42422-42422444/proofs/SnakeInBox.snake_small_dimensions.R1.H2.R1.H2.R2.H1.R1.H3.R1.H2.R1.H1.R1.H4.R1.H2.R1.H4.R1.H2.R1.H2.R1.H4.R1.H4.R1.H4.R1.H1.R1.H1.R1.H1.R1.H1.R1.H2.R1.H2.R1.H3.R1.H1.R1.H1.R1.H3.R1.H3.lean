import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s27187 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769021194268) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 8412580091001303466042) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 137999849668640) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 1044943975133790228) (lf 3178761) (lf 3178761))) (node (node (lf 1138699) (lf 112155823800360) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 1008911876761583680) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868874) (lf 16443572400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 819740903148535836) (lf 118759067680800) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 10403111059) (lf 981879282807259180) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 1026943867054456916) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777063) (lf 792716006916276232) (lf 131407277777063) (lf 131407277777063)) (node (lf 1116994970222805003) (lf 999917876343980120) (lf 1116994970222805003) (lf 1116994970222805003))) (node (node (lf 86321998758028) (lf 126450951569460) (lf 86321998758028) (lf 86321998758028)) (node (lf 47834058006599) (lf 1130484879725854732) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 792716007184711692) (lf 1728691) (lf 1728691)) (lf 774704900767809564))) (node (node (node (lf 1204359) (lf 819749693805658152) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 981886979388637242) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190345) (lf 1130496975964553252) (lf 15101190345) (lf 15101190345)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 112710479126669) (lf 123152416636968) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 1026930672914825288) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 136347495235595) (lf 1071953479344177188) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 819742003734659206) (lf 900819985864507444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 126450951569494) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093924) (lf 972852292208558088) (lf 136355080093924) (lf 136355080093924)) (node (lf 1035937874518523976) (lf 127557845844056) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 10671579287) (lf 8412580088802280210486) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781943) (lf 1044925282898968588) (lf 16577781943) (lf 16577781943)) (lf 9150359765465805717532))) (node (node (node (lf 4630618117) (lf 837769590141796392) (lf 4630618117) (lf 4630618117)) (node (lf 3020193804) (lf 1035930175990972474) (lf 3020193804) (lf 3020193804)) (node (lf 119860928987282) (lf 138001058676774) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173))) (node (node (lf 385035) (lf 8264961094718503436332) (lf 385035) (lf 385035)) (node (lf 136352328261814) (lf 9150593976835685220424) (lf 136352328261814) (lf 136352328261814)) (node (lf 17248821471) (lf 1130534361642156102) (lf 17248821471) (lf 17248821471)) (node (lf 100064618266676) (lf 891813892429758502) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 1269787) (lf 105558753935412) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9150621013826612281444) (lf 13624713411) (lf 13624713411)) (node (lf 909419) (lf 891809492369981448) (lf 909419) (lf 909419)) (lf 123154631229524)) (node (node (lf 11208532131) (lf 9150503894947532996662) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 1130534358286712852) (lf 58829174317131) (lf 58829174317131)) (node (lf 9187586568371679461560) (lf 1044942875085275148) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 8486322014807327686684))) (node (node (node (lf 319495) (lf 1116994970222805032) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 981890277923520576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332425) (lf 1130512369530224682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211591) (lf 972874286870757402) (lf 3211591) (lf 3211591))) (node (node (lf 1140957193) (lf 7527172396562072010796) (lf 1140957193) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 1008918473831350348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778552356) (lf 6272523563778688778248) (lf 6778552356) (lf 6778552356)) (node (lf 100062672109575) (lf 122058140155998) (lf 100062672109575) (lf 100062672109575))) (node (node (lf 8043492070650799079562) (lf 119852807913524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 138000521560072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811059) (lf 8191210127429340741640) (lf 811059) (lf 811059)) (lf 1035947770391609434)) (node (node (lf 55528894308389) (lf 981884781439172662) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982089117834) (lf 1130534358420930582) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7919747134) (lf 8191093040436098662420) (lf 7919747134) (lf 7919747134)) (lf 8486367050803601473564)))) (node (node (node (node (lf 155659) (lf 8486484144393913319452) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 7527172404258653405242) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 16845832224) (lf 1695947) (lf 1695947)) (node (lf 3293449) (lf 1044953870738587668) (lf 3293449) (lf 3293449))) (node (node (lf 614411) (lf 1117004865827602472) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 1035933474525855808) (lf 12550856883) (lf 12550856883)) (node (lf 794715) (lf 138001461477438) (lf 794715) (lf 794715)) (node (lf 981870490002604060) (lf 891817184522125344) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 46732801187861) (lf 8486484153190006341676) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405471) (lf 125351439925332) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143297191) (lf 7453160220494521352200) (lf 131407143297191) (lf 131407143297191)) (node (lf 1035933476472012864) (lf 891817192172601406) (lf 1035933476472012864) (lf 1035933476472012864))) (node (node (lf 103364630315148) (lf 7527109351664846848054) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217821735768226848774) (lf 1130494775330652172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 792718206208000012) (lf 2023543) (lf 2023543)) (lf 864776894657396764))) (node (node (node (lf 1597579) (lf 94563637493800) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1116994970223018042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 1130507971080994852) (lf 15101141137) (lf 15101141137)) (node (lf 3211543) (lf 999895884366594070) (lf 3211543) (lf 3211543))) (node (node (lf 112711552835717) (lf 1117019159478976552) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107859607) (lf 981894675970048072) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054863) (lf 1130512371275055172) (lf 6376054863) (lf 6376054863)) (node (lf 837764097751072812) (lf 1044939578160955428) (lf 837764097751072812) (lf 837764097751072812))) (node (node (lf 14563860617) (lf 981884780365135924) (lf 14563860617) (lf 14563860617)) (node (lf 141300197695665) (lf 9150593986731289870426) (lf 141300197695665) (lf 141300197695665)) (node (lf 136355080077512) (lf 6272631650169745866760) (lf 136355080077512) (lf 136355080077512)) (node (lf 112155823800331) (lf 7969885257028256448574) (lf 112155823800331) (lf 112155823800331))) (node (node (lf 14966579351) (lf 7527172402059630149686) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 1130494775867523092) (lf 14564270279) (lf 14564270279)) (node (lf 991350) (lf 882802293383659532) (lf 991350) (lf 991350)) (lf 85767678754844))) (node (node (node (lf 10000343173) (lf 100061195714600) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 900825484228100160) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 1103490771497566246) (lf 5704818709) (lf 5704818709)) (node (lf 3309863) (lf 1044957169407737878) (lf 3309863) (lf 3309863))) (node (node (lf 81605370723245044590002182) (lf 9150404810258172526636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34088820293674) (lf 1117002666804592712) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (node (lf 123154362794036) (lf 1044939578295173158) (lf 123154362794036) (lf 123154362794036))) (node (node (lf 50031738707987) (lf 1026926274868150324) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1130480481410842632) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 127555161096200) (lf 7449960551) (lf 7449960551)) (lf 7114227723)) (node (node (lf 11476983971) (lf 1035927976699134006) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1130494776001740822) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105595) (lf 1044946173620207628) (lf 2105595) (lf 2105595)) (lf 7527109337371195686940))) (node (node (node (lf 1368199) (lf 105558888153128) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 105560230494272) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 138004279935018) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162443) (lf 7453376403172240179226) (lf 3162443) (lf 3162443))) (node (node (lf 11879456909) (lf 8265042159511796252716) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 1035940071595622476) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229124) (lf 8190984947447971807240) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 900822184887795723) (lf 891817191635730494) (lf 900822184887795723) (lf 900822184887795723))) (node (node (lf 1286173) (lf 7114227764) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 1103489669972656136) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007267) (lf 7453367386077380771848) (lf 2007267) (lf 2007267)) (lf 1117012562409111563)) (node (node (lf 125905692565637) (lf 9150593966940080570422) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 1130496975293464602) (lf 13758980293) (lf 13758980293)) (node (lf 17249018049) (lf 1044926382947483668) (lf 17249018049) (lf 17249018049)) (lf 900805693018800156)))) (node (node (node (node (lf 548899) (lf 8486511165991677591580) (lf 548899) (lf 548899)) (node (lf 126455045701766) (lf 8412616119798322495546) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893198023) (lf 134703462531104) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 7305604289999667413014) (lf 3244301) (lf 3244301))) (node (node (lf 1663115) (lf 7114227752) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 918844280918343752) (lf 12550824083) (lf 12550824083)) (node (lf 794709) (lf 138003206307928) (lf 794709) (lf 794709)) (node (lf 105562444922920) (lf 972886377069330464) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 85771907383428) (lf 8486511174787770613804) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935583414) (lf 136347495776340) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076843046387410583718) (lf 792718205939564552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 109960223162440) (lf 891820490707484740) (lf 109960223162440) (lf 109960223162440))) (node (node (lf 4228128799) (lf 8486340043499488362550) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 138001058463756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974951) (lf 1044919785340747788) (lf 974951) (lf 974951)) (lf 1026906483658653724))) (node (node (node (lf 7158066364012550996100) (lf 105557411659816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266125508746) (lf 8265123232001670463546) (lf 102266125508746) (lf 102266125508746)) (node (lf 123159128408208) (lf 1130512369127571492) (lf 123159128408208) (lf 123159128408208)) (node (lf 3162395) (lf 891813891356016662) (lf 3162395) (lf 3162395))) (node (node (lf 7527046280383705464964) (lf 864785690750517292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 109958277021768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373598) (lf 138004280148036) (lf 123160269373598) (lf 123160269373598)) (node (lf 918828887084204043) (lf 7969885242734605287460) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 14564139157) (lf 1116992771199516724) (lf 14564139157) (lf 14564139157)) (node (lf 1153027620231151792) (lf 9150621008329054142554) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 60480320782378) (lf 828753600028393480) (lf 60480320782378) (lf 60480320782378)) (node (lf 1026932874287022156) (lf 1044943978355015748) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 10625756950164884652048) (lf 8412616117599299239990) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638012101) (lf 1130507970007253012) (lf 15638012101) (lf 15638012101)) (node (lf 141303956299961) (lf 999895883695505420) (lf 141303956299961) (lf 141303956299961)) (lf 1116978477548339228))) (node (node (node (lf 11074117765) (lf 100062672109608) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 8486403099391829803072) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 1130525563401519142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260715) (lf 7231862351899992031258) (lf 3260715) (lf 3260715))) (node (node (lf 1695889) (lf 8412553061706957799468) (lf 1695889) (lf 1695889)) (node (lf 105016045559963) (lf 1035940071327039564) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 138004280361054) (lf 15369789603) (lf 15369789603)) (node (lf 136348502523956) (lf 1044943976341749798) (lf 136348502523956) (lf 136348502523956))) (node (node (lf 85232590957989897410068490) (lf 918844280247222324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1130485978969063432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449927759) (lf 891813890416492552) (lf 7449927759) (lf 7449927759)) (lf 119855827861590)) (node (node (lf 15235113123) (lf 1008906378532274230) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 138001058545686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105581) (lf 8191029990041315360788) (lf 2105581) (lf 2105581)) (lf 837755299711893532))) (node (node (node (lf 40134926016521) (lf 1035933474257109032) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 1035933474257289280) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007624) (lf 138001461411902) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178845) (lf 891802890870751264) (lf 3178845) (lf 3178845))) (node (node (lf 1450129) (lf 9150503889449974857772) (lf 1450129) (lf 1450129)) (node (lf 1564735) (lf 123151745466452) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 792714907404632072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 102263641784378) (lf 972885283463430212) (lf 102263641784378) (lf 102263641784378))) (node (node (lf 15944730714125) (lf 1008926169741606964) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 1103492968507588616) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2023651) (lf 8191327221019652587528) (lf 2023651) (lf 2023651)) (lf 1117015862219309152)) (node (node (lf 125355399856260) (lf 9150620988537844842550) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 1130511268944838682) (lf 130305886871693) (lf 130305886871693)) (node (lf 3187075) (lf 127555161194516) (lf 3187075) (lf 3187075)) (lf 9150485866255372320796)))) (node (node (node (node (lf 1204357) (lf 9150611967044938924060) (lf 1204357) (lf 1204357)) (node (lf 2751774756) (lf 8265060181606887161914) (lf 2751774756) (lf 2751774756)) (node (lf 16040714439) (lf 138003608223776) (lf 16040714439) (lf 16040714439)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 81000833945388945089052676) (lf 1035947767908483112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140413874196) (lf 9150503904843137646664) (lf 29140413874196) (lf 29140413874196)) (node (lf 696349) (lf 1130511271360757822) (lf 696349) (lf 696349)) (node (lf 9060401192) (lf 882802294994272292) (lf 9060401192) (lf 9060401192))) (node (node (lf 10256777044239291965446) (lf 9150620983040286703660) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 1026943867054456918) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 747672307484590088) (lf 128108608659657) (lf 128108608659657)) (node (lf 981894678989979720) (lf 972886383511928902) (lf 981894678989979720) (lf 981894678989979720))) (node (node (lf 6375596059) (lf 7527136373262611120182) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 7986798647) (lf 891789696731185164) (lf 7986798647) (lf 7986798647)) (lf 774704903452196892))) (node (node (node (lf 2483101701) (lf 123151745187880) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8412724206189379584058) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130534359360454692) (lf 6107603027) (lf 6107603027)) (node (lf 3178785) (lf 7305766419586253045782) (lf 3178785) (lf 3178785))) (node (node (lf 253969) (lf 1116987273641361452) (lf 253969) (lf 253969)) (node (lf 12953526455) (lf 981894677043822664) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 1026915279751708683) (lf 972874287676063782) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 118759605059732) (lf 102261695397940) (lf 118759605059732) (lf 118759605059732)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 7453250292487068925960) (lf 15906480301) (lf 15906480301)) (node (lf 9060401236) (lf 1044953874094030918) (lf 9060401236) (lf 9060401236))) (node (node (lf 1335331) (lf 918834385179476022) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 1130514567077117972) (lf 14564270217) (lf 14564270217)) (node (lf 136904835801273) (lf 999900281742016524) (lf 136904835801273) (lf 136904835801273)) (lf 819740899725983772))) (node (node (node (lf 13221798021) (lf 102260219002920) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8265060184905422045248) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882133) (lf 138000521838634) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887))) (node (node (lf 1695879) (lf 864785692227010604) (lf 1695879) (lf 1695879)) (node (lf 102816351084699) (lf 8265123241897275113548) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 100064618528822) (lf 7453367404769078444074) (lf 100064618528822) (lf 100064618528822))) (node (node (lf 120407060603027) (lf 1117002666804314164) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 1103473177297993736) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040902862) (lf 1071957875511640072) (lf 16040902862) (lf 16040902862)) (lf 126452897726550)) (node (node (lf 55528088969251) (lf 1116992771199778870) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043708269824413548682) (lf 1130514567211335702) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941693) (lf 891794094777696276) (lf 1941693) (lf 1941693)) (lf 864776896133988380))) (node (node (node (lf 9740205152082650513412) (lf 109956800512040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879678096) (lf 8412697187890150195264) (lf 11879678096) (lf 11879678096)) (node (lf 6107521051) (lf 138002266718282) (lf 6107521051) (lf 6107521051)) (node (lf 3187075) (lf 891806189405683744) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1026915279752036396) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 1008926169741606996) (lf 35738356211759) (lf 35738356211759)) (node (lf 531485236082262054) (lf 8191020976244990836744) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 1026922978682372154) (lf 972886382975057990) (lf 1026922978682372154) (lf 1026922978682372154))) (node (node (lf 86322065875085) (lf 123152416636980) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878649892996) (lf 1130525561388253192) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056403) (lf 792714907673067532) (lf 2056403) (lf 2056403)) (lf 126450951569419)) (node (node (lf 30239321546787) (lf 864793388674187322) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062962225558880396) (lf 1130525562596212762) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 8191237155624174780436) (lf 3252619) (lf 3252619)) (lf 981870486714220572))))) (node (node (node (node (node (lf 155653) (lf 1116978477548601372) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 8486367067296275890234) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 138000118136864) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 8191264177221939052564) (lf 3211529) (lf 3211529))) (node (node (lf 106507) (lf 1008918473160097832) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 8486529200181396406336) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 16846225584) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 918820094950866972) (lf 15570698272) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 12013756563) (lf 1008900880974135340) (lf 12013756563) (lf 12013756563)) (node (lf 4228341807) (lf 1035951066443415636) (lf 4228341807) (lf 4228341807)) (node (lf 135805324288199) (lf 828744803935240200) (lf 135805324288199) (lf 135805324288199)) (node (lf 900825487650652224) (lf 127557845778520) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 103364630364308) (lf 1117019159478976564) (lf 103364630364308) (lf 103364630364308)) (node (lf 56630687899719) (lf 1130485979237498892) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224480056518695862450) (lf 1044917586317459468) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85765396955164))) (node (node (node (lf 1335431) (lf 837764092583575592) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1008908577555513402) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101173961) (lf 134701986906148) (lf 15101173961) (lf 15101173961)) (node (lf 3326223) (lf 882802294054748182) (lf 3326223) (lf 3326223))) (node (node (lf 112711552868493) (lf 1117015860944044072) (lf 112711552868493) (lf 112711552868493)) (node (lf 531454995955236886) (lf 1035937872303784008) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6510338139) (lf 138004280098878) (lf 6510338139) (lf 6510338139)) (node (lf 94561490010123) (lf 855785095276511268) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 10134659209) (lf 918834384642424884) (lf 10134659209) (lf 10134659209)) (node (lf 141300197744825) (lf 1117019159478976598) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542600) (lf 999873890375434248) (lf 128108541542600) (lf 128108541542600)) (node (lf 1117002667811340360) (lf 7305793463174249873470) (lf 1117002667811340360) (lf 1117002667811340360))) (node (node (lf 12819095707) (lf 8486367065097252634678) (lf 12819095707) (lf 12819095707)) (node (lf 48383411142664) (lf 1130485979774369812) (lf 48383411142664) (lf 48383411142664)) (node (lf 136356019617974) (lf 7231871351402665394188) (lf 136356019617974) (lf 136356019617974)) (lf 864776894657495068))) (node (node (node (lf 4630683653) (lf 864791188308672552) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9150620990736868098106) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973385285) (lf 1130507971215212582) (lf 5973385285) (lf 5973385285)) (node (lf 3162407) (lf 1044943975268007958) (lf 3162407) (lf 3162407))) (node (node (lf 385055) (lf 8412535047308448284716) (lf 385055) (lf 385055)) (node (lf 1531963) (lf 1026930673317609544) (lf 1531963) (lf 1531963)) (node (lf 17248821465) (lf 1130525565817438282) (lf 17248821465) (lf 17248821465)) (node (lf 109960223064116) (lf 999900283486847014) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 32437539397651) (lf 105558888153140) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 1117018059967381604) (lf 14161584323) (lf 14161584323)) (node (lf 7449960527) (lf 909823890879496200) (lf 7449960527) (lf 7449960527)) (lf 125353386082388)) (node (node (lf 11476967587) (lf 981884780365381686) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1130488178931875862) (lf 50032947060803) (lf 50032947060803)) (node (lf 9445854496202495295672) (lf 7969885229540465754124) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 819740901202378780))) (node (node (node (lf 581639) (lf 900825483422728232) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1008911876090396736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227975) (lf 891813891624452122) (lf 3227975) (lf 3227975))) (node (node (lf 2214731789) (lf 900814489111822380) (lf 2214731789) (lf 2214731789)) (node (lf 12953559227) (lf 9150593979034708475980) (lf 12953559227) (lf 12953559227)) (node (lf 128108474425541) (lf 792710509358055432) (lf 128108474425541) (lf 128108474425541)) (node (lf 100062672109579) (lf 15570763952) (lf 100062672109579) (lf 100062672109579))) (node (node (lf 8043618172539944263818) (lf 123151745450036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342723) (lf 134702523547656) (lf 112713432342723) (lf 112713432342723)) (node (lf 64877763379250) (lf 1044939576281907208) (lf 64877763379250) (lf 64877763379250)) (lf 119853881704455)) (node (node (lf 55528894341157) (lf 9150566945342316298294) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 137999044313114) (lf 1679437) (lf 1679437)) (node (lf 7919616062) (lf 792724803814735892) (lf 7919616062) (lf 7919616062)) (lf 864776897476165660)))) (node (node (node (node (lf 286731) (lf 981870487788011548) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 900822185693216826) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695943) (lf 138001460477984) (lf 1695943) (lf 1695943)) (node (lf 3326217) (lf 1044957169273520148) (lf 3326217) (lf 3326217))) (node (node (lf 1155211) (lf 119852807913512) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 9150620994035402981440) (lf 12282388643) (lf 12282388643)) (node (lf 745557) (lf 134703463465030) (lf 745557) (lf 745557)) (node (lf 85769020735499) (lf 891820483057057824) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 10182981046450943836164) (lf 981879283881033772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372703) (lf 1117018059967332436) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394310) (lf 8191029983444245594120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1116998269764829248) (lf 972881985465417790) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 1302559) (lf 837769591886659638) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1130496974353940492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991351) (lf 7231817308207136849932) (lf 991351) (lf 991351)) (lf 900805692213231644))) (node (node (node (lf 1335443) (lf 1008900880973791272) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 981886979388653626) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159128408264) (lf 1103489671851704356) (lf 123159128408264) (lf 123159128408264)) (node (lf 3227927) (lf 1071953478404653078) (lf 3227927) (lf 3227927))) (node (node (lf 112711552966797) (lf 136347495776296) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 1008916274136924232) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 1103500669115629636) (lf 123710025195727) (lf 123710025195727)) (node (lf 837764092583575563) (lf 7305793448880598712356) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 14564139159) (lf 1026920777309929524) (lf 14564139159) (lf 14564139159)) (node (lf 869299194305118384) (lf 1026940568922259546) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076604459) (lf 792723703497785352) (lf 61030076604459) (lf 61030076604459)) (node (lf 112159246434380) (lf 1044943977952362558) (lf 112159246434380) (lf 112159246434380))) (node (node (lf 14966841503) (lf 900819986669961270) (lf 14966841503) (lf 14966841503)) (node (lf 15638012103) (lf 1130496974890811412) (lf 15638012103) (lf 15638012103)) (node (lf 8121139288) (lf 891809492638416908) (lf 8121139288) (lf 8121139288)) (lf 1008892084880834588))) (node (node (node (lf 11074084997) (lf 981884780365135912) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 900825484362317888) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775721031) (lf 1130512369261789222) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162411) (lf 1071984264730230806) (lf 3162411) (lf 3162411))) (node (node (lf 1187979) (lf 7379535393577343860780) (lf 1187979) (lf 1187979)) (node (lf 34088820293658) (lf 981896874993287244) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 1130525566756962392) (lf 7181492323) (lf 7181492323)) (node (lf 123154631229492) (lf 8191237165519779430438) (lf 123154631229492) (lf 123154631229492))) (node (node (lf 85231410240267290920763402) (lf 1035933474257109044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 1071953477465128968) (lf 61030076833871) (lf 61030076833871)) (lf 136348502523988)) (node (node (lf 12013854883) (lf 100062672355382) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1130496975025029142) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056429) (lf 792716007721582612) (lf 2056429) (lf 2056429)) (lf 837755298235498524))) (node (node (node (lf 1630343) (lf 981890277923356712) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1116998268757901376) (lf 7449468971) (lf 7449468971)) (node (lf 15101272265) (lf 1130534359763107882) (lf 15101272265) (lf 15101272265)) (node (lf 3195211) (lf 7969885237237047148570) (lf 3195211) (lf 3195211))) (node (node (lf 1187981) (lf 9150485875051465343020) (lf 1187981) (lf 1187981)) (node (lf 12953559197) (lf 9150621000632472748108) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 5534689829625983565832) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 918836583665713163) (lf 972881984928546878) (lf 918836583665713163) (lf 918836583665713163))) (node (node (lf 18143888236565) (lf 136347495596084) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 1130511267736879112) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007251) (lf 1044942874816839688) (lf 2007251) (lf 2007251)) (lf 1026943869403299936)) (node (node (lf 94569074278532) (lf 8486529194683838267446) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480331) (lf 138000521707546) (lf 15906480331) (lf 15906480331)) (node (lf 17248821441) (lf 7453250299084138692628) (lf 17248821441) (lf 17248821441)) (lf 900805693153017884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892085552283676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 9150485882748046737466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 138001997414432) (lf 14966972619) (lf 14966972619)) (node (lf 3260685) (lf 96767089836054) (lf 3260685) (lf 3260685))) (node (node (lf 1155085) (lf 136347495596072) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 8412634141893413404744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794701) (lf 138003608961118) (lf 794701) (lf 794701)) (node (lf 109960223064104) (lf 127556636950560) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 1237015) (lf 1008900881645305900) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 1008926169741606998) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870068535266164902) (lf 828747002958528520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 109956800512011) (lf 972885284000301124) (lf 109956800512011) (lf 109956800512011))) (node (node (lf 6375612447) (lf 837769593363054646) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 1130507969470382092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974935) (lf 8781343810401557757964) (lf 974935) (lf 974935)) (lf 1116978477548240924))) (node (node (node (lf 1089541) (lf 109955995041832) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 8486484160886587736122) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123159128375440) (lf 1130514568150859812) (lf 123159128375440) (lf 123159128375440)) (node (lf 3195163) (lf 909828289865531414) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980976582794) (lf 900814488306352172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076626847213796245654) (lf 1117002666804428872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 1130534361507938372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 94567060373548) (lf 1044943976207532068) (lf 94567060373548) (lf 94567060373548))) (node (node (lf 14564139145) (lf 864793387331960884) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231119024) (lf 1117012562409242714) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 58830449360938) (lf 1044926382142177288) (lf 58830449360938) (lf 58830449360938)) (node (lf 1026932871938015243) (lf 8191327254005001420868) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 10625756967207516225564) (lf 8486403093894271664182) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490495625) (lf 1103489670777962516) (lf 13490495625) (lf 13490495625)) (node (lf 136905775456441) (lf 127555161128972) (lf 136905775456441) (lf 136905775456441)) (lf 6863008536317934354460))) (node (node (node (lf 13221601413) (lf 864793387331960872) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 9150485886046581620800) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 138004279902246) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 7305649328194964455450) (lf 3309867) (lf 3309867))) (node (node (lf 1302667) (lf 9150422824656682041388) (lf 1302667) (lf 1302667)) (node (lf 103916399583387) (lf 112157300260940) (lf 103916399583387) (lf 103916399583387)) (node (lf 15504007363) (lf 1130534363252768862) (lf 15504007363) (lf 15504007363)) (node (lf 136347495333899) (lf 891809494651682858) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 102815008792731) (lf 109956934729780) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 1958118) (lf 909828288926007304) (lf 1958118) (lf 1958118)) (lf 119852807929867)) (node (node (lf 8338730055520019054755) (lf 1026920777310191670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 1130507970141470742) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105533) (lf 7305604288900155785236) (lf 2105533) (lf 2105533)) (lf 9150422815860589019164))) (node (node (node (lf 9740061023700435124228) (lf 105560230330408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 106114751766673) (lf 105560230510656) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 134703329181764) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 96768163627040) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 94563772039212) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 125351037157460) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 102260353220619) (lf 999906881227702340) (lf 102260353220619) (lf 102260353220619))) (node (node (lf 18143888187405) (lf 119853881704500) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 1130514566271811592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023635) (lf 1044953869933281288) (lf 2023635) (lf 2023635)) (lf 1117018060974129252)) (node (node (lf 1026915284114751620) (lf 1116992771199942710) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906480325) (lf 1103490770692259866) (lf 15906480325) (lf 15906480325)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139)) (lf 918820091528314908)))) (node (node (node (node (lf 1335429) (lf 1035913683316555804) (lf 1335429) (lf 1335429)) (node (lf 2751774728) (lf 8412634134196832010298) (lf 2751774728) (lf 2751774728)) (node (lf 16040845519) (lf 16443572256) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 1044925283570057238) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017446539126980612) (lf 119853881704488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557064724) (lf 109956934828104) (lf 3557064724) (lf 3557064724)) (node (lf 630813) (lf 1130512370872401982) (lf 630813) (lf 630813)) (node (lf 119855827861544) (lf 891809494249029668) (lf 119855827861544) (lf 119855827861544))) (node (node (lf 84023517546408279781031942) (lf 1116987273641803820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532542) (lf 123152416637014) (lf 532542) (lf 532542)) (node (lf 136904835915977) (lf 96766150311944) (lf 136904835915977) (lf 136904835915977)) (node (lf 981894675969933323) (lf 999907981276201030) (lf 981894675969933323) (lf 981894675969933323))) (node (node (lf 4228112407) (lf 864791189650931766) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1130514566540247052) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986667575) (lf 909804095509102604) (lf 7986667575) (lf 7986667575)) (lf 8043555121041219354652))) (node (node (node (lf 4630585349) (lf 125351036878888) (lf 4630585349) (lf 4630585349)) (node (lf 24741830492172) (lf 1008908578226700346) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107619411) (lf 1130496976098770982) (lf 6107619411) (lf 6107619411)) (node (lf 3211553) (lf 8191210135125922136086) (lf 3211553) (lf 3211553))) (node (node (lf 385041) (lf 7379517379178834346028) (lf 385041) (lf 385041)) (node (lf 136902151184567) (lf 9150566955237920948296) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338081) (lf 1130525565549002822) (lf 6510338081) (lf 6510338081)) (node (lf 94567060553772) (lf 127555161341990) (lf 94567060553772) (lf 94567060553772))) (node (node (lf 972878684649324680) (lf 1116994970222805044) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 101166882029576) (lf 130307430383788) (lf 130307430383788)) (node (lf 5772050443) (lf 8781623065464292442182) (lf 5772050443) (lf 5772050443))) (node (node (lf 2617548835) (lf 8265060179407863906358) (lf 2617548835) (lf 2617548835)) (node (lf 15638012041) (lf 1130525562193559572) (lf 15638012041) (lf 15638012041)) (node (lf 9445854497302812360920) (lf 8191210129628363997196) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 8043600157037493141532))) (node (node (node (lf 1105927) (lf 981886979388424232) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 8486421113790339317824) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348809) (lf 138001058709546) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 7969759136447480545306) (lf 3350935) (lf 3350935))) (node (node (lf 1695903) (lf 8265006130714777223212) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029098) (lf 9150566957436944203852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778798148) (lf 5534653800828964536328) (lf 6778798148) (lf 6778798148)) (node (lf 1008906381149601846) (lf 7969903260431649685546) (lf 1008906381149601846) (lf 1008906381149601846))) (node (node (lf 120409073885339) (lf 112155823800372) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 1130494775062216712) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040902862) (lf 7231979435594699227144) (lf 16040902862) (lf 16040902862)) (lf 136348502523990)) (node (node (lf 29140078370853) (lf 8265123229802647207990) (lf 29140078370853) (lf 29140078370853)) (node (lf 927853687049044106) (lf 1130525562327777302) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1153058959936815292) (lf 999880487445200916) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 8043645193033766928412))) (node (node (node (lf 9740205152083120300038) (lf 109956934729768) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105564995944592) (lf 8486484164185122619456) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 134704671359064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 909820588183601184) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1035922479140995116) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 1026940568519524436) (lf 4362592311) (lf 4362592311)) (node (lf 531485236082032678) (lf 1044916486537379848) (lf 531485236082032678) (lf 531485236082032678)) (node (lf 1026922976333217803) (lf 999907980739330118) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 103914386186389) (lf 1117015860944044084) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 134705744773128) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 7305577262904345001996) (lf 2056371) (lf 2056371)) (lf 1117019160485757030)) (node (node (lf 30239724216359) (lf 864793388808405050) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 138004279803930) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 1044942875622146068) (lf 3285391) (lf 3285391)) (lf 1008892084881096732))))) (node (node (node (node (node (lf 286725) (lf 1116978477548617756) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 864793390150582330) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 16443113504) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 1044946174157078548) (lf 3227913) (lf 3227913))) (node (node (lf 221195) (lf 1026932871938015272) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 1026926275271098432) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331803290) (lf 134706147754094) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 85770967351324) (lf 108863999754272) (lf 85770967351324) (lf 85770967351324))) (node (node (lf 14161240211) (lf 1116987273641639980) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 123152416637012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805324288167) (lf 7231799291609604079624) (lf 135805324288167) (lf 135805324288167)) (node (lf 105562176651328) (lf 1071975470382039128) (lf 105562176651328) (lf 105562176651328))) (node (node (lf 103364630364300) (lf 136347495776308) (lf 103364630364300) (lf 103364630364300)) (node (lf 98530627489893313900199942) (lf 1130488178260787212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 6125012663782550487052) (lf 2040053) (lf 2040053)) (lf 819740897712603164))) (node (node (node (lf 1597575) (lf 864785690750451752) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1026922976333430842) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758963857) (lf 138000521789476) (lf 13758963857) (lf 13758963857)) (node (lf 3227925) (lf 891809493309505558) (lf 3227925) (lf 3227925))) (node (node (lf 95118293049477) (lf 1117018059967332392) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 109958277005384) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 1130534361105285182) (lf 6510338135) (lf 6510338135)) (node (lf 819749699241558060) (lf 891813892295540772) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 12416376981) (lf 100061195714612) (lf 12416376981) (lf 12416376981)) (node (lf 141300197744817) (lf 8412724223781565628506) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117020816129425608) (lf 127552475889672) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1117002668079775816) (lf 7969876249829001691198) (lf 1117002668079775816) (lf 1117002668079775816))) (node (node (lf 14966579355) (lf 864791191127326774) (lf 14966579355) (lf 14966579355)) (node (lf 48383411126280) (lf 1130488178797658132) (lf 48383411126280) (lf 48383411126280)) (node (lf 2039929) (lf 8191102043237306908684) (lf 2039929) (lf 2039929)) (lf 918820090991247388))) (node (node (node (lf 4630814725) (lf 900819985864507432) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 1116994970223198266) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385237) (lf 1103489671985922086) (lf 5973385237) (lf 5973385237)) (node (lf 3227943) (lf 8781541974282720559126) (lf 3227943) (lf 3227943))) (node (node (lf 647199) (lf 8486322023603420708908) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 9150611991234194735176) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668568) (lf 134705745313866) (lf 140752589668568) (lf 140752589668568)) (node (lf 9060384820) (lf 127555698212902) (lf 9060384820) (lf 9060384820))) (node (node (lf 50029725442067) (lf 981890277923356724) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 1117019159479009382) (lf 15235326147) (lf 15235326147)) (node (lf 7449960495) (lf 972874285662797832) (lf 7449960495) (lf 7449960495)) (lf 125351037141003)) (node (node (lf 12013838499) (lf 1008906378532257846) (lf 12013838499) (lf 12013838499)) (node (lf 58829040083011) (lf 137998775877654) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056411) (lf 1044943974596919308) (lf 2056411) (lf 2056411)) (lf 9150404801462079504412))) (node (node (node (lf 1122439) (lf 918839882200645672) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 1026926274868314176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260743) (lf 999900282681540634) (lf 3260743) (lf 3260743))) (node (node (lf 2214731785) (lf 900814489246040108) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 8486529206778466173004) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425509) (lf 828739306377019400) (lf 128108474425509) (lf 128108474425509)) (node (lf 1116992772206690358) (lf 130854233178222) (lf 1116992772206690358) (lf 1116992772206690358))) (node (node (lf 8043618171440365453450) (lf 125351037141044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 138001058430984) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023669) (lf 8781505937789120135176) (lf 2023669) (lf 2023669)) (lf 119853881704459)) (node (node (lf 88255274378863047984037892) (lf 8412724203990356328502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996997) (lf 1130493676758532122) (lf 5167996997) (lf 5167996997)) (node (lf 7382745150) (lf 7305658332095684329492) (lf 7382745150) (lf 7382745150)) (lf 9150449837458353291292)))) (node (node (node (node (lf 286739) (lf 9150566931048665137180) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 900822185827434554) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827023) (lf 134703328296992) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 6272586621870053474326) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 123151745450024) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 1116998268758081600) (lf 12282388627) (lf 12282388627)) (node (lf 745549) (lf 138001998348358) (lf 745549) (lf 745549)) (node (lf 1116978478555529244) (lf 972885277557686304) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 10537312403) (lf 9150566939844758159404) (lf 10537312403) (lf 10537312403)) (node (lf 105015911309471) (lf 126450951569492) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394278) (lf 1044917586049024008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 918844284206678088) (lf 999903583229689918) (lf 918844284206678088) (lf 918844284206678088))) (node (node (lf 2214846491) (lf 8043618185729653817398) (lf 2214846491) (lf 2214846491)) (node (lf 113812943986883) (lf 134701986709516) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495)) (lf 85767544438812))) (node (node (node (lf 1597587) (lf 1116987273641295912) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 1008908577555529786) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008919579920498832) (lf 1130511269615927332) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3277079) (lf 855785094336987158) (lf 3277079) (lf 3277079))) (node (node (lf 6346382602072256233604) (lf 819749693805723692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010591510958326464662) (lf 1026930672914841672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195679) (lf 1130525565414785092) (lf 123710025195679) (lf 123710025195679)) (node (lf 864785695515344940) (lf 7453367401470543560740) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 12416360585) (lf 1035927976698888244) (lf 12416360585) (lf 12416360585)) (node (lf 9445602264933595545776) (lf 9150612001129799385178) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 60480320979018) (lf 6272640657369000624136) (lf 60480320979018) (lf 60480320979018)) (node (lf 112155958018059) (lf 1044953873557159998) (lf 112155958018059) (lf 112155958018059))) (node (node (lf 999903581552459926) (lf 900819986804178998) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512009) (lf 134701986775060) (lf 13490512009) (lf 13490512009)) (node (lf 991320) (lf 909823891147931660) (lf 991320) (lf 991320)) (lf 1026906483658752028))) (node (node (node (lf 13221568645) (lf 1026920777309929512) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 8043681241621995257920) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1130514568285077542) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 891797393312579610) (lf 3195179) (lf 3195179))) (node (node (lf 1187975) (lf 837764094328520748) (lf 1187975) (lf 1187975)) (node (lf 32438948806682) (lf 1008918473160163404) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 134705745428568) (lf 15504023779) (lf 15504023779)) (node (lf 9060565044) (lf 1044942876830105638) (lf 9060565044) (lf 9060565044))) (node (node (lf 85232590831888008332066826) (lf 105560230330420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1130484879457419272) (lf 14161633475) (lf 14161633475)) (node (lf 7449960527) (lf 855785093397463048) (lf 7449960527) (lf 7449960527)) (lf 136347495596043)) (node (node (lf 15235080355) (lf 1116992771199762486) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 134701986791446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056381) (lf 7231799298206673846292) (lf 2056381) (lf 2056381)) (lf 8043618171436002656284))) (node (node (node (lf 1122313) (lf 1008911876090232872) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1008911876090413120) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 16443179184) (lf 16711950553) (lf 16711950553)) (node (lf 3244363) (lf 8781541976481743814682) (lf 3244363) (lf 3244363))) (node (node (lf 11879456905) (lf 918828887621337132) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 1117004865827848268) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 666607513789169672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 102263641767994) (lf 127556100948030) (lf 102263641767994) (lf 102263641767994))) (node (node (lf 18143888236557) (lf 123151745466420) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 1103490769484300296) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007219) (lf 1044943974328483848) (lf 2007219) (lf 2007219)) (lf 1035951068658057312)) (node (node (lf 125355869642914) (lf 9150611981338590085174) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980237) (lf 138001058578458) (lf 13758980237) (lf 13758980237)) (node (lf 141303889002688) (lf 891809493175287828) (lf 141303889002688) (lf 141303889002688)) (lf 8043681221830785957916)))) (node (node (node (node (lf 1106053) (lf 9150593952646429409308) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 918836584202731578) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040714443) (lf 138002265882656) (lf 16040714443) (lf 16040714443)) (node (lf 3293453) (lf 891795194289324054) (lf 3293453) (lf 3293453))) (node (node (lf 42334217805837) (lf 7114244136) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557179428) (lf 8486421118188385828936) (lf 3557179428) (lf 3557179428)) (node (lf 794653) (lf 16443572408) (lf 794653) (lf 794653)) (node (lf 112159246352424) (lf 792724804888477732) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 10256632915856606773254) (lf 9150593961442522431532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 119853881704534) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870067985174806694) (lf 7231817306008113594376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 109960223178824) (lf 999906881764573252) (lf 109960223178824) (lf 109960223178824))) (node (node (lf 2080595991) (lf 9150422830154240180278) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 1130511268005314572) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974903) (lf 96766418747404) (lf 974903) (lf 974903)) (lf 774704901304713244))) (node (node (node (lf 872488965) (lf 112155286732840) (lf 872488965) (lf 872488965)) (node (lf 102266058326154) (lf 981886980462428218) (lf 102266058326154) (lf 102266058326154)) (node (lf 123158994157712) (lf 1130525563267301412) (lf 123158994157712) (lf 123158994157712)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315))) (node (node (lf 7527046286980775231620) (lf 94563637559340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 8265123239698251857992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 1130514570432561222) (lf 123160269275294) (lf 123160269275294)) (node (lf 94563637493771) (lf 101166882275366) (lf 94563637493771) (lf 94563637493771))) (node (node (lf 101165137297544) (lf 102260219002932) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027620096901296) (lf 1026943867457142880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676941) (lf 792727002032717832) (lf 15906676941) (lf 15906676941)) (node (lf 1035940073541779532) (lf 1044953873959813188) (lf 1035940073541779532) (lf 1035940073541779532))) (node (node (lf 10625756967207516225552) (lf 900819988146356278) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595131529) (lf 1103490770289606676) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956185305) (lf 855785093665898508) (lf 141303956185305) (lf 141303956185305)) (lf 7379517370382741323804))) (node (node (node (lf 11074183301) (lf 900822184887795752) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 918839882737614912) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 1130534359494672422) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244351) (lf 7305658335394219212826) (lf 3244351) (lf 3244351))) (node (node (lf 1695883) (lf 7379562415175108132908) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 1117004865827668044) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 134706148212846) (lf 15504007331) (lf 15504007331)) (node (lf 900819990092513334) (lf 972874287944499242) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 120407194837147) (lf 981894675969933364) (lf 120407194837147) (lf 120407194837147)) (node (lf 42336097181763) (lf 137997836353544) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040902862) (lf 999900281473581064) (lf 16040902862) (lf 16040902862)) (lf 123154362794070)) (node (node (lf 1351717) (lf 1035927976699150390) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1130511268676403222) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007277) (lf 8191048004439824875540) (lf 2007277) (lf 2007277)) (lf 7527136358968959959068))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105564995944592) (lf 1116998268757917760) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376087627) (lf 134703463399494) (lf 6376087627) (lf 6376087627)) (node (lf 3285391) (lf 882796790993436704) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 981879282807242796) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 7114244180) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 7010429355525432049672) (lf 61029808136231) (lf 61029808136231)) (node (lf 981886982677020730) (lf 127556503601220) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 2214830101) (lf 1117012562409111604) (lf 2214830101) (lf 2214830101)) (node (lf 1026930679425286276) (lf 1103500665089097736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023603) (lf 1044957168468213768) (lf 2023603) (lf 2023603)) (lf 1117018059967332363)) (node (node (lf 125355869642884) (lf 7379562422871689527354) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758931085) (lf 1130512368456482842) (lf 13758931085) (lf 13758931085)) (node (lf 3219847) (lf 1044939577087213588) (lf 3219847) (lf 3219847)) (lf 8265060165114212745244)))) (node (node (node (node (lf 1597573) (lf 9150620974244193681436) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 918836585679126586) (lf 1400875) (lf 1400875)) (node (lf 13893214409) (lf 138004682096672) (lf 13893214409) (lf 13893214409)) (node (lf 3244303) (lf 792724803948953622) (lf 3244303) (lf 3244303))) (node (node (lf 81000834017453136398098442) (lf 1117012562409111592) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 981894675970031688) (lf 1499191) (lf 1499191)) (node (lf 12839366270349736509468) (lf 1130514569895690302) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 123154362794024) (lf 972874287541846052) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 12282159251) (lf 837769590141796404) (lf 12282159251) (lf 12282159251)) (node (lf 532512) (lf 1117015860944044118) (lf 532512) (lf 532512)) (node (lf 136904835899593) (lf 101164196823048) (lf 136904835899593) (lf 136904835899593)) (node (lf 1008916276754251848) (lf 999910180299456586) (lf 1008916276754251848) (lf 1008916276754251848))) (node (node (lf 6375596055) (lf 8043645207327418089526) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1130525561656688652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130791) (lf 127552744325132) (lf 16712130791) (lf 16712130791)) (lf 8264916049926136627228))) (node (node (node (lf 1409392645) (lf 126450682724392) (lf 1409392645) (lf 1409392645)) (node (lf 3020242980) (lf 9150593969139103825978) (lf 3020242980) (lf 3020242980)) (node (lf 14698569923) (lf 134701986922534) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 1044942875756363798) (lf 3244321) (lf 3244321))) (node (node (lf 647185) (lf 819749695819005996) (lf 647185) (lf 647185)) (node (lf 16711622839) (lf 8412724213885960978504) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 134705745281094) (lf 53332690018337) (lf 53332690018337)) (node (lf 1116987274648551468) (lf 1071953479478394918) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 118759605059720) (lf 900825483422728244) (lf 118759605059720) (lf 118759605059720)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 855780695350951944) (lf 1957999) (lf 1957999)) (node (lf 119852807913483) (lf 1071984267951456326) (lf 119852807913483) (lf 119852807913483))) (node (node (lf 2885984291) (lf 8486421108292781178934) (lf 2885984291) (lf 2885984291)) (node (lf 8560262138234951729288) (lf 134705744871444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9445854497302812360888) (lf 7305793435686459179020) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 8264961085922410414108))) (node (node (node (lf 73735) (lf 1008908577555300392) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 9150503900445091135552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 1130507971483648042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178821) (lf 8781415875692177211418) (lf 3178821) (lf 3178821))) (node (node (lf 927828394321723526) (lf 8412580083304722071596) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9224227824150620029082) (lf 8412724216084984234060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778798116) (lf 5682227753418909384712) (lf 6778798116) (lf 6778798116)) (node (lf 1026920779659116598) (lf 108864000622662) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 120409073868947) (lf 1008918473160097844) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 1130496974085505032) (lf 55531042054213) (lf 55531042054213)) (node (lf 974947) (lf 7305766411889671651336) (lf 974947) (lf 974947)) (lf 1008926172358901850)) (node (node (lf 55528357437477) (lf 8412697182392592056374) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982156300426) (lf 134705744887830) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449862207) (lf 127553281196052) (lf 7449862207) (lf 7449862207)) (lf 8265006121918684200988))) (node (node (node (lf 13490004101) (lf 1008916274136809512) (lf 13490004101) (lf 13490004101)) (node (lf 12886352016) (lf 9150566950839874437184) (lf 12886352016) (lf 12886352016)) (node (lf 122610245001371) (lf 138003206242392) (lf 122610245001371) (lf 122610245001371)) (node (lf 112159246352395) (lf 107763951239200) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 10403094675) (lf 94565114216492) (lf 10403094675) (lf 10403094675)) (node (lf 4362592303) (lf 119853881704532) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 5682272789415183171592) (lf 128108608643271) (lf 128108608643271)) (node (lf 102263641948218) (lf 127556637818950) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 103914386186381) (lf 1035953265466703924) (lf 103914386186381) (lf 103914386186381)) (node (lf 47833655337027) (lf 138004279656456) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795)) (lf 1117019160754192486)) (node (node (lf 56628540153895) (lf 8043645209526441345082) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 1130534358689366042) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 7453376399873705295892) (lf 3293443) (lf 3293443)) (lf 1026906483659014172))))) (node (node (node (node (node (lf 548869) (lf 8265123215508996046876) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 9150449853951027707962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 16845766688) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 8191327227616722354196) (lf 3260681) (lf 3260681))) (node (node (lf 352267) (lf 112157300195368) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 9150611986836148224064) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 138004682637422) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 85770967367708) (lf 122058139484192) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 1220629) (lf 8265123224305089069100) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 1117015860944044116) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608413863) (lf 7305586267904576503816) (lf 128108608413863) (lf 128108608413863)) (node (lf 105562176667712) (lf 130857454403694) (lf 105562176667712) (lf 105562176667712))) (node (node (lf 846763051944411276) (lf 7379535399074901999670) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 137998104789004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269)) (lf 837755296490520604))) (node (node (node (lf 1335435) (lf 900814488306286632) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 102261695610938) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101173905) (lf 138001058660388) (lf 15101173905) (lf 15101173905)) (node (lf 3162391) (lf 972874286602321942) (lf 3162391) (lf 3162391))) (node (node (lf 112710479093893) (lf 126450951569448) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 1117002666804412488) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 1103490773510832196) (lf 6376087639) (lf 6376087639)) (node (lf 819749693805658123) (lf 127555698196516) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 12416376969) (lf 100061329932340) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171377) (lf 1008926170412744794) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093896) (lf 6125057697579801018376) (lf 136355080093896) (lf 136355080093896)) (node (lf 112159246417996) (lf 8191237178713918963774) (lf 112159246417996) (lf 112159246417996))) (node (node (lf 12819095703) (lf 9150449851752004452406) (lf 12819095703) (lf 12819095703)) (node (lf 13490512069) (lf 137998641659924) (lf 13490512069) (lf 13490512069)) (node (lf 8121139288) (lf 7453250294686092181516) (lf 8121139288) (lf 8121139288)) (lf 85767544537116))) (node (node (node (lf 9463472261) (lf 918834384642424872) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 7527172407557188288576) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 1130511269750145062) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260711) (lf 8781623039076013375510) (lf 3260711) (lf 3260711))) (node (node (lf 647215) (lf 819749697295401004) (lf 647215) (lf 647215)) (node (lf 32439015923739) (lf 1035937872572366920) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 138004280197194) (lf 6913040483) (lf 6913040483)) (node (lf 9060401204) (lf 8191210143922015158310) (lf 9060401204) (lf 9060401204))) (node (node (lf 50031738724379) (lf 1008911876090232884) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 909415) (lf 999895883427069960) (lf 909415) (lf 909415)) (lf 126452897726548)) (node (node (lf 15235063971) (lf 1026920777310175286) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1130493676490096662) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056379) (lf 7969903243938975268876) (lf 2056379) (lf 2056379)) (lf 7379535384781250838556))) (node (node (node (lf 1237127) (lf 105558753935400) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 1035933474257272896) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 134705745051690) (lf 66526963769417) (lf 66526963769417)) (node (lf 3342663) (lf 7305793443383040573466) (lf 3342663) (lf 3342663))) (node (node (lf 9731940489) (lf 8043681230626878980140) (lf 9731940489) (lf 9731940489)) (node (lf 12685107357) (lf 9150611993433217990732) (lf 12685107357) (lf 12685107357)) (node (lf 128108474179749) (lf 7453115184498247565320) (lf 128108474179749) (lf 128108474179749)) (node (lf 900822189115768890) (lf 882809992380973118) (lf 900822189115768890) (lf 900822189115768890))) (node (node (lf 8043618172539877081226) (lf 126450682986548) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056437) (lf 7305793433487435923464) (lf 2056437) (lf 2056437)) (lf 119856096428122)) (node (node (lf 125905692565667) (lf 1008906379203444790) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1130494776270176282) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018081) (lf 8191102047635353419796) (lf 17249018081) (lf 17249018081)) (lf 7527172387765978988572)))) (node (node (node (node (lf 548883) (lf 8412724189696705167388) (lf 548883) (lf 548883)) (node (lf 100066766635142) (lf 8043681238323460374586) (lf 100066766635142) (lf 100066766635142)) (node (lf 1958095) (lf 138001863180320) (lf 1958095) (lf 1958095)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 1400971) (lf 125351037141032) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 918844280784126024) (lf 12550824099) (lf 12550824099)) (node (lf 745501) (lf 138002266783818) (lf 745501) (lf 745501)) (node (lf 102263641554984) (lf 127556502716448) (lf 102263641554984) (lf 102263641554984))) (node (node (lf 10537312389) (lf 8412724198492798189612) (lf 10537312389) (lf 10537312389)) (node (lf 864796144299327646) (lf 1117019159478976596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8781695141208057757862) (lf 693629111553441800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 918844280247222283) (lf 127556101013566) (lf 918844280247222283) (lf 918844280247222283))) (node (node (lf 2214846487) (lf 8412553067204515938358) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 138000521592844) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479)) (lf 1008892084880736284))) (node (node (node (lf 1597603) (lf 100059182432296) (lf 1597603) (lf 1597603)) (node (lf 94569476931722) (lf 102261695627322) (lf 94569476931722) (lf 94569476931722)) (node (lf 113263389507728) (lf 1103490771363348516) (lf 113263389507728) (lf 113263389507728)) (node (lf 3293463) (lf 882806692101259286) (lf 3293463) (lf 3293463))) (node (node (lf 7526974222789667537028) (lf 837764092583641132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 1035937872303800392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373646) (lf 134705745264708) (lf 123160269373646) (lf 123160269373646)) (node (lf 864785690750451723) (lf 1044942876695887908) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 14563844233) (lf 100062672109620) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620231151800) (lf 1035947768177016922) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 60480320978986) (lf 792724803009429512) (lf 60480320978986) (lf 60480320978986)) (node (lf 1008918476045942860) (lf 1071984267414585406) (lf 1008918476045942860) (lf 1008918476045942860))) (node (node (lf 10625612834976808796176) (lf 8043681236124437119030) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128106595147913) (lf 138000521658388) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303956300009) (lf 972874285931233292) (lf 141303956300009) (lf 141303956300009)) (lf 85769020932124))) (node (node (node (lf 10000375941) (lf 1035927976698888232) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 8412616123096857378880) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1130522264866586662) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 127553683849242) (lf 3244331) (lf 3244331))) (node (node (lf 1302673) (lf 8264979109117012951084) (lf 1302673) (lf 1302673)) (node (lf 105016045559979) (lf 1026932871938080844) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 134705745477726) (lf 15369789635) (lf 15369789635)) (node (lf 9329000500) (lf 7969885243834116915238) (lf 9329000500) (lf 9329000500))) (node (node (lf 85232590957989897477251082) (lf 1116998268757737524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1103464381204840456) (lf 15235375299) (lf 15235375299)) (node (lf 7449960495) (lf 882806691161735176) (lf 7449960495) (lf 7449960495)) (lf 136348770959444)) (node (node (lf 12013887651) (lf 981884780365398070) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 138000521674774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105589) (lf 7305586274501646270484) (lf 2105589) (lf 2105589)) (lf 8264979100320919928860))) (node (node (node (lf 40134925950981) (lf 1026926274868150312) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449468967) (lf 1026926274868330560) (lf 7449468967) (lf 7449468967)) (node (lf 16711885001) (lf 16845832368) (lf 16711885001) (lf 16711885001)) (node (lf 3260747) (lf 96768029392928) (lf 3260747) (lf 3260747))) (node (node (lf 1187977) (lf 8265060173910305767468) (lf 1187977) (lf 1187977)) (node (lf 864795044787617948) (lf 119852807929940) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 6124985639985762959368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 102260219002891) (lf 891820490170613828) (lf 102260219002891) (lf 102260219002891))) (node (node (lf 2214830107) (lf 7114244148) (lf 2214830107) (lf 2214830107)) (node (lf 1026932878649893058) (lf 1130512367248523272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056439) (lf 1044946173351772168) (lf 2056439) (lf 2056439)) (lf 1117015861950873696)) (node (node (lf 1026915284114751620) (lf 1035927976967716918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1130507970409906202) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 909823891684802580) (lf 3162371) (lf 3162371)) (lf 8412616103305648078876)))) (node (node (node (node (lf 1138821) (lf 1026906484061798428) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 8043699252721969889338) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 138003205521440) (lf 14966972615) (lf 14966972615)) (node (lf 3326221) (lf 127553415413782) (lf 3326221) (lf 3326221))) (node (node (lf 80999653353768227677749252) (lf 1008926169741606952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557179412) (lf 918844282260521032) (lf 3557179412) (lf 3557179412)) (node (lf 696397) (lf 138004682702958) (lf 696397) (lf 696397)) (node (lf 9060384808) (lf 101166882258980) (lf 9060384808) (lf 9060384808))) (node (node (lf 10256777031044682629126) (lf 9150611975841031946284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015844192414) (lf 1117012562409111638) (lf 105015844192414) (lf 105015844192414)) (node (lf 136904835916005) (lf 7453178234893030866952) (lf 136904835916005) (lf 136904835916005)) (node (lf 109960491614280) (lf 909835988728627270) (lf 109960491614280) (lf 109960491614280))) (node (node (lf 4228112411) (lf 7379562420672666271798) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798679) (lf 882782497342226444) (lf 7986798679) (lf 7986798679)) (lf 7379472334386467536924))) (node (node (node (lf 1409359877) (lf 5637570600) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 134705745002532) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 127555698081814) (lf 3277083) (lf 3277083))) (node (node (lf 139275) (lf 1008900880973856812) (lf 139275) (lf 139275)) (node (lf 9076653868811560468630) (lf 8412697192288196706376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 1103500669249847366) (lf 122610177917086) (lf 122610177917086)) (node (lf 94563771711499) (lf 891809494383247398) (lf 94563771711499) (lf 94563771711499))) (node (node (lf 118757323341960) (lf 1008908577555300404) (lf 118757323341960) (lf 118757323341960)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 828755799051681800) (lf 15906676909) (lf 15906676909)) (node (lf 112157300195339) (lf 8191327255104513048646) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 10625756967207516209168) (lf 9150485880549023481910) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638143177) (lf 1130512368053829652) (lf 15638143177) (lf 15638143177)) (node (lf 141303956185273) (lf 891813890684928012) (lf 141303956185273) (lf 141303956185273)) (lf 7527091322972686172188))) (node (node (node (lf 13221666949) (lf 918836583665713192) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 918839882871832640) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106603593) (lf 134701986955306) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277119) (lf 7305676349792728727578) (lf 3277119) (lf 3277119))) (node (node (lf 1302663) (lf 864785692092792876) (lf 1302663) (lf 1302663)) (node (lf 105015911211163) (lf 1117004865827684428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1035953273856082082) (lf 138004683096174) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 100064618512438) (lf 127555161374762) (lf 100064618512438) (lf 100064618512438))) (node (node (lf 102814874558611) (lf 1035937872303685684) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530236715075) (lf 1130493675550572552) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958094) (lf 127555697967112) (lf 1958094) (lf 1958094)) (lf 125353386082390)) (node (node (lf 29139809902627) (lf 100062672371766) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410416439491) (lf 1130512368188047382) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007229) (lf 1044919785877618708) (lf 2007229) (lf 2007229)) (lf 864776895999770652))) (node (node (node (lf 79791760605864921497911300) (lf 918844280247222312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12886352044) (lf 8265123235300205346880) (lf 12886352044) (lf 12886352044)) (node (lf 6376087579) (lf 138001998282822) (lf 6376087579) (lf 6376087579)) (node (lf 3252619) (lf 891803990382395424) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 1008900880974118956) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 136347495612500) (lf 4362592315) (lf 4362592315)) (node (lf 531485236082262086) (lf 7305577260705321746440) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 1008908580172857402) (lf 1071964475265761348) (lf 1008908580172857402) (lf 1008908580172857402))) (node (node (lf 1946329101) (lf 1026943867054456884) (lf 1946329101) (lf 1946329101)) (node (lf 1026932878448541828) (lf 1130522262853320712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056419) (lf 1071984263790706696) (lf 2056419) (lf 2056419)) (lf 1117018061242564708)) (node (node (lf 1368103) (lf 7527136375461634375738) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 1130514567479771162) (lf 15906480269) (lf 15906480269)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1138823) (lf 1116978477548781596) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 9150503897146556252218) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101190349) (lf 1130494776941264932) (lf 15101190349) (lf 15101190349)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 95118293082253) (lf 1026943867054456872) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 1008916274136907848) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1130522266477199422) (lf 1826911) (lf 1826911)) (node (lf 136348502523944) (lf 127555161325604) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 12282224791) (lf 864791188308672564) (lf 12282224791) (lf 12282224791)) (node (lf 106115691421881) (lf 1117018059967332438) (lf 106115691421881) (lf 106115691421881)) (node (lf 1117020816129425608) (lf 882780298318970888) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1026930675263766600) (lf 999917876880851032) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 6375858207) (lf 8265006136212335362102) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 134705744805900) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130743) (lf 792723703766220812) (lf 16712130743) (lf 16712130743)) (lf 8412490002516081475612))) (node (node (node (lf 2483134469) (lf 136347495333928) (lf 2483134469) (lf 2483134469)) (node (lf 3020242956) (lf 9150611983537613340730) (lf 3020242956) (lf 3020242956)) (node (lf 14698569875) (lf 138000521805862) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089))) (node (node (lf 253963) (lf 8043600165833586163756) (lf 253963) (lf 253963)) (node (lf 16711688377) (lf 1008916274808094792) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 138004280164422) (lf 15101321433) (lf 15101321433)) (node (lf 1116987273641295883) (lf 855785095410728998) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 118759605043336) (lf 918839882200645684) (lf 118759605043336) (lf 118759605043336)) (node (lf 13356277955) (lf 1035953265735155812) (lf 13356277955) (lf 13356277955)) (node (lf 7449960551) (lf 882802293115224072) (lf 7449960551) (lf 7449960551)) (lf 123154362794068)) (node (node (lf 2886000675) (lf 918834386655871030) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 138004279754772) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812229816) (lf 7453367388276404027404) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8412535038512355262492))) (node (node (node (lf 188423) (lf 102261695397928) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 105558888316992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882121) (lf 1130511270018580522) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162439) (lf 891809493577941018) (lf 3162439) (lf 3162439))) (node (node (lf 1187857) (lf 9150449846254446313516) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 8486511192379956658252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 55531914428452) (lf 630578716770140168) (lf 55531914428452) (lf 55531914428452)) (node (lf 1035927978913873974) (lf 118759605272664) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 6862900449933387776138) (lf 1117004865827602484) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 134701986676744) (lf 55531042086981) (lf 55531042086981)) (node (lf 974899) (lf 7969849198544423469064) (lf 974899) (lf 974899)) (lf 1008926172627337306)) (node (node (lf 29139809902597) (lf 8486484158687564480566) (lf 29139809902597) (lf 29139809902597)) (node (lf 981896882577490058) (lf 138004279771158) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7919747166) (lf 792723704303091732) (lf 7919747166) (lf 7919747166)) (lf 8412580074508629049372))) (node (node (node (lf 900799099506311300) (lf 1117002666804314152) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 138003608895582) (lf 120410684874907) (lf 120410684874907)) (node (lf 9060384779) (lf 108863462883360) (lf 9060384779) (lf 9060384779))) (node (node (lf 14161191059) (lf 1116987273641623596) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 1117012562409111636) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643239) (lf 675614713043927048) (lf 128108608643239) (lf 128108608643239)) (node (lf 102263910383674) (lf 1071965574777389126) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 103914386137229) (lf 1117018059967332404) (lf 103914386137229) (lf 103914386137229)) (node (lf 56629748359235) (lf 1130534357481406472) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 1044916486805815308) (lf 1859763) (lf 1859763)) (lf 136347495776267)) (node (node (lf 30239724199971) (lf 8265006138411358617658) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 137999715434528) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163)) (lf 1035913683047972892))))))
set_option maxRecDepth 524288 in
private def p27187 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x409e31e90258cee1812811c5c516e63db45b74fe78b8e0204042808717ce30ec0d18fe68bf317e47db50218b8a1004202901f989a3db4625411b80be03247ec811aa03703cc07c901aa03b13d465f501b9f662f9a80cc0db062d405e2e280911eda0f741f68b98a02b063c0ca8be2a027313427a8cb4a02319ec307500f8b8a2f9c5fb84f51eda2fd2806c05101593f5e7eb8644a017105c7f45009831a05b40648099200f186433c860ca00b022c02380aca007171c2a08a40a00317347ffc12303053ff62e68ffb808e01240c34fa588123e927fcc401080a32d27fbc61d01913fd633b86629fe701840318c4a9fe306e411a4fef837e08127d2c08b0b8a3e927f6c33d1fd711441c54fe98b8a12da7f3cf7f1fcb00ac11a4fe38b8a10042028fe198f23db463b4fdf8a560cf423d83d09f3b02347ce4fcd9eda32ea7dbc62b0229325e0398003022931be0258f5a8f37325c6378fcd1f5201a42e685c70b8a0a9418b820f01a6036c0d581a3005e07040c283e1180e2fac5c78c2518b231fc63c816d08f608e43cd4c9780d2325c0e08fb69fbb3f6406445fb8bf603227edc6770c553f663158fd78cee18722fdc5fb0c3d3f562958bd89f9f02140438be89f8f01440f54fb98cf2189a64bcc9700d23ede10782a518dd3ec602f8fb69f3701cc0648f9b0c01325e2e685cb011619bc12e85f10b8a006c0178fb1019e036c0c581ab016202b41f083e302d231640158fb3010e325c5f58c7f18f203e4203847b0a560f3c31b814c9f6317342e485c706260c5c1528334992f171c64b8317054a0aac5e84c97834e2f3a616cc2d16ae0e74618466f8b8e3ec22f8c5cd0b96171c33785f101163ee47ac8c9704ba3ec60e48234992f3d647d18c96808b06f404383f507da32cc66480450676004a7d5c319035d3e8e2e38321054a0c427accfb9187217c47e38c551f46085c5bf8cd700ca011c7ac4fa39f463ee461c8c55037601842f8808b1f8e19bc2e38c87048a31ac04382671f623eac18b8313053a0c8410186450cee3eec30e80dd07f603227d5c66f0be209146358267010e01842e381ab19a63e5c064861d0bf219147cf829d1f553ec662a866f0be2321c1228c6b04ce3ee42bb857b03a6307461c81bb01163f1c2e380e516fe011c7e781a703462f845fe80f91f623eae7d583109f63018414e8fb09fa7191c2fdc5fb0c5a04527e7c0650b8e15ec2bc85770ade0c5c18980dd064210242058f4d05660d4408e8f649f7317c4337824f190d3e8618c829d0621190e0ca81148beb19e432145f18be2034c7e945f19742307407180831f9e31ac7dc8fd301ae06ac0d381a319a62f845fe816d01f2017c7cb8fa11f6a03241338c55041e0a7408a86270c5217c42fa86390c6606c4251814c9fa719bc7e685c71fa53ee63378fcd0b8e3ee47e9cfab06253ee65d0866f183a00ac7d98bfd02da3f3c63585cd0b96098c0e08c5504ce018401780e31f42020c2e280db0356069c1f08cd317c233247cb80f908f63ee27e8c67b0c653f3e5d0866f1f9a30740718fa1010608dc2e385c5048608d461c802b005e00fc7d98bfd02da025c30685f10c623f3c18980db0356069c1f08cd317c2332407c847b02993f3e3378fab1f9b17342e58fcb8b8e09841328fc9811e070c11a4fc78cde171c067831304e6321a7e2c6790cbd3ee60a680c90c6619ec30d466f9f72325a31bc6370cea19ba7e1c63903613ed607c805f1f693e262e685c90b8e3e227e0c5c70626037418c83fb035e03247cd86389f7f171c2e28fbd811a058a5e0cbc102da022c5d04fbb8af615bc033806905663e4a7dcc5c7190e0c8418980cf04e93ede07c80c91f6b186430d861d0be217d42fc86390c6618ac0d8814d0942045a7d9c1a31efd3ec608a82030c5a19d43234faf822a01cc7d6c6270cf218027d5c321192d3ea62e38fa7811e08c27d2c3ed07b93d860488f608bff192406485ff0c413e762e385c51f3907b60f6801b03e93e8e60e8fa18316171c2e2818d031e2ff45f0808d1f393e7e0df82029f3b04040b34f9b8cf218625e0c16902d605b45e08ba11f33013c0564f978b8a100c1ff8f9599823db46644f938b8e035c18b4f919f1a30e27c7c5c7019e0c5a7c6c1c1041d3e2e2c885e09f1303b419a83129f0f172c2bb8567009601342774f85803a3e0e01781ea9f0301347a64f7f8b8e17147bec08d02cd3dee20b84b6839b162c2d441cb839607342c14f7985d63dca0f7c05103dd3dde2ca85e291f3243c24888f89eeb171c16e82df051e08ba7b9c0a1030910d62bb85691e8510ae21580d108693dc60e281c31ed53dbe7b5808f038608ba7b6c09108220d1c1f045c38bce170a170c5c705ca0b827b5c5c705c13da617485da9ecf01ac1c745038cea18b227ec06b08220e4427e85030b053d9606a80d90061071e0e281c70b053d8e0358411071d3d8620983e09ebf106c06e40ff81fe11027aec5e90b853d6e0328f59877601fa7abc5850b853d5603280ed00fd3d4e03283b500fd3d4626085da9e9f2dcc23d8b7887b302441a083d88963102c03583a7067e0e42257c4b101b612ba7a6c06501de3d2e1d9807e9e93019420583ad07210f661f4840907b13d1e20583ad071d3d1617685da9e870bac2ed422d839208b27a0c5390bb53cfe210842901b915162a185450191) (q (ReplayFast.packedGroup 6 0x100c5ec8f6d17ad03060d180d300ba17142e382a1209e302c07280730c02180c33c867b0c32189c30790ad0182099c6388c5d20a6427411a8237172600ac04b90af82d20592856c1a3181603940d28ca1031601742e290ad176203d408b845119363db464e808907fe0322856c1a3181603940d28ca10316036c069805d0b8a171c82680fd17260594041816901920ffc201902d193941be63882a1179d3eae0b48f9d03162f1c5e28fab20dd42ae0c580cf0b9a172c1318bff1f5609d22a5c267037e021c30f86470192082c279854b0ab63e5c66950a98b8e4142853c0f9032a021c16282a1029641dc7ed86348ca719cc3294c258b8e30947e48c58a14b032427984070ab63e5a843c1c3210d428e1f08c788ccf070c130465b8cb6199a850c0e9213a30ec1348c43213f0c8413e509d8116171c1228230a1370fec81090998aae3152803d0070191425e0288249212b070c0f550938c360322848c0e51801423e07b80f517ce3e745e4508d98b20b14638508b811e19ba844c16902da077c5c850878b8e023c1218232a10b0b140a5507f80ba038404b8075204a184283bc0f9022941ce2e381a3062541c62ab8c86a0bf021c1114163811a17342e285c704ea033c0748163206b3dfc07e8188a01b02342e685c50b8e006402a805120f1332e0e68cca9e970bdc18d4ccb854e075c0368ccb145e0af44c24ccb83ae0a9c0368a2f057a0ae42e38a8d059629125d2c26301d209f2517cf9d0af615bc09a903d0561289e60c89d78bba26d62ab8c1c918f0174072818f035e045444acfdb0c792146067827c854f0a9c5f547e38b8a12bc21084b68f5f172483842a78dfa417437e81d70af615bc44a86fd054e28bc5d246ff80d6102c19fc33f071d1bf6078827c8dc72f94370c0e9049e09d2153cbed03ae2f8c3708191202a0a9c5f746e197d61734083818317da075c15c86e11702077c5f280e901160a7437e8bef0dfe0aa45e1866f04ea017c81a8be91f9e08dc3168269037a19d437146ff83ae2fb415c885117ce417c10b812716a51bf65f585cd020e060c5f681d705721b845c081df17ca03a414e82a5054e2f9c5e1827500c206ec81a8237048a18b45f48fcf0cea099c371c65104491b862e387af0fc61f44165c28305ee0b2a0efc08b01d2093c80641d78dfe1bf418085cd1e96075c0c18ba520fe1f0a0ebc1df034a3dfc079808d0b8a171c0b1816910a21bf437f8f4b136a075c18086e1134a064408a86270cf218e40d98303897212ba0efc6fd0dfe0c047ce85cd134a41842e482f1065e41dc66582bf0266275a0ebc30106063e740eb8a270b9217344d2906105e241cc19841d78b8a278437186e11f3a02342e485cd134a418417883310b8e2f1c49781d703be076c463908502c63dfc0c480ab005a03cc12289bf07be2f2c5ec8225078617f632980130ce617f2842cf9d144d420e2ee8be0a103093c13c49b58dfa1bfc18089b4a0ff24bc08489ca936b3d2c37e89a520c20bc42e685c9065e2f8c7ce9077136a2d5283ec019008e41e60c48164936b2e9c15f813313e6305c4e5844708ca303c1d989b4a0ef173437e89a520c21724178832f1e9601b415f813713e6114c835c58b0b55332e5bc85dd20922dfa4ebc5c513c2272c4f989d7094e11646654c4f8b9213145e48c0118a2313c22684bd16353d2e08386ff1e9641944974f4b8dfe0c0437e4a3b8b9a1724096832e945f17342e48125065d289e06d81a517b624e62ee885f8aae2f8237fc5c70b8a28d42458a268dfb41ac49c885f17de17142e386ff022641dc5d88a2f02ce00640b186fd0b9a28ec64f8a27088e32640c4813701ce3d2a51dc5c50b8e322451a90791476128c2578ca0a0f311b483e82c0945f17142e38a2f146941de2e285c7146a03f47bf8a2f834a28bc6504939a0d6171c49c907720a241e283ec5c7057e41ee0e68a44a0f3171c2e68ba503061f440848a26a0ef40f45f6907517d541be2e680cf20de09d283ac5c706420c42517c4a7145d41ce04685c50b8e059c0b185cd0056006407e906f03d541c625e844d093e131458d506f849e0622836c5950b5141ae8358287059541ae823892e912b0ae4158485f97de3e745e948518b8e217c2e685c9112a0bc417b830110e62144834c2b9065d419e7ce8bec912b171444d88950b26129c2f1506585060a5a831c3e11939416e11a8c5c934b0c642e389a520b541862e389a51409417e5f38bef0af615bc2e38bc3056e0a844d28992a0bb0c845f649a586020bdc4d2505b85f6264a82cc593094a178a82bc2830529415664e84011949414e04685c7046141460d183169f3b06847ce504d811a17142e3904ca09f02342e285c7006a00dc5c98bb1209b03f40bc8164a0970a1c18082caa093103c2ab504785060b2a822cbe90a562fda7c4c0cf1f113d3e7a78b52a087106c2ab5041881e037281fd039062d407e20183ff203d40f607e8fb29f33033c0698f98970340f481f8b8102d62e1281fc17302da2e9281ecba717c605c45c350378b8e40da81dc5c7057e0af4188503981b6155a81bc31705720c4a80ad015178606345e25035822a03e407a8ba48aa3018430f864701921544105464b8cf2192a819c1ab096d40c680b803500e540be2e28c631eda3182816c5c507ba405c1f1902b806a0262814c1151795) (ReplayFast.packedGroup 6 0xf165c58fa518c5087e84582f91272068c0c5805d043e317460180e50a12032430e83c50cee000c7db4509a116036c138855718d50f1649c908b1806039486182f90316033c069805d0b8a171c30c861d0cf219dc30686390c5604541e280f30632059462c816904ea403411b8096843f183c17c89390346062c02e821f0006413c08a82691fb9087e30790c305f224e40d1818b01b6035c069805d0b8a171c10f8165005600b407983e1022a18b433a861f0cca0324134826b0422327465284f30a123fb464d460f81c2183a10fc21f144e068c10f90ab02d2430c17c89390316017406486190c3a19e433b86390c5604648418c06a15709a4638421f82d2430c0d1818b01b6017410f860f201a0324134826b0aae3292806c2f91272062c02e86190c3a19e433b86390c56045408c80f5201a420e25281b0a01b2e1c8268ba68c1f050466580db01ca2e1c7d290831829087e0b4908b0282332c0c5805d012603843078237043e08e406486190cf218e485581c1201a07aa307c0e121860be449c81a30316036c06b805d012e41fc308860f073219dc33d862b0c360464064845104d209ac64d8ca50a120e52861d08b05f224e40d281a30316033c069805d0b8a171c6508c1918ca039404382692186032430c861d0cf219dc30686390c560f1408a831901e6000c07a8c7f02ca2eec13a8169209a08dc04b8b9ca187069406d85c52182330c7b68cbb080a155c66950c181b60ff42008cbb19a63346284855a85f30be40d2829d001631448458c650282332c06d80d701a617141078cd1005e03041f08cd30cbf14ac66142f98016068c0c580db01a601742e285c70cbe42446218c011f5e429480f8c3b20a608d411b802b005e05941f08169189a022417c867b0c1e025c5c490ada13a30fa17cc61b0c76032417c81aea03f002c7d781a3188642440a08ccb0316036c02e808704d2032430e86770cc6407c626852b2131429601a8037171241345d4501f80163ebc49c80db01a601742e28f6d07c2312c19b834108a20e141ce8c469f5f171480f465f81b6197c65fc4070aae3e5a32fd08b1272068c65f865f0cc6199433c86770cea183430e862d1f5e3174856826b194a03046514faf997e198c33b861d2116062c02e90a5180603947d78c690112030406490b584e231aa852ccbf0cc619dc30e81411996062c06d805d010e09a406480e51f5e420e29589b49fa7036c069805d00da17146198f6d07c230c419b834108a230b41c24cbf997e3ebe845829d0346062c06d80d701a601742e285c7041e00ac017816507c205a460a8c9d18c6039404382690192186433c863905f606ba65fd08b053a24e40a08ccb01ae017465f852b042a31a427985071fda31827d5c0d71f1932fe14e8cbf12713e4614e80d71f2132fe06b805d042a13cc7f68cbf1982141c66b4cbf8a12030465f4f9f873a0e1a64bc4f3042124e67ce81a517b6068c5e980db1271152e18c827c8183036c280855a801706940d18f9d0316036c02e80c100162f145e98bdb01ca09b4858854b216a032430e86770c8a325c10b8bc7210e2f2c0df820b09e6156c8414c9781a6171c7cf82031fe22f2a2a5cf9d179e002e005854b144f0394603454b801603047ce81a30af615bc0fb82b70282332c0d2818b01b60174513821718e231fc6038c250a9619d4316863f094242f41e24a278182062c7d5826d0411275e06985c71f3e080c7f88c02841301744eb86730c92080c00680051f5d002e06081a50316034c02e85c7144e3eac13682090016275c33986491f3e080c7f88c6493af0174304862f192d08265138fab04da03040c5805d01ca03845c3904d213a2e9c60180f51fa63e7a005ca271f5609b4060818b01b601744eb86750c3e191c10182090016429285fc4071f2d275e5138fab018242fc25089d69faf3f5c10449d781b6275a85fca2701823e740d1857b0ade07dc15b85c510953eae06081a3034a062c069805d0b8a171c8278c0b1942039403986010c0a19e433b86270c7a045408c80f3094a3eaa85ec5c50b8e0bdc4c650bb982a3db460944a18c7e18b40c580d300ba17142e38115023203cc2508fab82ca05a40d84a27819e09f410b8feb034a036c18c8fab144e42ec61a85570bba30e285dc1a5210e319484380db0aae42e62ee8c6aa15f300c8438bfe9fd7033c07280e117fe42045c34a278182050466581a50316036c02e854b0cea18b431f8a27078b062c069805d0b8a171c1e24fab8182050466581a50346062c06d80d300ba17142e38c0b185203948438c5d0a9619d4316863f078b04540d780f3215d03060a08ccb034a068c0c580db01a601742e283c5054203046058ca1042e07ec0fe80e518e230a48438c5d010e155c65284070a56032464e861d1eda0f8433b8c9b066e198c7f543c583463e748378f9d1f562e0c01a81a517b642c40d18bd304da2f14072818b00ba42d4064861b0cf617cc30c86790c72180430681411996033c06985c50b8e01cc0fc83c502ca05a40d78097216f0c645d1c23704e90f167ce8bc501b6034c2e2802d01e603f41f0801317462f641e2817301313eae7ce81a517b642c40d18bd304da2f14072818b00ba42d406486190cf218e4300904d174600dc0398217178e3eac0ef50b5810e020c5e590b3a13a2e0a858c5c507fe))) (q (q (ReplayFast.packedGroup 6 0xbd60fc821f040e00140d58c511f5e406c7f3800b17ce03940c580db00ba41dc463862d02da19d45c4861f213a032461d826b213107e6103821f187e00160d580e50016062c06d80d300ba171400282f50752184c31e863f0cee19d42fb86050c56191430f862700e607ec0fc8beb18fe021407c80c900260ffc19b90a28c4f03940c580db00ba00040018035022e189c0fd8c7f019211441ff901718f1189e07280db01ae017403d8399184a31fc1338fef08a213cc1ca8c768c27062c07281af036a17242e38005053a0c442e682f5066a06ac0058beb18fe05ac25e8baf026231f21d4c2f501ca002c0c5805d185a180430286790cee189c31e81b517d606ac0c580f9022e129463f42f5800a0a740d580e50016062c06d80d700ba41d45f68c93010a03e417a8c27007206ec61686010cf217bc3138013022e0cdc228844d191a32441d4838e85eb002c5f6808501ca062c06d80d300ba421c8448c5b035e3ed4133863f019219d41ff84030c2640b4647400580160bd45f58bed0642001217ac18b01ca017404280f920ee231c313862d02d205b433c8675000a180430f8647185a0bd41908b90985b017410b803900e52e465c881df184d081e10f80e50016062c02e8207185a2fbc63880f920ee231c313816902da19e41818b930c0201d40ef8039185130b66168207022615ec2b782b7043e002c06d8cbf1996155c2a08bfc997f062c072826d0412085c06d805d0b9a17142e4808501f241dc463862d0c5619d433b80050c3e195419880c9060a155c162814705f2150c4f04c2d840e044c00581ad043e062c02e8be7188641dc616862b171219dc32a90ad187609a45d4c2c50609081e089800b035a15ec2b782b7043e039402e820717ce310c6168b89197e05a45d48c430b9a172419890612072150462a4cbf985a2e240058be701ca062c25082c5215a30ea616c00b17ce021410f80e50316034c2e3816d035e128431f82c50cea30ec3098231046e00d404b4ba9810a062c06d909d03be30ec60f8269058a06f4250816b17523e6411b82230aae193462a867b2042424a250c0f9010a24e40a54207801603940c580db01ae01742e685c905422fbc619808501f212840b48185040e06bc198863d0c7e427433b867518ba17dc302862b0c3e099c08b80c9185a01d4009839907020cdc1c78c9a985b033c01c9081185112861508c2c843f171c18c821f053a0c4425082a1040e30b6619830300162fbc07c8085022606b407280db01a601742e28cbf00ea180433c85ef00260cdc1f084af193a12e46164cbf819e034c019803500762e4c19f8c98985b002c5f7808501ca062c02e80750c02181433c86770bde18f400981b1067630b464c4c3381a6171c0dc81bf20b50c0e089800b035a17141cc830319320e8464f84bf095d0c0e0058bef01f2021408981ad01ca062c06d80cf00ba0c0c08b86270cf2183431c8c2d036212e421683e307ea40ac5c94c2d819e034c0b5816d17622e4c027833f87ea02ba181c0db01ae171425784bf193e113c19f8c9a840f002c2e3829d06220a845f780f9022606b4072818b01b6035c02e85c502d20c0c0d8863d0cee18143158207022e0e6425784bf193e113c1d08c9b067e3262181c00b0b8e0a741888113035a171418142078b9a002c0c281690b8e0a7418882a117de044c0d6849f01ca017403a8039040e41ba49cc5c50c6619ec31d86e3860606c2250c3190b8e087c14e831105f6310a10fc31901ca002c0c580cf00ba087c0028be7010a41dc313862d0cf219d4306861f213603243718c1f007230fc6208275214208dc2508b888dc7002c5f38085063203940678c3f03be09d45c482370dc300d425040058016033c002827d17d500160c5800501ca017404290770c4e18b433c86750c02187c3238851171e0bd401a821700e5183e279855a894305b404b42f998d6421c61c400581ca062c067805d05f2021483b86270c5a19e433a86010c3e191c002821704fa0bd60c580db184a06fc13380c904163f8c279855b190d087e18c800b0b9a061410f82f9010a1734005818500ba062c17c90770c4e19e4300862d0cea191c00282170c5619dc31a80f902d20bd40a6814b08f6081c6128c7f043a06ac8464207a13a1b8461a8c210356429c614400581ca062c06d805d041201cc133826f000a00e46128207213a13cc2ad8c6a85f30394005818b05f208241338beb213a2fa217cc00b042e128217ac16901ca002c0c5805d0b8a0bd433a862d0c7e41dc08c81b117ee12e47b684af17ea11445fc42f581ca181c17c82f489431b8c5f542f98b9a002c0c28fa500720be217ac5cd001606140c1805d00da01cc03a821705ea0be661986e118f10bd602780db01a617147b683dd07c20fbc61680ab1f05087e2e6800b030a05a40728113031601745f3808501f241dc316862b0cea19dc30f86350296053410f8fa51899087e042818b0af615bc23d8c5103560adc62189a505ea0f24064400b8316036c06985c50af615bc2e38f9d03460694005893905f2087c15b90911886314460090a5203e30ec8298235046e00ac017816507c205a462680890c1e42f461f84a1213a19d45c48613012d183e8529091035e231c31f908f0cea2ea4309904d012e2e2210fc0db2116430c2848cbf043d142604380830112) (ReplayFast.packedGroup 6 0x191c06446498c42002c002908b1f9e062c06b805d04d203243238bf1172a00d48048c0e8c8f187433b8663066e00bc02e839d192e0e1a310d03906f60014845800b03161014201854517fa31ac2f88cd31f4a32940d48ba1058a30745f0816d0941183e3138c188c0b3e8c5e840c1800a1814638879b0182320a302c0db0c1e3f8c83843cb8a561812008c269058a003c0088151079608a2307c00b000a422c7e78c5904d2062c02e80c91906187433b862b00162fac002908b18b20b140c5805d0b9a172c0608c87180e177463f81a9179e03e408a84a1053a05a40b5816d175e2e3c7d5825d1f3118267b68cc28c0b11e451a455b800a422c62e800b1f9e036c069805d0b8a00e40de8013044a0cdc29590628a8b3fe466083fd19910e4665081a917a501be30c80c8800b036c2ab8005034e01bc101c20304de09c4621420398aa09b4652406f8a8a00140d382030016062c069805d0b8e01bc62a8bfd183a32946698f97010a032430c86790c020e446358235038630b461c439180162ff4042818b00ba3e5c064861b0cf6193431980db019e034c2e282c5037e088c11b8bc10296053c001847b19920f741f190091f4a2e82037c545000a069c101800b0b8a01bc6288ca117f20e4463282c50ab6100420285ff9f9a330a2adc39118ca06fc0058bf9010a062c06d80d300ba1714064861b0c3a19ec33b864d0cc608a42958cc31eda0f8465d8337068213d47cf8cac8723002c5fc80850316036c06b80d300ba17142e38235005e06e40e183e1186a330c10b803908020bd406484f309ea186465d8679072101be2a280050ab601bc2ff8c3f0c12181410b8c248c1306ec6124605880e062c02e8085034e0bd427a85dd09e6036c06b80d30b8e326c62e8235005e0e5a2ffc00b17d501be2ad800b00de2faa2adc4070a8a002c0c580db01a601742e2855b19962f9c2ff8fcf17d24114064852b1eda0f8430e900f17ea0cdc1a0867717e2198c7cf45ff8016062c06d80d701a601742e38235213a421c01781b9170a2f940418035042e032417a861909e613d433c8bf5072318041c8455b880e15140c5805d010a032430c86790c0201bc2ad8c01185a42ba2adc4070a8a062c02e8085019201bc30c86790c1a00140d385dd010a034c2e38c5d0462427411b86e1172505be2ee8c5c80df101c2a2818b00ba0214064861d0cee1914331861b0cf619ac31986190cf2183400281a701b6034c2e2816f1eda0f741f083e3066e0d047d2855b0bfe01bc5cc816d205917fe0428c47171200ec0b6809880df021402e84f51fde0e1c037839d20122e522adc05d1802304c60784f51f3d05be04284070316087c2ee8c9d08f614ac0b7421f8b8a171c10f8c0a8aa314ac51a4545800a069c101800b0b8a171c07280e117c6302c60c8c1d180e2e1c84e8fa51806087e60a82c50a5611ec51a400584060014005818b01a601742e38bc317922f6c04285452162087c5e58235005e070c5e3821720722f84137855105ea03848598bce8aa3036c06b84f309ea0e5c5eb42f58bfe081210fc00501b6217c0028bc904ce080c5ed90b100162f0c042818b00ba087c5ec847b0a562f1407280c90c3619ec319866b02df0f44007816f0299087e0058bc3010a062c06d80d300ba17147b683e117ae0cdc1a084f517aa0e741c386630cee187406480e51789080e002800b0af615bc2e381ab03520adc5e98bc31792080c10b8bcf178e421c5e582c520722f8410f81fd0a92264a10fc00503522f241018bcf2072002c5e181ab17a6085c5e3908717960b142a2808504da2f14072818b00ba087c5f085c50aee15bc2e382291482193428a867b1eda186c5ec84010191087e0d48005207215045f04203800a06a45e481ab17a62f142bd856f056e036c10f89a5040e217c2a2800b1786021413680e50316036c02e82030c9219cc310860901920f24202903117b1080e13682fb0405087e00281a9179215140058bc3010a06ac5e9826d178a03940c580db00ba171417a820509e6156c5e78be109ea2f5c7b68bd90802032430c861b0cf219ec306864d043e2f2c162852b0451151606985c7037206fc11a8bca85eb017400281a903562f4c0058bc3178a0394042857b0ade0adc0c580db0b9a172432486730c420bd419890610a8a217a17ac1a9000a2f14072800b178602145e481ab17a609b40c5805d0c9219cc31080c90c8a19dc327861501b6087c5e581bf058a08a42a6885e843f002c0d48bc3010a2f1407280d30b8e08c484e82370dc22e0a002c18b00ba001410f82f50c8e09b415085510c1e26d4070860513ae2e1c322909d0cee300c32a8ba8936b062c150826d0aa2183c04280db00ba275c32486730c4203244da88418b8a100420290ba8c0b183c17885cd0b920cc4302460f80162f8a2a8c00b17c6085c150826d0316036c02e8085180e3fac85781bf058a0c1432a86570cee19d432285510416183c60e4647800a191c60546518a563172323c005019e302484f8c068c4f06ac60542f58632001406782f487230e441cc80768c270bdc4204605810a0a84136818b019e017483b862d0cea191c32889d7042e301c8578275037e0b141d4c23704450bd613e8c06843f0014600420785f642f20fcc5c50b8e267418089fc800b087c103800503f20bd414e90751881)) (q (ReplayFast.packedGroup 6 0x5a432b800d0cbe326c6058f6d02d605b464e8bb1172614ac02783cf07c602ba32fc5c50b8e0b141138a351eda19762ee865e801b30746528bc1058a08dc0a8800d0445195e62e8623a1723192310c6230191152e5ed847b17b1052e669847b0751050e03b80050316036c2e28143035606a42478269029618843028f6d19a2415416286550942152a32acbe108022f62302c1a9035601dc005800521163f3c0c58c1312721812310d08b18c233441b042698c4209a41358c9b19a23292310d08b18ba318466886548297123c0a181a9035601dc005800521163f3c0c580db00ba1714064861b0cf618cc32686051eda334417986210296003407c82291faa2f82310c143091e0bcc30c86790c7206ac0c585c5058a1b8c60542f38c3a19dc31586190cf218e40d58005211631741798c028c0b2f5c6308c9b01f242122a5c8411839141e33b85f686c340bc2008c6a867f19545d5422782d2304c0b5816d176e2e640ef8f9906c230c20a2c00b000a422c7e7818b00ba032430e86770c5601dc06b8c61179641dc14e82150a0e31a20a1c077001600148458fcf031601742e381430c9218140d686210be209ac06486190c3a19e433b86390c5605141138bdb17223062113c145000a422c03b8143001618140d686210be209ac3248fcf0316171423d82271eda30547d88bd8844f01dc005800521163f3c0c58c131f622f5a0a2c00b000a422c7e780770c92062c02e81430c0a06b431085f104d6032430d867b0c9a17140b48147028a089c65d4145828e05a4005800521163f3c06080770c92062c02e81430c0a06b431085f104d6032430e86770c56198c30d867b0c9a171423d81451eda30545ec816b02da2ee45cd81df1f3208dc2a54145828a062c5eb84a7067d18860608005001606b47d1807701b633446464605800a01dc324908b0286002c7e7818b00ba17140d38149058a09a406486210c3619ec319864d2072052c00682290c0a32ec6698f6d0cbd181603b86048c93036c2e28557217e32ec86086088c4305a4002908b00ee050c0d3814904d20b140058fcf031601742e280c90c3619ec32690390c4232ec669822798323db40b5816d19862eec5ce852b1f3208dc11346218292181623d85dd075317147ca41498b8a326c6508f6d08f632720a1d02f08f6319203bc00b000a422c7e7818b00ba40e4310807717fa2fa41d4826b019101de03b9039000a422c2e285c70286052451a860503563174652865d0c8f14ac64e46058b8a050c2e38149146a1b8481c800b035a156e2a085f08293050c3708077031605242ad81ab0c4e12845e9455b8dc2188481c800b000a422c7e7818b00ba06b42f8855b019209ac5d480f91795156e32381498dc2188481c81450ab606ac5d486488287050c37080770c4240e4005800521163f3c0c5805d029218140648baf0b8a06b432b85f08c0b1b8403b80c1001600148458fcf0316186c33d8633029a03e43028bd28293050c37080770c4240e4005800521163f3c0c5805d02922e540648ba9175f06ac5d5cc5d04d632925d4c0052116002c0c580db01a601742e281ad0be209ac5e58c6508a211ec19f8c630c5a0f8433a8337068219941c2839d18bd2e5603b818b0b8a186433c86390c8e1b8c31346478c3a19dc31586190cf218e437080c1000a002c0c5805d0b8e06b47d18c090c8e2e460d78fa120ed191e3708621000a036c06b80d30b8a2f6c23d8bd907c2191c1a08bd48dc301dc3109039001600148458fcf0316017408981a707223174652826b0192186c33d866b0cba3f7c64e465d801600148458fcf0c42062c02e80772072329462e826b0192036c06b80d30b8a0f8432383411931050e0a381430ab606ac81c855b0be2069c002908b0b8a192432bc26b17963194228854f162919262ad81a7018200147d186210016422c7e7818b00ba032430e86770c562f4419f84511925156e0b480770c4240e4060800b000a422c7e7818b00ba31746528c0b04d605ac0b680c917622e4c30d81df1f3219ec61482370be619342ad454b801600148458fcf0446089c0de8c39186a14ac7e943a98c4240e4002800b01b6035c06985c513ae0f84323834117e10d860de83a8867f017408b4077801600148458fcf0c42062c02e90390caa032430e86770c56186433c86390c92275c2a58c6b18c6300c370807705e607662ee8c6480ef0cf430d867b0cd617cc30c86790cba180431080c1001600148458fcf019e034c02e816902d6077c5d58c21009e00e419f80af18be0f8c1ce83cd06c201dc0a281d90025152e81c864913ae002c002908b1f9e18840c5805d0caa032430d867b0c9a0b142a58223046e2e422a5d0390c92275c162800b000a422c7e786210316017432a80c90c3e19d432b80c1019e035c0dc908b0caa083c14e854b06092e460608b83819e09e24fec05d0192187c33a86570c3a19dc331861b0cf619341ce8339070e13cc108821503720a7411190b70609275e002908b001626d6665885fa08a2ff21e8c52b07a10cfe06780d3067d0bce005800521162fa40c5805d05e51b86002908b1806002c5f4818b00ba2e2c0b685dd18ca0bce0d48bcb20ee128417981ae8cab09a485a46498c4240e4005800521163f3c0c580db01ae034c02e85c507ba0f841f48fa507c619246358c5f04e2) (ReplayFast.packedGroup 6 0x422c1c78085000a0174207833f0192186c33d866b029e054662e82f306c20f4464e414f810a0174064861b0cf619ac31980d1001a01a41c785c503320b144fe8151029e1774659800f07b22f041144197832e285a322d08b071e00142e284b70aa317142e38cbb18ca334c7b682c50aa2330a304c61b0cf619ac006908b000a171425b83cf871e02146698c65079e0f4466143dda0ee2f5a1e8c33d07a10be62e282f887532c9c2528b14871317142e38a31094a28aa17ccb150a920e220ccc5dd05f102560cb819919410036002800d012a0fec2ab85f1217e10041b085452016330a04ac00d0b8e001418983211f760e3c2e28095075203c41b0855701ba31342f8808f0ece14ac61d43a9801a0e3c04a85570be2171c002831306423eec2e283a9191a3db40788c8f01ba023c3b3852b18b50ea604a800d0b8e001418983211f760e3c2e285770ade0dec2ab85f10a2a13d43b0818d81e2037204ac18d081a02520c6c00d0b8e00141898321031a102c646426f800a171c189832118110636207800d0be2171c002831306423104002800d0b8e0c5c14e831306420c64042805d04de13d4064818d0c32085c33c8c09184e18e484481ae831b3f5c06440958332063460c400d801a03c41c780050b8a02542ab82f30446326c0358f6d044f327406e85c5011e19443b3422385e6310c2e285770ade0dec5ca4095801a310c1c785c50aee15bc205840f1732326a006c0050b8a00341fd84b7012902ce2e283fb000a12cc1c781410b9a151404883dd1f4a0f6425f8423030a32a41138cb907421fb204ac5c5002242fc6698405080218245d4401187f6155a006c6470c8a155c5d58197010a01743228557040603241c785c50b8e00341bd8f6d00220254162865d1469025603580050bba31940788bb68023065c042805d0192186c33d866b0c9a18cc1c785c50b8e0be41d480f1058a06fc00883cd0dea053c11183e3012a05a411b80b317410036101838f0b8a15dc2b7851517522e4430d867b0c9a18cc0cb838f010a0be407882c5001a053a322c40f040619142058ba88c8b15dc2b7837b0a2a2eac0cb808500ba032430e86770c8a03541c785c50b8e2f0c27a8a33058a0c042ee8c651fe2082a5e1c197010a0174064861b0cf619ac3268633071e334c17c840904520b14008814f1783126c1e64bbb8cc22ee633d866a976f023c06e4bb181220f725d7c5dd19852eae62885dd18a92ea665d85dd1981050e0488142971330ec84e8b8897330bcc5cac515172313d42a08b2e970f2e4c84e8c5c943b03247ec8116942f05042e3818d202a302c155831693af171449cc09107c121062a390028dc730544638bd88dc30a84337c52b1325197e03480dc8cab300c84e8b868c93192425b4477832e021423b4649882e106c660438f8c8e0e3a17ac05d09ea085c17a4647800a18d62e28605881a12da17cc6190cf21804635808f0cde315461682f884130a8410445fd84da30fa250c41b096d11de07c82a1023505160a28c7e871f11dc1c783cf98fe00141b043c398a2334c2bb856f0b8e32ec28a83c189ea29021c7c47708f2330a0a2c0050b8e051418943618122171420480f10287050c1f043038a82151c801814710350bce2f88ca484d300d404d42298bba332210fc0d104f905161908c92808b171c0478235004617342e585c7011e08c411a80dd038601120a1c02501b9030620a8556808b03ac132400b8b8e023c11a802f0b8a10541f0400581b6002c02280e1000a2e147d2855713ad02ee669845117c101de2e28ca117a632945c984511f4a191c58a4005808a03940028c0700ee3e8c6044077808a03940708b871f4a3054002908b180640e460e852b0b8a171c6058077058a0cec51a8c0f07860fd450e4077808a03940708b871f4a3054002908b180640e460e852b180e02ec0058fcf1816087c1628c1903522f1407c807717fe07041278fc680ef017401c81bd0bfa08a2022c0050016036c2e28077008a2fd47b68cd113ad01160a18077001600148458fcf0316036c02e85c50b8e0e3c0d581a904d240e402286051eda03040a286330cf6186c064865520aa0b1451a84a10a9a30720a2c14d029e03e41628bd28183036c0028077035609a4005908b1f9e062c02e836105e60322022d039071e06a40d5814300ee002c002908b1f9e062c06d805d0b8a171c0a280c1044e3db432a905501f20b1451a81510a9a18d460e83a90cee05b41e085f70c562e8483b8a17008a3e42113cc130a8a05b480b40c182d2051481c80db000a01dc1c781ab04d206a40a180c10016422c7e7818b019e01742e280c90c32186c33c867b0c0218cc326866b001a089c7b683cf01f205441628c0b193a0c0c1e8800700e90f3e5e98bd900220f42113cc9b058a089a0a2d03901b6001403b838f035609a40d4908b06c205121c7c00521160e3c81c80db00ee09a42f8826b01823e8c62d438fa072001406080770c92050c005908b1f9e062c02e80c9079e3e8c2f886e10cbe17147b6800b000a422c7e7818b00ba032430d867b0cd6186433c860102860e3c1e88c8e871f036c06b805d066e001c1c7839900e91b8603b8c8c8cbf00148458c5a879f186c33d866b0c9a18cc7e7818b0b8a0f3c0a7814d001e195c1628c9b194a3db41e88c9c879f062c06780d30b8a)))) (q (q (ReplayFast.packedGroup 6 0x171425b8656802331ac0b7840d18c9003623d8c92800b171c002807100220034189831706320a74155811b028a40540598413033d051608d800d07b201c208dc00d028a01c2006c071000a17142e3800d012207e40b3802d07c2104c189831706320a74059400d800a17142e381f9011a059c015823503f2046c0068ccb044e01c400285c50b8e0c4c18b8319053a1284059c5c50b8e0234002816701e63efc0b48f9d002202cc463819d183102ce5e2819317b5004603880b306c200440a783d981821e6a0a7c07101660d8400880050b8e0c5c155829d06260c6484580910b8a0f747df816707b2067c0b480f3082a053c13585f086c300141b08a26816701c40598145800a171c18b82a52116171c0a2800500e20c5c0368a2e828b41240a243d98b8a171c046800502ce03cc0158fbf02d201c418b82ab053a0c4c18c908b00d201740cf814f01a20fec0438fc101920f645e243dd80e202cc00285c7062e0a940068bec816701c42bd856f002202cc7ce8a27035f41cc8548321056502ce072800d17c5004603880050b8a15ec2b785c700220c4c18b8319053a06bc0468f9d1f7e059c1598169005603cc19082350166053a0d7c5c700e20014189800d20ba2faa008c1af00e2003466580110a8617c2008c011035f07e42e285c7011a00140b380f300563efc0b48f9d00e201741898317046a0c6414e814f010e032430c861d0cf219dc31c862b035e04545e241f983f2046e038800d000a15ec2b785c706260c5c1909067056501c6038811a87b301742a6438f896e330a17ac3d9187d0b1e1ee8be0844f31e462c852b190d07e60068bea80e3003466580050b8a171c824807117de0bcc0468167005a07e42958c9d08120f820fcc1f900e301c400285c5096e41240388005071e067e2e685c50b8e0b1a0a2c00d136901c603880d92092422c0a28f9d0b8a171c06a800502ce00ac0798fbf02d2083c14e836101a20034665827d0632053c0cf852b0dc5067e5f088c71839053e5e588c7180505160068ccb000a2ff41b0904480e3003420680d5199600142e285c700e2053c0cf8167005608d40a2852b06c2102c65a419f88162fd2038c00506c2003403890490406035466580050b8a171c17a8f9d02ce00ac0798235033e0394311822718390bd61fd80d5001a332c2e38bfd17ce2fdc8228089210e427411a8be5170a06e407082f48a9b083c30e829d0bf1067e1fd800d199601740cf80870192187433b862b0a9a14ac62683d917b1153602e8be107b231520cfc3fb01aa01740cf8c3b1796022415080c91fb240a21eec52b17950f661508114879f31ac27a8c3a871f00345fe85dd17f10b1e0468fbf02ce008407e80dd01d20622137cfc50c0107e600680050b8a171c5f78c5d033302340cc419f801a00142e285c717ee318c0cccfe502cd01c60cd819f17b63e745fc400d801a03946038071001a03941374071801a0394603800d00e203946054071800a0e3c00681f906c2066406f85c50b8e0b1451a86f50cbe103432e8005071e003482480df03f2171c2e286f50cbe1034669885b001a0e3c2e285c700e2283c210838883f306641c7800d01c241242e281f917260bcc7d28c9d0a56081c44d819920920bcc1c7800d01c22e4c7d28c9d0a5617140388ab90756328a103cc4305e617142bb856f0a2a326c27a8b2e83f306641c7800d01ca17142e382c5146a07e47b68207044f14ac60a42078b8a07e42e3838f03320b1442d838f001a41242e285c700e2283c1d58cd683f3171c2e2838f03320b1482485770ade145451990490b8a0e3c2e38a350a9200340728c1c833300340728c07001a03840728654832f081c0fc41518b8a17fa022c3e3085d0036006838f000a17142e381972092321c3cd8c3f033231dc0a8840b008a31642958a3511360b1c10b829512e506663cd8c3f190e17342e285770ade172c2e3837b09ea14545978a331132085c612821d0a56088463c89091f4a09820cbc00d02374124323811a831b0b14150898c82a317147f0411b98e2321c2ee8c7e8167099c61f400d871e00142e2800d00d2422c08d83fb02a2155c05982f301e203742a68766816742fc1c780050aa2402c059415187f60dec1b085570a89046e0068005032e00348458069071e050400285cd0b8a171c08d815106260c5c18c829d055606342ab85f1033203c41b080dd01161d9c0c2852b0d1230540b68b9a833300146018bcb01e203e406e88c7011605b45c5418d810a01740a2814f04d6032430e86770c56102c1ee4151823600348458069071e00140a88557044e19140c68198844f0bcc0788361044d06362e285c7031906660b78c6a82a31034207814f02a217742a841518816326a0a7c40f081633020a2c40b18c1046e1c780050b8a171c0a78317053a06642ab85f102a2046c25b81448333053c00285c7062e0a741c7840f0be2054408d840d028905460a7800d000a171c18b82ab21160e3c042805d17960d841358bd901920f445dc861a823702142e280f908a22c542a7811a829f0034845838f010a001402e814f0aae0cfc064861b0cf619ac0a88609010a0174006908b029e155c19f80c900d20e3c00285c50b8e06640c6c2c50dea06320a7c00d2116021402e814f081e0cfc064861b0cf619ac207800d211610341e7414f801a) (q (ReplayFast.packedGroup 6 0x17142e38c07171e31fc0b6847b0f9902ce2e6857b0ade1724157832d032d026e7ff900480e300145b040118b8e0044069818b01362fbc5fb8be701120184136903904522ff4843909d046208d42008be5170a08dc00d803f016601c40718be2816700145a983e71e9a2fc204dc01101a600142e380b301362d9c0a28c5d017608d20a2c09b028a415417982030022310c6198c9d000a2d9c059818b019e035c2958147035a189c1d6815100c200145b380851726038c064861b0cf6193403f8225009608e46144147819e06a40a4409b8166004406980050af615bc2e3814501362dcc6268147056e2f64150814f18c608d41118cc6829f33242e382c50a82264a0a3c09b000a07e45b9409b828a080c059801101a617342bd85770ade171c0a382b70136421c84e8235030a00bc0a78085000a17145ad8b5116fe2d545ab8b4900c20a84200803f02da038c3e19009078e1eea04dc0110af615bc0a382b7028a02cc06780d701360eb40a8857b0ade0adc04d85cd0b8e06140cf82c5037214ac4d287d1140a28ec5c041b98b8e315460e8ba117c20a840b687b2833f171461d8b8b1796300c150816d08f21eea0a7c2230a1a3d220a3c0110352051406785cd0b920764093832f04f9051681c8010823717142e38993131a0f1c4c440b3810a00440c580db1fe6155c2a282030166327462182f3193630cc19e84f502362f4c07c81450a5631745c39087185200fc00985f30cf6186c33080c91fda038c30741458ade310c06d855705e6326c27a800516ce15dc28a85cd0b8e081c52081471036322409681828237310c06d855705e6326c27a856f0aee14542e685c502260e44605847b040e14ac62e8b87213a05b40c28808816715bc00880db0aae15dc28a857b033e004406d85570ade15dc28a8ff3010a033c06b80d30b9a15ec2e382ab056e0d84059821d210e42741188235030a08dc0dc81450236312c5e48c011712307c19e80f902da00fc0718013029e025a08dc00505422d4408d8bde828b00140a28b5b0236314a0a2c37b028a046c80e437b8b8a171c4c889df028e1f020a2c00516de2d245aa84f502da1f02059c56f0aee145404d80b30236051462943618ade15dc28a800516fe046c66b42ab8ade004406d85570b9a15ec2e481a903b2049c157832f001a065a0cfcc4d1992404c0cf82b717b20a842a089ee833f06a45d7414b858a0f2a0a2c2a1033e0b145e540b38b8e052c162866e813700145ae82c502890046008808f0b8e08d4011800501362d4c07680dd20922ff45f785dd081a2fe204dc5c70022023c11a800501662d9c04d80bb8446328a04dc011043a02cc5c39087185200fc62180612092415464e80850406171c04782350372326c19e809b17a603e40ca80130be619ec30d80c901c6302a04dc00501362d9a059c5c70022023c11a8023017602ca111c0ed0046006c0b7c3af00fd02ee078840b01b9026e008808f0b8e026c11a40b38b8e0044047823500460b1c824816f0b8e00440478235004641241b080ed0ade15dc28a811b055615ec15b801b0176088c03f8f3f060202ca05dc56f0aee145462985c508f2277c4e7901d017633021b0c2c703b10aae2e38011011e08d401182ab058f03c420680dc855741242e38011011e08d404d81d9800a2dfc0c6c5dd16f1053e2838610813700ac011857b0ade049c157812080e3401c04d4011800a171400890490452063403881d916ce327417980ed0a56053c25b8149800a2d9c1bd806b0b8a05241d6807f0092011c7fe8b81101507662e281d9199217747bd8cc283b30b141bd857b0ade0adc2e285c703b20aac1b08a35058e14ac1508c5486c30dec0ec85c5096e088a155c57b0ade0adc1628145029f01ac20b814e844711ec2a582a118a1076616285c50b8e26344c9847b0a5619246694071831a4124114856f000a15dc2e3851500e22d9c64e8c4319360bcc03280ed09ea14ac1038a4108f6051c650881b1ffa1f8c03f40718ade41242bb8515031a08a42bd8011056e171c1628071189a2f64664901305422642038c18d209208a4008863500e1067e2e382a117ae2f8416383c0828b00142e38b5b16a21b845bf407180e201940a2418da09208a42bd856f00220adc2e28c5d18c630ec5e58c6b0542052c7bd81d882a3011c03f414b8b8a15dc2b78c610a2a0f3c23c89de816717142e3898d071231441508bda80e315ec2b782b7000a17142e38b5b16a22d9c7a7818c802300448248229033e088c805837b00e217140a58c9d18160524179852b075a4004059880b02da2e4a0a5d00b06f608a40a582ab0bba0542155c2c50b8a171c1e5414b858a402c1bd85c50b8e30740a583ad200202cc3e6816d1741088e2b785770a2a01c42e685c7055632746218c9b05e6088c27a852b1482051c7ff881a855717141558cc90bba0e3a155c0670b8a12dc0a2c2c5028a14ac2ee83c2828b15bc2bb851501da334c08d81448453217c15341f9824e323a0cfd04900ce0044038840d029f102c06885770ade145408d814f193a05be1148cc2829f053c6508cd3058a14ac1e1414f88f60514103852b05e505162ee8cd682370eec2918f8700fd01c600285c50aee15bc2e38b5b16ce2dcc5bf82c50a5628d47a7900b0a2a0f045b74011a092004403840b3808e03b4033807e80e3) (ReplayFast.packedGroup 6 0x3262738372817701ac1cb409b8ce6196203bc3330ba60caa006c0110af615bc0068f9d035d003600880890b9a171c04d83171f1e3e4c06980db0316069c0d5800d210e42747d4814b030a08dc00d85570be201dc06480bb02920a9a05dc0110136171c18b80db0aae156a03bc00500ee2d42006c09b0236003405d801120ea171c18b81a70b8a27840a2804703563e4c7c7807f113604740648b2f03fa0ee462740c98aee15bc286816f0a2902ee08d82a70022171c04d80c8801b046c15380110b8e026c18b81ab20ea17342e285c9030a02ec006880b170203cc09784c50751003600885c7062e06ac00640bb800a3d3c05d411d8022171c81f411b8136004483a85c7062e036c62d852b0aae3d62079cc1902da2e72064c317035641d4006409b802217342b3857b0ade17240648fbb0566069c07980ed0136023c84e814b030a006c091807f170204a42df87e3023600345f6411b8b8a0734406409b81e600442b7857b01920acc0d385770136046c08e900b208614540b185f082931714181814882c70a9c2e681850b8a048c5c08303101505262a38b2e823b0a9c2e681850b8a048c5c0800d1015026e07680110ade15ec1598fbb0b9a026c00881a701da022c06e80470b9a15ec2bb8579049e048c03f81d30306047401880af071a0d8c1a8411b8022032462d852b20923d62079c145019300442e3832110a20c4a05dc00516aa0a9c2e685c5030a2d240b6880a80ef00145a98b551e9e2d5c5a480f9007e05b40718097029a183433c8630802302ec64780bb1912004403b80bb028a03cc0a48065028215ec2b78f9d0562075c2e485cd065a02342e285cb0b8e046c84581671efe059406781a5041e070412e80b1031204bc06481631811059e032802b041d03ce008814900ca02ec7ce80f3019e01fc0b3904d077204e20b3c5cb1e9a0fe2079c0110292019405d8f9d011a17342e285c71f7e059c07e81890272039c1dc807e817701dc638807718f201dc05d80690b921734198801100e2052409681330192017c0cd80f3019e069403f8399031a058c5d38c17183203d4226819e82c717242628162831b0ffc86041638b8e31f463f844d097a29b417b8a2c81e7004403b85cd00e203240cd805f029201a404685c50b8e3efc0b3818901e6039c03f8399031a058c0cb819f822e18b433a86651e9a0eb46078c1306760e120cbcc17089a1f8c60c418d80d20fec06e416380ee01c40648069002205242e68fbf0312039c03f808d00ee422c63e8163044e1ebc3f18c7e82c701a482040c980ee058c00840bb80ee31c403b8c7900223e742bd856f056e17242e680770662065c2fe814103ae02ec04483c902c6066c0cf80cf01be0634064419f802201dc7ce857b0ade0adc2e485cd066201c4099814900ca159c03f83bb0b760b020c6cf9d017602342e285c702ce03cc0cd861d0cee18ac17a41639f3a2f3a059c0f5022901de03b908b00d200447ce85cd0af615bc2e485cb01660cbc15881631f1a2e92059c07700d200440a085770ade06340eb820f042a006c015802f1efe033c059807f1e8e41241dd850a816701dc845800516e62d74059852b16fd06360788151857209f20a7c08d034a0b1a059c0b30129052e2e38234828b00145b24077802201dc64e800516ce02342e685c50b8e051484e8235005605940c4812d191105160a08f9d0af615bc15b81d718ba14ac82482f28237046c0cb407780223e742bd856f056e41242e685c9028a0cbc03b80ed04f905260248148828b01dc07680650ace15bc2e4812d0266052403f83bb0b7605141604149811a17342e285c720f9051603b82bf029205040eb81450a82335a0a2c3bb028a3e1c294414980ee04b407685670aee172c0258c6f1e9a13a404685cd0b8a171c0f881f50056093c83c414581da019403f85670aee15bc2e5816f076a1454277852082370f1c5e8811b0542310208dc11b133102ee02f8061179101de0a081d7011a00142e38b7320922dfc2958b5d046a00ac7bf81a50319004603b8011211608a45fd80b38a02154a03bc07718e201dc63c8077002201a403880ef028a0b1405d814f002201dc03880b3028a0b1405d82c501de01a42bb856f00fe0eec2858841190d05168458c58817717142e585c70092011c7fe804d17020fe43e687d1078e1f22059c01100ee422c034855701aa036c20d8151017501de008800500ee05140598b66828b01dc0088005028a02cc5b9414580ee0044059908b000a17142e38b7f02962d7203bd04300ed02560028b7c80ef00448458fcf00d200142e28095028a2d9c64e8c5d1816328407683ff08f64124179833f0a561d8c0a48c9b07a219b433586770cf6198c30d80c901c62e4c03b804700fe04a41cc8c9f08960be20a2c01120920764059c0ed04fa03b484585cd0b92172c19780b3028a098c13c414581da01a42bb856f008e01fc15c83bb075a142c10a40b380d20ae47c64011816600445f540b381660044638411b85ee046a059c01118f202cc0088145035215ec2b782b70b9217341988479032d02ce0088c79002217242e68331000a17145b080b30c0a31fa059c57b0ade02ca0a8c00516c2039c820414f875a01fa0a3c61f019105162e485cd00220cc4038857b0ade31fc059c47b0166065c09382b6817717340c28c59058a))) (q (q (ReplayFast.packedGroup 6 0x1bf47144b15857e28d214fca35057e0a7c227806b145f1bf477d429f946a035c58a829f057e0af418a8a2f0db10a7e51a82bf00ce28d406b8707053e0af418a86d905f638ea14fca35162a0af434c86d90d8e085c14f8294962b035c03482bf057a1c1c18a86d905f63b1a520c51d03e128d65168a3300ce01ac0348f1f1e3638d4761844f146a16742cf8a3b8eb21b640fe8698946b08942f486fd1dc128ce06c80d7096928be03380651a160a846b04a2d88de2632515c0d900d601a42ce85570a2517762e385dc944f085c6b14a1d85f63dda0f9c015004614d429c81f28c730bb431c4a1782b6060a507c0cd04f92816171833093fb085c74b49ef8eaa124439c46db8db6124436b49cf80d601a42668510936b01ac0328d51042e3a924d2c06b1db9264e00a802303e1263606c8989819a10ca33dc5d70cf5242600d820e918f0b9416e489b870e031c1024899815a217e17385da90b70d3c2c1420b84ce082a420c0e700fd189e0bd86268c7f0b8c31f481b80ce019409b480b8b8e0b8c2ed48098bd63da21ecc3d907791fb61ae87e38992136a3e8c2990abe16a23e6c5530be11f262ec81850306013c0584767899a1d9a30ec32b0556016430e47c3899214b23d7c53f099614b23cdc2ed0a7202ac130436b86ca0dac01847798bd208a23b3c51905551d8e048808d05bd1d8623682248e63161c29b85da8deb076c371c28105291b8606a80d30122023425a82de8ceb0bac33a4689802e009c0f5467b8a9e098a166c221059919e626484dc8cef005c01381f0837306e419a4675811602340c24673819609e2338c1c9042119be02980b0839f073c0e885828cd7160c0e88f6a8cd3070410846658c3e0bb4057436180c206ec1b0465781f2195a331c04f01d20914058466183460b5c0af465f838608ca26fc4c909bd197632e870d06ba1cc232ec35f06b21c7a1efc04307bd040e0818f7c8cb30d8c301465780be287232ac1bd0472417a328c4d30b42160a326c0d10aad02d611885350a6e02d2324c1a102020482323c18f1fba0462322c52f0c870bc410e82068c8303a4058463f860e0a2410346398156062231ac4c508d610ba163c2c7066918ce2a385de867f11b419f4631898e1372316c46d098918ae2f485da8c4f03f40af46258a821782311c2bf04490de62b084de86df0dbc00e83788c3f03ac058461d86820dc230dc2f90ae20caa30cc57f0461183e0418087047d17fe04480870bfd18260ad81868c0b15f419582ab00b20d0c1b845ff8ef214c62a085308bfb0bc416e45f982b60bd22fbc4d1006117ce2c3811c8bdf134426780308bbb0b942ed45c38262060a2e0c283059916fe04480870a67132429945bd85ae41422ddc01903d5159e7bc82eb01ba022c0c2455b80aa07c22a8c173012d153e2c381f08a9b00ec1ce838704de01d22a5c5451df20e847774545873a0e7c7784543808e02ba295c40f0aa9148e29c83f888f3025c23c81b08a0f03b40268f5289fb066c150811489e3057c7de810505610ad61db82b489df03c413c44ed86960d242c144eb86421bf2274c34506e1097e12a825e879b01541e68394897b0c9c2ed44a19f723f0a243c313062a0b9c243449d84d63fda243c2891ed5121618480dc858f06ac163448383563d7a07dc0fb024112060d8809908f3404431d4477882e07e2223c3910c2110d681381b0879340941c88fdb079201d2200c0ef1eb50fee2058f6684b3096412b85da87cf01bc7e143e1897e10ca1efc44702150f767b881ea87b7008c0f543d9881602ea12fc3f70161096e12f85d904b50f461b48535086a0aaa1e7c4e706e90f3601581108797139c0f643c98216115c08b4345868a0d0c2c143c380e63eb41a842b58b72149a156c2ad0aea0ad21e0c0e320110ee61a384fc876b09b423b43af87fe3fb21d4c08320fd02ce0c780b284d3020c1344397800a3d3a1cac05503d501ce02e807280f3017403c407580ba01d203dc05d00f50536042814c870f018c1c340978106025a1c2c06307090e2e031838a84170184105420580c2081208bc05f022d046602f8118822b017c08a439381120f3204cc08301310276041809c802719dc00943918cee1892037c67900dd0d8633c8360871f19e4334438d8cea18fa1b1c67b06c50e2633d864086f719c424e40138bee004a1b1c5f300250d862f7801286a303e402f8642867f16142e143338b0a3d7205ac08b016902c604580b08657161c275420f80d2083a18bc09107b50c0e04883de842701a4109421180d2084210ac069042908d60478234845f023c117422d811e08b2119c08f04650b762e382dc85f316142dd42f58b8a120a16fc5c509090b6e2e2848685631714240412180ce0482057c08b015d02b604580ac8557161c27442a78b0e13c212ec58709d908c62c384ee80ff019403f42298b0a16f2113c5850b8108962c285be8447171c16f42078b8e0b6a0b0c08d02c1057e046815e82cb02340b2420380d60e4a0fcc06b072900361df800c83eb001481141d9868e3d8a0dcc04b1ea906be0778c6e835b00145bf419f800a2dda0cbc00516e506360028b6e831700145b5416f800a2d720b3c00516b5058e0028b54829700145a84149800a2d32097c005169104a60028b52824700145b3411d8a6a176a08dc3f5085d03ce2f582e91e81) (ReplayFast.packedGroup 6 0x19469d8b6b03e601946a2815103e61ab403580651a820e6424f83c300ca112c1cd8d3f07c301945ca8b8907c201c42ed43e18b6e07343ad43c38ba613121c6c433101209e20f9c06700ca07cc09e438980ce0dce032813c83e705440f98329141d0c9e79883a11e710bbe1ce839f1e6907ce24f84c516d50796228875482a32dac5b381f302a207941cc839d073e0fcc260800500ce01941778b890bb62e6c09e42ef87e603640668f130dfa0c9c21741e596ce07cc0a8854516ce07cc0a8839f1e062dac5b381f302a20e7c1e180671c4e0f845b381f302a20e7c5bc839901ae01a4012801500463ae4740851301ca063c74e8039042e06ec61686010c06181c3258389071a06c40da831905de08dc17281e50c4e1364730837302da0fd46d742ef82d201a475c86a905de36bc161816d1cc20b4c76a82670ca91aee1cc8b8487870e641ce839f07e613041e143f3972a32aa1e1c0050732176c5c4854482a32d9c03581511e7207cc5b3806b02a22dac1f08e9101ca32dc0348ecf1e3213040028b7900460fcc1e18c2d1d620e542ad854b0a6e2e6c2ed43c380ce01ac71f8e91031e03941e143f396ce019c03581511c7e0f840f98e91031e03940348ecf16f2008c2898eb1185a0f0e303838d036a0c6437e8ef882a32d9c0338065027a07cc1d08b6b07c22d9c2608005073201ac03383c31d26390c7988cbd01ca063c0a88b890bb6019c0358e4300d23b445a88f2b04da082410b86bb1d6505460358efd019a05421e1c1f307422dac5b384c1000a0e6406c80cd00d610bc1e18ca70a961bf4193c3271e8209e21e1c0cd0732036421783e316d60f845b381f30982008c5ca851307e60fd41e14a2f8042005408843c3800a176c06b806b00d2019c517880b063e0c9c3138ee91d6e389473f8dab1d36397c15080e5006a085c1e14a2f80d601a45078eb71cfe36ac74d80e5006a30b4301901104d2026411b823902d205b476982ef05a6397a260c06b0bd62c542608a2e962b17ac1cf84c1162907ce5b3806700ca04f41cc80d9019a07cc21743b585ca057a167cd6d073635aa0f9cb6b07c22d9c5c982cf076a07ca354c0cd002a2d921dac06b00ca2dd45b6839b16d107ce26086a9019a01940f983b50bb614e413c8d44876b01945cd8d4483e707cc26086a900d601941da8b991ea235045cdc3270df92e66032806b019a14e413c8d40876b0e640668065073635ac1da85db0a7209e469f43b58bb22dcc03280cd057e09f469f41f38d52008400a802303e60e542a783b51ea11aee010801500460e541dac2ed02210b3e5b58b6717260fcc1cc8b95059e0ed4066827d0d5b01946a446a981b2035c7f443b580ca195c7a883271a910b3e1cc8b9507e60fd41f48b6b07c22d9c5c984c101ae01ac034806700ca0b3c40586571ea20c7c19386271a7a35046978d451a3634046a18ce31a22113c1fe80e30769195e0328b8f00e10b3e1cc8b9507e60fd41f48b6b16ce2e4c37e8b991ea21aa4035806900ce019402d8d411a5e351468d8d011a86338c0c7844f01120ff407186471a7a0b441678d111a6a099c32b46a987c20e645ca83f316d62d9c5c983e917323d4437e80230a260fd406c806500420054011811105da08cc2ab86a919c634ac11c8d348d53035c18980650d521aec35682f70a8235925ccc0d70b8e0c4c0084b95804a00542c383749727019426285eb0dfa351a5b3cb6b07c201945b384bf026235525c8c0cd04f12e3e06c806900ca00944eb8b87801a065a393c15b05120b7232ec65d0e4e0d6c3a14b6796d60f845c38b669717036406683eb085d2e1e1ce806b097e2e1a5b3cb6b07c212fc5b34b89804a00541ba853506e12d9e5b381311d0d2d9e0358b67170f04c478d4b678732130c5b34b819e4e13ac7794b6796ce04c478a4b7f885e14d42944b6781ca0014034806700b6009400a837506e2161c29a83e307d20fd42ed813116c239947618e351e3a36e407c819516fd2d5e0f086c896a7009400a837087c3019403583e11bfe019c336cb5316d50f861cc80d9019a2d5c1cf866d1c120f84705466d873226341cc8b57073a0e7c336806700ca2d4e25f81368cdb2d9c032814900d2019c02d8e071bce37446fc84c31bb603945c283e307e60fa45c08e031baa0ff419e8b5308e60e4c33683cf204a30b46f04b8581b203342174b8181f2063c07283e307d20fd47018d7d16ff0ff40fdc16d03f52df6032806919de03341368cf5213e33c25abc06519f2019c09b84bf16ad2de625c8b6a96ef13341954b738a52149c266823096df0334294853704f10f0604283c08a27139c2ad450f8a2615c42874b6b873226325b3c025002a161c1ba8bb2879f009400a83ce96cb05fc0564b61804200540bd81109327139c4c941fb810600d404c86110c1a40947ed806f00e607ec08a410b82e6042a5aecb5d1c9a05c46cc4b5d82e605ac6c64b5b8b16177a323c2a104da191a5abc399053e11c25aac33d07252d4e06b802102c2217c7be4b5181ae0c7c18a4b4d969a337c0b88d0e969b05cc0b58cdc888f078c270410b8132111c0854b4980ca33ea50bc2e7142d2cbe032806702691b5e36b86968a9b0ce42a64a3580d601a475b429f94660a7a3a3c1e11d291b5e3a381fd0dad0a7e51a82bf145a0a7c58ac6fd1e010a7e14f8b1500ce)) (q (ReplayFast.packedGroup 6 0x1140b085d90cca0fd440d833b015a11b4129825716e63bf219dc0cd00d60054011863904f207ac323416182c24094072803700d601940c6839900d2019c19d8e21189203d41e483971d9d0cee072806b00ca0634083839900ce30b42a5806b002a008c2a78c2e808b051c083806700ca01140c4833b026e114c236868707861a32022c149028e039401b863b20220e6406c80cd090213c402280988c8f28d46168e9a87b700541ed4621865209d2278c5d70bb201ac032818d1b6e13c46d5448181ae0334035802102d205cc5ae815f05c6120230bc4b90292051c07280d7019a01ac01081b1036a05a40b9831902c22d740af833b09030b9413a8daa867701ac0a3814902c205cc6db810707320cec5c48dbd0742370c3238dc48677019c0358b9700ca06342ed84c3026d05860b5816900d601940c681070732035c06680670042005405783f507da0cec24081610c2e329c2a54617819a005405783ed00d601940c683a10c2e15ac65b84bf0561185e083839900ce01942a5c397026d12060358065031a0e645f98e67072e0e84735433b819a05a400a80ad02d6039401b80d700d601a4033805b0042092c12b82e502be39a47298e571cce3954708833b185a03d41f08602874705cc1d143e1810e06fc1b143a381c60262137c173090107ce00a802304b207aa0a4c14700ca019c0838149026d054601e80e30215052622983a2828f0e6406c80cd086609bc0f98147029201940988cec8293051c13780651a39051e1f0826f029207cc0a8839900d601940c98147028a2d8c6798d511a9e100c19c854b0c2e33941cb817f145d185e30b80d9019a019402d80210106038c020862104da099c2178d4d1a6e0f8c04c816902da1984689454b80ca01ac6a880671a06114420180d90cb60e2c27984f50ab235620a3c26f03e601ac0328147026233da1cbc4c30bb6036406683f7085d051e0a881f3029209bc1cb81470732019c032854b19d6114467d865507e5192e032805b0c9618840718ce28a3f100c06c80650cb60e2c27984f50a3e15646bb465d873219721cbc14904de07cc34d8151072e051c354c4c30bb50e5e24f80d901ae019c0328025004217140a589d71efe11441cb87508d3701940988b4a8cab01942c285b90bce35ac04a873906ba0d643ab811d0e55192e1338d348a3f0364066842f0a6a147a21ac39900ce01940a58b4f1a1a130c2dc8434828f019c0328147026233aa0a3c4510806064c032864b0d3619542eb85cd0bb2019402d8015004616e40988cd916fa07ac04180e31012051c1608503053a046234dc0150046095c0f5464b8bb20e6432580650cab04c467d44f186521bf21f0c26f03e601a40328d31026233ba0b3c06500d22d640b3843484df07cc035806904de0f8476081311bc910d61f985da87c30f8401d826f000a07cc0a8806b09e22dac25c84c30caa064c34d8df31916176c51780e5002a008c0b482ed086a07ac4da469b80d604c434d8bb5000a0ca46f6469b8dfa37b232ac06b1bb204c47424435886a01ca325c5b916e513c613781f3073213c42a5806b1c02191e2dc83f289e309bc1cc80d9019a01ac217853904f23b721f9c0d9019a2dfa1f0c06b029209bc78881f3026237da1d7c4cd055509be1ce8151029207cc1cc80d9019a09bc219845108a611b41d2c5ad0eb509be0338e2f026237320a4c399004a00541b883e103e604c40a441fb80ce01940c9819d19fd05261f1815107e6100c1f08399172a07cc24f80d7019a01a4032805b02922dac325819d08a209bc5a48de917120fa41fa84c31c0a35fc6ee85db011203840fd86471bae37c46fa82d1065209ec31c84f084df07cc1a98453074a07cc1f085b902a20fcc5b58399172a195413783f51af109be1cc8b950c9616e432a83e901c20e64294852709ce13cc034805b1bc637bc6ef83af04de30b232ac0650292189a325c06502920e645ca80671712130c2ed8b9b1b95189e5b784bd941e0ca619484bc8a9704c40f945458a8e13da289c54705f63e2a1f9c3e103e605441cc8b6b026201ac032818d172a2e2426185db004a00546ec83f306e1130606b80211efa0b9c0b043f380ca01ac67b80671b9e03940ce80691bca12e424f80d700b60f8c1f483f51bfa35ec1ff803503f6374c1f984f102d212021f9c06b019a0b8c172827b1bd907ee07281fa87c30e645ca81f302a20364066806b00ce009400a8b8906e20f8c1f483f507c237cc7188f171b6e06741ff843300ca01ac6a880e100d23b040338e31028a016c2618e850bb62d840fd8e6287c30e64012801506e20fa45c48065028a2e540f98151093e019c1f08cf31a06354c228898d0986176c5b08d1305be11ec3a843e182a20e64032814503e6127c06c80cd00ce2cbc1f98e3708a20f8421943f3965e0e64012801506e20fa45c48065028a2e540f98151093e01a403383cf131a130c1f085db08a22d847198e1f1c1e386416f847b042e1a6a1f0c025002a0dc41f48b89172a130c2ed8b6105be1ce424587508787163c2d541fb81f207ea0f9c1f300ce0fcc289839f1c4e07cc1f98513073e3c0c0a8851303e60fcc2608b6b08a20e6424f83c307c21512289c1f300d6019c712815103e60fcc2608b6b093e0e64035854b1df20f0c22683e11df913061f981f31dbe0e7c4d243f383e6) (ReplayFast.packedGroup 6 0x2cc3ca81e10f3d02ce0ed81dd0f5902be3c0879103c61e0a056c5470bc1026e2b885690aee15f40e5821080b716342d44045808a1cfc22e8738808b118c22c8754804b046c5b5802504ae01140a3805b097e0e64033809b015e064c72480ad1c5102be03380ae8137019c1cc809b015f385c0568e1281370e741cc8067013602bc71e80ad1c4502be03380c91b0602b46c0409b81ca00dc25c826f07c61aea02dc4bf00ce0194012814b04ae01140a38399169e33fc68581fb00b61aa4057809b19b502be201806700ca033400a80c90cca058468283e307da33f419c8d0901ee05ac23d83930c6e053204dc06700ca009412b805b097e342c0fd8cff0972051c01e80e302e6026c11b8478813701940128067169e052c12b80cd0c42340202dc5d90869010e01e826e804b051c022811b04ae026c01280b307322e545a983e3015e00f407a806900ca010c68c818f01c609bc248810a8087019402d8d1b007a020c07a818f01c6010c1d140b3873201940648ce307322e5405740438c2240447ed8149022e031c1be8114804b026c08d8147008a030c0128b6b016612e425f81970672010c35d818f00ca0f8c1f6815f017a100c1378ce882bf01a4032805b1a5e045467140b380ca346a012c0450236026c01280c3028e0194059815f07fa0cf469f80651a36010c07a806900ca016c0c78d3d1a5e13f4150826d0c5217ec1b183e101c606ec69a8ce3212e34aa0afc0651a8502ce04d80c300ca350c12b818d008a046c04d80250186051c07a80d700ca016c19e81670ba6175c18f815f02c2065c02181b5061e0a740f981ff0c5202cc1a88d0e83ff01a4032805b06c607fc10281bf037a349a102c06900ca34b40dd8d2883ff008c125822e836b175c2e985d9019a00541728898832f019469f415f8bb20e6406c80cd00ca0fe421684bf1a7e17641fc80d700420054011865d032e130416882b102be15f4176819b83d608c20cbc10700ca2d340c0868506b21a0a0b3c04504ae063408d809b0186051c1cc8197131a06340128065097e130c2368167031e067469141678336176c1cc806500461aec1f18523045e059c1f98d2482cf01a403281b502ce34ca0dac33d07fa019402d81150c9633a4228851e833701942ea858716d20fe432e4197873201945b58b5f072d063606b90370021009606c8065004a02240c689d7032d06360cd818d01120e6406c80cd00ca06d41f68b71072e10ca0dac18d073203640668065085a19f41cb867f06b22da20cdc18d0112020c1cc80d9019a01945a3812f19ce2e2c3548432831b0214041808701ae01940108023031a337467082d304660bb40af418d810a02240668065002a058433283ed1a2d052631490930702045a061c09b0236095c0228147073201940568b7b015f0e6405680d9019a10bc2198b91097e130c29c8b8f01ae033403280210652176c13d82ed04a60b940af8b4d0d0e11446ba40ad971e036406685b90dfa2dbc219852904f2161c404409b84ae01141cc80cd002a00141ce80ad013603246068e7d04be12f204dc0ad008a0e74002839900d202bc73a809b1ce502be0568045073a001408d8257073202bc0618c0d1d1e16e431340c3800a0e645ca8b89097902be0568045028e02bc06180e11b29030e01b80f500b6365474180c3132639ba057c0ad008a0e7473e40ad808a0e740a3811b04ae0e6406c80cd015e10cc0c780e5006e03d40128015097212fc26180ad02920dc41f1826f031a026427e8dbb09d636c20c6c0e5019a3f6c281863d0c0e06d4616831904fa36cc1e78d9e8293063c07a81491fb618f40d881b502e60c6437e8da8815b12e40c780e5000a033400a80c902923f6c281863d0c0e06c40da8c2d02d20c64056827d18e6096474c4149813213f45c040af831e0394022839d028e00dc08d80f5073201a44c684bf098611b40a480af0132032476540af8972039400280cd00d200547ed863d036205a405780ad07ee0fd47668c4504b22dca0a4c11b097e12e40c7814701ea011403481491b463b2c0b984a10131052608d84bf0972063c2298147008a0e640348025002a0dc41f1826f1b4a11441d240c3810606ec0618c2d06fa1962061c1bb042e020c0708c2d0c023ee42fa8361022e0dfc06182048237051c083881a822b00f404180f5031e0e8c07186110c1a3f6c009806f03fe0452064c0d9019a046a04dcb89172a0364066838d0df902660ce8451022d01160a4814700d601147428e7f01322e4412a806b182201940c684bc813301ac0338e1501ea01a473b80370732016c01280151b32020c070809b0192184404b8099046e0f8c1ed8e71185a06ec301836306aa0dc474540c980d6019c70a80f500d239dc7ed84fd09d63a2204dc06b1b3203840338e1501ea01a473b803701ae0334010816916ba057c16182671d12066c13682a109fa08243178217013639c4182831904ea08dc12180c91cf1099e01080d702be0b0c066806b0642198473c8ba3019301a40358e77037e099c07080830732016c012801520be193c32990250026185461682691ce20f8c1aa8e9301923a2a12bc147020e2cba0b0c0d7019a008400a817d076a02b2022c045031e019c03581931c82051c03281070cd901161cc80d9019a10cc0a4814701ca041c1cc80cd00d6005430b863d204a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5629a801d014e0db41da4323a12a07ac1478206815b165405642ef8afe13443084135892204d216ac55503b6222c244888c81430b9c050815b01fe094e0e9840d0969074e069867e81ff14d425081ca81f7032c06a8432814302841b484710cf603ec30c81d3060e0c8c07f41d386da0da41b3853505ce007c1aa8207051e0a4435d8f65131103fe1c480ff011a034c06a856681ff0db41b3853505ce0d5435d8f6b0c923e0409e40fb81420da409d847106da0d9c33d82e70c3216343cf80ff01f60c8c00f87950b12074a00fc08d003e1c0a09dc13b04a60bbc22d41d383a616b43c041d38b562ca459e85410c2a177a09ac48b165103ee1b6836705ce04d407d819b0c221b0c324837281f70b9c1488f6501f601dc283813d00ce192438140fb86120b5407d83730acd04d627384e306da0da41738027051e1aa42d1850503a618a403b81350a0e04f2314c2e706120b5c07d8f730c510d561aa822e8f3f0b9c05083f503111e562718527018f1e4436180210882031a3c8c02b08821aa2341c6bb040d11ee01180dc818f161c35480c71eca01a403585570a2904ee341847b02751e06248876789122bfa2c6c5350c3202841b4863f017a16342d0822f0a4e0d52341caf1160e117c54f46198bda19ea0cdc08d004e184209dcac108ae2c7209ac6491ee9028633d80a10bda14d409d83b5014e09d40cd833b0cf60b9c34185a30ece1aa40328067026a0c8c10381eb0c3104d6173813d026a0edc0bc82ab0afe18423b3c535076a066c04580a70d521b0a22dcaf708b62a9a0cdc2e70afa1604220823102ae3dba050c535014204ee017801d099e066a050c67b0bda11c429a82e7076a022c05380a10d0610cc06c80db0d861aec13a802b09a2081c7b58121055608c41918179035e04ea3aac41309691cae2a085950bbd1c0e16e8223011e1aea361c2e70d7600c40ab86108d770a3c1488030876b0ed41fc46ad86820c5a354c5870b8e0a3c26885828d4715045ad469b899615243228f8a8d1b145c11346878c561a1617885e08b1b0c1c2c6448183b60a520afc4a702bd0a9e1558481054d1a0e13a863e8833144428684191ecd19fe0d58f748cfb0d8c4e1433b8a6a0cea33dc5870a6a13fa336c3bf0f5d199657c848d159918ae2cf828905ce18aa330c5410b26178232ec5410a5a15742f046538ca6124432582e702b60bd457a858105ba0bc482c46538ca62c1459a81cd167a196448981e30a3e19743188b388cbb16740ad81bf07aa0f4c17a80bd0aae15f41374659892e2b8232ac65d0ca9194e32986590cbb124424a88008cb3194c32acb050932204a329c64f08c706fc2318535094118ae10380bd0c55193e323864b8922122457e46478a3e2c12063c5c700620a3c063463792162cac23c89e08c5f041c3e8462b857a059a314c07f0279189e0f181e110551886486847913c513562d084d50b05185e0f181e11059185625384a31639181e2be85730c0d18461178f6a8c0f083428a45fb83b6227a2fbc5850b8e0a242cf858284eb09d411745c1938612244e2458d8572059a2aac8f5091223da21dc43b11e515462a88489091e1fea2a8caf9092a1fe22a5c1e10dc515160f181e11049140e24c85028a8715d4107851484eb134413a451f8916124459345038916124440344ff8b8e217a27ec5490b22177a278c48b092e124456c44eb8aca15a428544d7851218fc183859f057602f415744c3861a2eda260c59f05760aba25ec4910f7912ce153832b06da17da250c2e702b60bd42be85811ede08c41f78184890315fc7b7447b88b21194555437985360a54224837888f3078c37141bf85ce06fa233c34d10b5118e0cb82e702b60612230c2e305120c1c16e445d88ba11843f984930ff5118624a849b1599117624b849109321fd221ac80309362b52216ca5509361f5a1f9c54916750f861a784d687b7078431843cf88120c5a1e4c34708220c5a082c34d020a3d9449c435181a20d421dac40912710ebe06d831487530ba416143a5804a1c8a1d1c0250e050e5e06d8350871b03bc03f438180563df21bfc42501b90df62c285e70bb50d8e2ca82fb0bc10d860a9818486ab07440e1832a86a308d4017893886770da43b343278a2e0eba190c5910c650c7e2648160861f151c58643058946129457742ef88ba119c54d42d3803a07c209fc13f02790b0e2c2862a84f70bdc51f4275838608c2137c5150a1a146c7b3426d86da07a411842698a8e3e2a133c0250d85097e012871084af072411a425388c2118c22a8ab28497070c0f8421183520482021c0e30085082e2ea867a841316442a2420581ca06c20ffc2ef064d00f601e855083f700d41d440b3834a02ca0c6c0eb0cc9002e04285c501122fdc7b68bf5010e2fa48458be700162ff42bb856f031905962e285c702ca00b47de80db1272068c008409b89fe026a0f9c0471081065e0cb81f3016107be7b881ee83e7006c11741cb82b60b7a0dfc15b05ea16047b541b5810a021c2e0419781a208bc0178316831b13d428a85fe82cf0a24157416183c213720afc5930bbd052e30786a2829307743184147805600640f8413f81f604fa08dc4150aa904560df820a8217015408840f78a8e150456340c981ce150a063c583068a030e26a8030817b072411740b3882611f425940af815e) (q (ReplayFast.packedGroup 6 0x94c0af84d70cfa274423c896c8cfb094c182815f09ae19ac32ec9711626276c2c9828115f2185626484370ac5170648186151181057e129830502be18ac17885c10a82179423a865c8cd7164c32cc4a70b19057e32c815f064623020afc66b0a820d8c0af89d08cd725c423c89da8cb329dc536899f0c2b129c39545c18cc22c4a29ec48b120d029e05381888a67056c17383d50c2a1aea231c3bf0a650c160ad82e708c6160432c425381420c141bf830504a6135c2f4858501420b9c0ad84631016160429d819b05ba18447bc82f1061211ec1e981cb093e14f42f143058cd6192c129866b0922135c2e083050e5519ae173815b08c6160416e82f10922199482c8af48ccb056c17386599ed613f610e84fc8ca70a042cd85628c0b05040c1425384a612242fbc491060a192c2c6859315dd16362a085de8a7b164c2ca89d28a5f122424888f48a1b164c2ca892689fb1504271c4c90a5d094e129827484df171c335861084a7056c173825305ce056c7b9826f05be0f4c219426f84de09d60ad82e708c61604308801b04e9118e0ad82e70bf20b6c0e9875484df09bc173815b0882160416e82f10142124482c8af284df0b9c0ad84410b021844011819b018e056c17384410b023dac10e819b04de19fc16f83bf0a66194a22dc491105109be173815b04de0a240cd861105ba008c18680c684df0b9c0ad84410ae615f42c0843d03363dac22d80bd01b619fc2ab82df04de0efc24889690f5e259a20ec15b05ce066c22d867f083911060ad82e705b617e41e981d30969107616f83f187e206121bfc49109122bea199c1e30cf10a9e2488968844f138459541578996166429f80d183fa13e2063c41d06fd02860ab822702b6031c05086c512d2118c068849f054e145c27e896684eb187c0c24157844e056c06382e7092202844bc86c90d96118c068849f0cf60a9c2a085e90a790346173815b08c6074c068874104ea055a068c4630142171c17382c302b60342177c41317610a962048bb0844f031c07fc0ff092212244b040ff92c6122c4b840c785ce028406380ff0bd219ec152815b0666089c17743338aea0afc3bc42a581421434063422788de0afc19940ff8142031c2f4867b09ae03fc28b850d08c6127c249822709221cac4dc422795d226fc2ca863280a7014c0c340c781420b9c11380c702b6118c24f81d3053e0a9c0ab845b0b020b6c048858c82af056c17380a108c6127c14f82a70512199427140c7844e0a94063815709e10d9653085410cf90bbe17786111ede006c017837104b90c8e2a08362854b0a9411385530a8209dc78342a58c9603fa0abc0a10b3a273c26682e70a6a0d54153832b02a60c5419140c78142167426682e70b0e171c14485f7018e1cbc0ab860506ca1744114862b08820a9427685108c0b13342fb859d0c0a174415e8228818f0b9c144819b099a14d41aa82ab06ce031a113c2e7044e19640ad846304ea074c3a0c45b0b021cfe3aa82da8cb3089c2784615814e061222dc31505b90b562c88aae844f028433d85b7044e145c2a982770a823b92113c0ff044e124c2488ad284eb0b9c0ad846301421474144866504e9089e07f80a10a2e19ec2db84910aa609dc58685471dc903fe05080ff0bd219ec22d82d509e2118c24f82270b3a0afc114445b8142145c07f85e90cf613c4231849f05aa089e22d849709fa2c0a07fc0ff044e196430a472f8512167c308802f0f21185617380a109e2118c24f829f0c2a125c397858c8c2b127c14f82e709e21d042c6c66505de163430a46598142128628e842a88b713f456f42d58cb22c1207fc0a1044e128416a873f01fe127c173829f054e1cfc33d85410eb90a9e29a82e7054e0da41b680fb08b51d7614f851d01f614f628b855304ee14f43ca858108860b6c77b83d506da1aea39fc48b0cf61d7c1aa875d08b615043d642d589420b9c113873f0e82298c2a082d501fe127c29e8289143a271229ec5410c890b5605082e706aa116c28b82d504ee0f742a98ea08943028417385350cf6089c5828a810a3e03fc24f84a1143a279a250c2ef0512167c30884e3094214743ca8b1b08ae2afa113c0a102b6089c286c5e90cf613c2113c15b044e13c21b2c32706ca1102250c53d0a8e2ce428b820d0a19089e050853502b60d5433d808d0f02122c28f875d0a8212843d6832b03aa089c37189da844f19ec3d6859f0f3e114c15e82268f5b145c2db82770aa63b923cfc08d02b60d543ae84a10cf61e540ad853502ae17dc155836708811e5628b85b504ee154c782478185ce056c5828a630a820d8c2e082890f0219162ef85e50aba19123c0c289160a0b9c0ad8af90d8711d4354c5310c861972314c4910c51199617380d183a61f2406884b48c53124c4ad461d92c6125c4ae45ad8cca1872050c5ad0c520284332c4910cc91a8e18a8f748ccb124c56a46298b5a028430ecb07092e2b8a30cc413062d09d613a8f6a8b5b16b40508463093e186424884930d462b4a30cc619092e1a8c57046198d462c12231c15b08c60b7a30ac61d0c0a0b6a2d6c0a109e1163627182a7051e0a441b54505899a0972278c4f10a0909d613a822f0acf006c01783708a0b199424984891595138e1778f6f0655128626884cf0d85116e17382ef0a6a0aac19583671ee21b0a1b9c5950bc1) (ReplayFast.packedGroup 6 0x3c2c2d98f2c8f230794385829f094a1c1a2d5c5890b551e060ad877985ce0b723b8c4a503c91dae0e6876a8edf12443a5476b8ed61db63a5849103c91dae516876a8ea3079425284a30ea11dae2cf80d700ca0afc09f471d894a1c52364c4a50db11a7603480670afe15c415945638506158a288c5471c8907960f2869c8a1f01ac03480670b4214442bf82b683cb1dc4012871d0d92143c0358067002a008c14f843b0a361dac0f881e11c360794759443b899a01ac034843a8a1f143c06c85588a1f07343b7829f004a1c74287876d0a8e01ac03387790ed6147472581e51e791de6012871d0a1e1db45ab86308a1f01ac034851b0a1d1dc60e6876e8ec3168428a475f808a1d2c22a876e8aa302ac29145038a061542136c53904d918b62f3862c807b038c01e46f18a6e1bc2335c5c70cd5063e2cf85e7057a1d8208bc18f022d1d7613980dc8eab015c1b8474f846a098a3a0c2f70bc11cbe045809107f1121e0ff8d72803f0b9c046808f01a6121c00f472b81ce02c237bc2eb031114462d0851086070c0c00846f189a2079c19546ed9d7e085c6a646cf844208f21c0c08d011e3daa119c38104651b367be81848cff024433f46cb83560b72361c857092e2162354c8d70922236a20dc15908351a8e2ed903503091a1e0d18f7c8b7700ac2dd46858cae06140c4808d0cd603f481e8057002219fe1a080308cfb0c0c26783410461045e07a81168cd700bc01585c51efa3ecc06d89d70021199621f81590cca186416d466585620bd418b81591ec919762b984188c431684321858288c7118c310463785ee261a309c6370c26210a32cc1db0431194e0ed90568c8f29ac17b8a288c870a2c3214645835204f2321c28d006118de17d830110a518865038301134d185617b85e289bf1bb437b84550de1130e75a89fd1a7512a6149834488f727e4180899a88c70bec17b899486af162c1ab443b8a2e167428842af857a0aba21cc2fb1245107e17b8268883b027c0c2441b887e0bd220ac91f060224ca1f9c2230356121a1f8c28901420b9c0ad8f731ed6184416e841f0046130a1c9c15b05b50e3e067831486f714a42854143882a050a1b2c0a1066717ac173830720d1024e0e6809283a7163c2d4419b86be10ea049c09303a615b417385c7033614ec2ed8441014217ac144858107e1066e144856d04fe160405082e70b8e0ccc2f585db06ca0dec0cd83570916185458b437b85ce0dea1b2c67515ee1d2c58883650cd62bfa1b2c581071d0cce144839306660d94144858101420fc6173815b0bf20b6c25680910d450e4e4a78985064624c21b2c48b0c410cce47f84791399074e21c81d305120d941998393091618da199c5810d9e1b34199838f82b60fca1b2c8fd12d211e44e54333891625ca0e9c0a10aea14cc050828906660e3c24584c906ca108c0e98901117e10dc32941d383c6074c0f186e3135d0d9621187ed12a90cce264828907260d941f88333083623cc32988bc86670ccc1f8c941064624921c9c0a1071f0b9c2e3837d0b020dee0ad83f105b5089e0ee867883a70d7426f4093812610e422081d30cca125c57641d3888219945884093844e024a0e5c2e702a6074a0cdc48b1665024e0cd8b1109162ccc48d82e702b63dac10e8185012608fa0cdc1cb0336122c1738b170b2615042f082f1040e087427143578b2616544ec41cb95ee164c0cd865915fd066e05082e702b63dac10e819b095a118c0e542278142089c23d864302a6191a113c22709160d5c5348af5094e2bd42c98a1d0cba272a1abc2e70a821b0c322422781420b9c2e3837d083a0d5c57e842315720d74485822703c625ca1abc0a105ce171c1be841d06ae028421185410fda2934554859306c61a1c4d7435785ce0f8c25c816906f62bbc1c7854108462a7432286a909521f8c1ab83928c471674311441d85ce056c20e82dd061b0c340cd46478bce18b420f84b68c87028417385c706fa0fdc0c246238bce11a42e0c51b05f114ce2f3846d0c4511ee173815b05ba0c240cdc2e7033602840ad86111ee6008c06e83d30956072a220c4410916123456a444195fe125c56d443b86ba2a6221cc2e70142171c29d837c883710e421d4417884e107c06e43f38a660b6a13ac49116110746321831a8187134c061415f8922222a050c1cd02be0284129815f03a209d459e897b07e60a244f482810b2a185458e43f382be074409a827502be2cf44bd89150ee20744173815b08f20b747b5861113d20c3410e849715c63dcc23d83d305b6072c20b841b09c6181c1f94275892207460af8b070ece057c583896b16221d2c47f874f05ce056c2498ad508f2273414482dd1ed61844186821d017a07447b98bb707a60b6c0e585730906105c27185150a922c3a129cb3709222c2a0afc15f04a6028458082750c8e11042e0464782be094c050862a8883094c050815f04ea135c4f28b350b2a1504173815b0882160434282dc8c57122c592427584a602840af8b35163209d431582f10cc109d60af82530142279453f83231669057e13a815f0b8317a42c280a10a76202a0afc25302be1704323427584a6057c5408275164e2c6c2c984a7143a279c32ec62b05e2178a13ac2750b83094c0af815b122625e40f182e708821604182cf6b043a08f20afc30502be135c129865d0b82))) (q (q (ReplayFast.packedGroup 6 0x28ac28987588d331b1c34c8069002a008c28d851d14761d5c0f887468ab311bc2ac46d983fa387475b844f1d711566088813688cb1194288c2c104bd119636d86230dbe1b64235845f819a09f406c806b00ce151c2ac85108713169412fc0d704be11ac1c4425f965e041c0128021002a008c133825f0222122c24b87190e1a419414b86e704fe0b9c0ad81851ed602ac117445988b2119422f873888b31c5422c87108a2338ac77f844f1e0911363b78e38889707c426143a381ae112c1d181cd0e150e8e1d180d900d6019c31184690e1215642a387071e76391c228832088970e8c06c806b00ce1c1c382870b0c46260438485590896113428847058e0e116438249818746188c190870880a7015c029497986d21f3a12ec2f90ae20972313c4d103820caa2fdc5fb0c4d0dd61ba83710a6a2dda4b7c0830112363a103c2e5040d253604380830112369a49cc5c50b0624be21f843d00611fde54a8ad106ba2b92219c0cf01b610ca3f4c49b092e1fa221ac4350932125c3fb49278a4a3c822a6c4050a990ff60788432870b0ff45dd8384923b122c40644ed83c2415a0b8c4ed0a2905ae0b88d9d02d63642064c0c904b516962d282c08f6724743d981091315234617d82f712391eae24887aa8fbb1dc417b87ca8bcb15042f2477191a2126424887dc8ccb0d3c11845498b221522015c02b0cc919762be865c88ff171c23f409389b2024a1fec3fd16a91a1e2f584c4805303b449c401f8052007a342c0830ee1199600c86648cbb10f432e447f8b9a1a1200fc017003d041623f81048ce32aa42528ab484670b5c0678687046603f4493460583462eda27fc47d1ec10a9e29c84fe833b067415389788b4f0bac83444538ce2081a06ac4cd01a906760e6898508a626042ce819d093e169c4978a1d0a6625322d3c1cd031e261215dc2bb12e1114e0ce83d5893e0c821c5c18f02410b1e2f582eb058e25c2100c1070c0906760ce85e7039a26120cec96f0b261314229846d0b4e261208cc5390bb903867c08136813315042a38b4480e714d41ea836707f1003e070803500e618047dc8fc5010601740ce8403013211447cd800f023208041c545498996152427c498d8b0a17a440544c7898e26323ccc4950f3113760f188c109b913b62768f66932317ac405404f830a013c0c1418780aa01440c3498f8556133c1da498d86be136a4c4c2ed030508e611c8db292e70e0c27d49718bd60bac197496d8a7210ba4b4c5370461225e446848b112d0d4e1a983bf0aa10a1e1108286821b043431c49679376125c4e24815902a126424a8b068ecf14e40504135826a1d9c583496185d60cc211cced704723a7a337c0e9048a09e21f7c3ef0cdd03ce21780f30865257607886fd065214e413c460781e2410226ac473096d0a2e145860709a901d60728074839f073c11a41a7834e04824aac06501da037249cc90900fd1ab61f486ac92670b9c0c4492785da027c0c4427b84f62a1a491c92313420c04500492385f60bdc4c747f98ff20bec17b8990915f113c457490f80b20dda485cea71d8a085c6ab490788da0be2481c491092a1e3231bc2fb0c6d2406418854510dd1e5e47184990f2d0b562c982d4809b03b4026807e8e5f14e47a2450b8b0e14dc40440fb8a6a03ec1b4872e87030a241c042e1811e023414482e081ab410c28540d381aa034c25a48f5811e0234172822291e70b8c11148db84fa096a259c53509650a4e017802d05251f3e29a82aa8f97236c3e784910f95236e24a849914450c562f6859f0629234653184950fad2056401849110291c0e24a84910ff91a0e172870304561a0a381c03102ba1c0a461c96b06be257a313c83912ee077445b45fb8c4e17ec48748af888a22ba460c561052922fe03a9027036d22be2c281cd15ed22b619882c09133161c2c285288f3f056c23043ed87da03ac3cf488b8326010a42fc1ab0989216e2d082b690af0a0c16640d18b320342150cec51c6e0a84787485384560b82420c53706551b2e0d286ca904b3524411cebb042e3a7a02fc05d00be018c68348138bb20612403c02f004e008c00d82e70d0520060e0855a8e57011c39547fb91a222bc0f08822850f0c0414382c88ff3280c18089a2822f113c08b41f9881607e23fac3fb003a01fa0b9c1a9062e00b4090416d9bba35fc0b68dd682e305cc0b88e4e8fe7229441f81e310591f460ed81dd12fd1ef63de892b03b6230a3dec1e103ba22b207cc0f902991eb617581848f3f1024217416582ca04a23cac3a70dfd0cf619e83fd070d1e4606780db085d1ab620486ac8ee3021c0428d86895300bc01684a88edf3b041508f088cd3012c0f881eb0a6e0aaa208c4cd0a2e0caa05dc411068e02ea04dc09b0cd208c23b5c34f05b60bd412e83410c31083610681ea869f15f417a82db069e18623afc35b09b51d4618580768e3b0ae403b46c98bce11a417c45c385ce0b742b68223011e13fc29c8f74870b0ff419e83848b67389c2288ef889bf056c2c082dc81af07944f784a5053e1d7c835876e808b011414f87510ae628cc2d982f5028217e40f2859f0d92035c82584de8b67035c229806700ca28bc09b404581ae011406b875f0eb516ae0ad82e70b85035e06b829f0b561db206bc76b0b561e440f280d70ee21d6c2cf83150d920bec012871d08de) (ReplayFast.packedGroup 6 0x1b7c1ac8b0a891f1aec57f848f1005194634a865088f711ec17b82fb13151b6636c8b1086b30d641ae8ae68dbf0d6c1ae8ad48dbb17142ed46db9abe0e7479446d986be2bb236bc73f05e91b361fa84330d99121e26280f1081a10ba0ffc1ff090d0b3e7548a271d9107fe0ff82ce8dab103426246bb89322472328c7d7091e2982061c65101860e220e7c1cf00d51a7634e849709222b8234ac4990d7518ae3158a550926298a315c491092e29621bfc69506fe18aa22dc45b10551b46248849711dd1b1e45a8491116d1b160f9850704c91b062498a148d7b24d424889368d77122c3ed46b394ae125c52f46a590da1244433469f83fa252a2a2c54512020774458469d95a6124c58240238ec6008a20ec2e9083908e632b82388043068c010402b805a00aa32bc4cf0cad0126042896e808f1734023804903110ed62f38906872b14d44c7431583560c520b9c41302e505c647a8394815315cc0b84057803a02a402b83b48d331a6424c848b0f751a664e1848f0f71192e4e3849113c9147e297864b0a3e0884302464b8c96088434bca210912288a34ac37f1601192e3258b048d27297c24c87d88d1f1bdc07e87ac8b1f163c44f4641849e1902314c629092212644084629960612543ff46218c421e9c24b87a48c43126424d895a8ab315643108adc8c3b18a430e46818d02259a341c9e70922272a340c493092226e2216c42d0932125c3ea44bd897a271424a87b88cff19fc4dc849b0f7119fe24c84970f6d14463818511160115562aa8903111919c609886f68aab1264248878e897b126425e453d85da1cc2297c52f0a7a155232bc3670f9d1826304888d0926220202ac05100aa06222fcc5f90f4e12544b146438bd63d0a317c3c30561174e3178adf092e2c0a282c5c50e6103562358b770ba2141426283a701a9114e43c849710ed0ab62e98452823f0ae4185811f055918de3c5849910f118be248849315a1188624b8b00827304e409e80490719182624884971105181e5c3807084e309c477546058916124451845f989321eaa2f7c4c5095a06da2d9c2b908d60b1a2d2c2f10319163e248888e8ab3124c2488ace8a231c0c24c880e80cb01943f48a8e8a1f1ed424c89aa894719c425184a71555137e17684b381560612242c5eb12c1120e2458aa688df1894564419b83362a82232ca0b09321f1a163c675058e1a1a22fc637132e18dc18089f488b31ed424789ae882f105c419444b9efa1eb220bc1e3104d0f1e474848911cd01ae176806a82e315f42c08170802b005449c43c3802a24ba1d2c0150c090b1e00a82c68187005406143a3802a181a1cac0150d050e2600a862086d700542f742d7802a1d72159c0150cfd0a6600a848484cf005420b425f802a190a063c015018d094600a86ba84730054259422f802a0daa0f2c015176d06fe00a8482829f00540a740dd802a03720dbc0151e7d00c600a803083670464049419b89321fba032c49900c9036624c87ea81af12643f840cd8a720ea2035c5390156098a034c3c70f85019e075842e80cb125c3f3405b85ce137c1c94045954e066c562402585ce1822011c015037e17e4115892e80430b5c7de4015802a011415f825e802b0e2400a83a5002a116401283c30e29005606b804500420ae401080450bd6195c0348065002a008c033806b05d2176c29b805b089501ae066806900ca0054011827903d6130a033c06900ce15b42b282b280b71a7406c806b00d20194128855712161d84290402183ca1b94010868100b61b7437286c103660784317405b808a0bac2f58657019a005401185870bb614dc29a82790d4a02c411786f700b60e5436f8519047100860b48021002a04440d9c46b103502e60db80b903650796022846b10360054010811105d6041c2f5865720da1b4414082990dea078435e87310ee5074e75e82171a95063617387268303060c0c68180808b1194133825f03ca0e8c022846b03a60af43bd875b03a6117a1d1c46504ce097c0f282bd08de0e8c235876c88df074c12f81e5057a1dec034806704fe0adc17882688747097c0f282bd08ca1b44033806507460a5a232c1d300b616a42c787588747041c09b41d383a60c6c1d1443b918205821c4c1cd0d3d074e0f283a300d2019c178885b0512074c17b868e83a7079412f82bd07121b440e986c6871301a40f2806705e2216c133850f0a320a2413f83a30712078414a438985ee1be2133c25f03ca0af40e683a483cb079401283890e461a4c36a80cd00d2019421d826704fa2092133c0250daa1194133443b84ce009421d871488cb0754371443b84be16e40128693019a01ac034806704fa1b8c0f0871f08761b6439041e588de07540f284650dc61b12237c25f0b4a0794237806700ca008400a85590e9511be0f2806908de2e4428885b30d8a1acc34b86d703b63a52237c38903ca033403486c50e9611bc2d9827d0d2e1d0c36b87468b67146c515446f8cae0a7c06b445585da02ac29c8264853f0bb429b837c83cb0a7c34c825f019a09f4160846f03ca108c24b8694853f1a64232825f019a01ac034806704fa0b0423781e50c46108c14f845503fa38742278eb688ab125c39a429f80d2019400a80231a8a3ae410b8e9d14823c0a0f2c06b00ce079414f84550b651a661c48465074603343ad827d0d32)) (q (ReplayFast.packedGroup 6 0x12cc082863901fa1024055816907c608dc29384f3021e1e6c060813f0c8603cc21980b301be0d44010838100ee0484385813b00be36bc7828083013a09c4306824f0946101c35d8747032201ba127cf371ae21534799413f8b8e0e5c7bf410f84e60b5c1fe80f3034617ac2d3800c80d7043433a858701560bb429b806b08aa1b4431c84b301fa043c1b5823106d20d9c362847f0062190c06683290456149c366815507f211c4145813e821b19d408640cf858a093c0678394825308ac04940cf85e204a452180cf1516063417d89f0849f033c18d8a8a82c30bcc31c4129819e3d2c54540cf858a0f9c1958a4302520ba40b080cf01b6054c12784b3086105860b0877d036e11d20b0c3e70656290c0b08153049e10ca0b0cb45025211d40b0843688eb0f9c1958a4316761224598878102b6160436b44378656290c2e3812905d217ac3988b41095e1f8a1f3c47513e21654178862516890cae5878129065614dc2c382e909162cc436e83e6872b0e54598432b968211d45a28b0f13060cac38184c90ac50cae21b8b2282530b144c1832b123212740948b4108ea11e44f8449d961e125c575447588ea17ac195447588ea0cae1958b3a88eb0b1415c830b0efa2c3c24b826715d50f9e2488b3a872b122c587432b89222c3a162c81d09322c3a094c9830bd62d1433d8a430506088442b82c902820bc40944161968a17ac05581611682108c29e85050a4e11fc1ca41618992260c0b088a8849f12144c185eb05d6013c0c280e907ce290c12785c3016104a6242897105d6060c0968107030a03a402785eb049e246405881291682078c14d41298cf617cc5218129213a0b140b7424f890a25c41758183025a06142f580ab049e095423a853d0a0a0cac008852705de1c1a23ac8a9168214843a181e1186e190a1f3c98305d6060c179c10720c90b5607283e6859b039445f42b58b0e08c42e58582855b021c24e419f827611c449340f78fe603dc3e886171171050e5c1833081ef22943e88916801b00741c681450b8a171c0a1864101ee00741c685c50aee15bc016802f055a2e1c0068f6d056607d428a819f03150ab600e838d00e1067e1cd8095056a067a07bc01d071a00bc10785c50b8e03dc0a1d03f207219340a1801081ef15dc2b781ad01ee14541a38606835706ac0f24229894e0362112c2250d1a0ab2106c4a501b108062ce822881b3254c06c876105e60b5452588e505d608345578ab10402283426b89ad02ae21ea100c28320ca080416642f38ec203641068aaf0a8e0b545258717155a11d414f85c70f9a154c50682bb05e60c044d6447585aa292c3b085e90e2e2ab406c85051552122455543858b0e177216ac20d155e151c1b189ad0eba28341448ab1041a2abc26582d50bbe1ebc34d84f708ea0b9c3f483848ebb083416a82f70eba1782106c953041a2ab438bc87b03c219e4558437585e20c6a106c20d0a2e1d82106c9530ee6168426685870e2e0834472853710821bc415581d503d20dd4548825f153600543b743758ee60f8c1ba905714190dd62d085870b8e0a24274420d8ee608dc3b685a1099a195c3e7836d083208341ba4773935a1dcc472887b0dea254a3b9c9ad0ee6145c8368ab28ee726b4266884103aa1b8c4a9476f89162aa23b6ca91092e2a6a06cc0d915351d8e0ed86ce84fb0e3c13e4761839a2aca3aec54115611c660f481e7006101ee072807a8e231514480894903b623721c0c5c707021c4220bc719082d07fe10181fe8cbf028432f475b93d212444e6475988c627cc3abc54106ae17823a8c5eb0be51d2e43e849110f11d1e7468e91073a34823a1c521012908a628b82288e7f1bf43cd410d8cae043439a46a385da14e405586a28e7314dc3a747358de200c40f4823881470ba43a8807701460982268c53709a2079c11845e58b8a033223bc49f0bbd0d262f288aa817711dc05d820306920ac2393c4991615097e1b3836d04bd1c8e13b85291d3d1c86588849116791c7e451849111251c660f081dd1165057e44b848902bd17ee07f831f0c9d0d4e3f183530a59028e05180dc8a331c6447b84990f39116e26c85fb0922116c0ee851888b7116c0f086c68a33078c41b426184c209940e18518865f17442ec833486170bac185832e8dff25ec248896a821f0bac08743f983b21bfc1fc44af89b21fdc1af84ae8e3312443cc471594d2124454047118512030a2a2c4d90a891c362a0819c8e1704c431c46d1a0720e8a087c10f014d0b4e01782d28d9741941009046895f0d6c55140ef81de10ba119c5c5095e108c1528011084240ca010c23300411906017820e8c7f16f44094307860e190431f44b58d9612d2347c2151049141617685048c5f0acc317432b8b0e0cac2bb85da8cfb19f40084519860e08d2225c68f0895035628c80d489271b44249470991fa12444894707876e1a1a36ec5eb0db91bb63768ea28e0b0dac00a40cb811e022c06588da8c83091c242449391ee124c476405180a21902381c70313b2165c4f847038b32166c5914495903e125459e46f99622126440f435995ee2c3c1c18aa6808b0d6402246e7892228e2372c9ff092227e236fc49714451b6e56b849715ed1aee36f86bb0db51b7e7918d5b073e3c92322c645027d1aee1d0839b1ab91a5618082fb13ed0c3e2a0830e86b3) (ReplayFast.packedGroup 6 0x13c403782eb05860094050865f0a3e0d541c6816e80e303fc01081db00de0bac11b81cd026a0b0c050851f1f4e308202dc4f1004201bc29a87670c9e0dfc04a805583ba1b3a012c5e90a3a0f42010c0b301fa01bc04e802500e2016c37080210ad6173c15c80ab0a720bac185805505ae0f4c03b86d680ab098419640218dc201bc04e80250f3e1714038805b01560084175809b0afa15fc2b881cf038e08d43cd87ad00ee056402a80c307c1026e037802500b601c429c80ab013a0ae4370879f0136008405980a301b6031c0cf83f90b420dea051c06f004a016c038809d05721b8429c82eb0966028c0aa82d6813b03ec04e40fd839a04d207dc0b3039a1d6c07e808d01f6040e0a0904a81fb01bc0ad80fb80de01c402d802505d612ca05ac6e71449016e02d80b3816601c401285e90b0a01bc175852f0b8a047447c870908b619e2059c06f00e200942f2802106fe17ec0af4071804a124c27885c500de0bac05985e90e62156434e861d0cf20784304402580e20094059c1cd0b5901c60128071039a01bc05a8135016601ba05ac08d02c21bfa046ca29092228f2038c02500b7073447f84911229009601286a90d8e01bc24980a100e2016c0ea845b11f214d4208841f0119016e03780a120ae01c2012c09d00de0094059806f013a009437080b5001e051c169805b00620bb402a405b80de009400780b503aa016c0e181c1038a1e6c428831301be192c33c868281bf167c157405b80de009402d80b58dfa115202dc06f0166016c0ea800f016903362ca8624816b1b8c0ce867912ed02ce176815b0965016e2ca8491053a11ec02d862514d1016e14e849108f60c6a012c06f019a156429b80df0d02009419385d3015a0bc4059805b0cda1a72012c0df0d0203342ac81050b8a01bc29e86e10b0a03ec05a822f004a00741a18345068218bc2d7859d0b620c5416d864904260a8205ac0b500dd03ee06f868100de03ec05ac41b093e02d207dc0df019a1564082806f0dc208bc07e802586e21d54052802501f503f62ba85810b8a16141a083930951037e066855900de1b8406f857f051a03f429b84a1055503f63708105045e10aa07dc2ed014a07a439c40df8b0a167c06f810505da03f40ac810301f61c12082c4d10de214742b3410383ce07a438240fd8b3e0bb42c280fd03ce061c1a7801481fb16142cf80df0a6e171407e866509d2147437883c30ed503f6176801b01f7029439c40df85da056c1448f6b00560d3c115870503d2014c4b440cd8c12033430e806f01be13b4079818d05e2189434e40f381e61b7c50c40f389221b0206fc1e10abe0a52066c6090d02152c30e40b5943a18aa059c30105f61b9204ec52f00de13c4007837f05da02ac29c864f0a82138c10e826303aa19e204dc6d108aa3f243cd40958c0a1a5a046c911092223ea038c8cd0922233a037c08d00e214440e688150a06171422e865500de1dc40668519044e1552037c06f06c612f2038c07108ba14d42c381cd102a17a440587cb0a061714066851900de12f41438654811b150432a407180e21dc403784bd0bf20bec22e85350dc609a40ea84110c5101be037807080e707b413b8e9e80df01bc28885550caa19e40f085f880df155428185c500de117429a82c30ee203ec0468657012a18a413482f10fba17e414482dd00e6057439a8518812b14d42cf85850b8a0c9c19d84cd06da097c2c180150c4e1972046c5850a061714037845d0a6a176c161859f0a2e16d42db862904d20bc43ee8289044a059a037c5f9011a146417287cb1e9601ba046c06f00e61552021c1db008501ce0ed845d07c6010e120848105360c6c18e828503220544248804280df1dc417482e300de1f2c2aa828309021462038c1cd102901be17585f880d72504248894680c7167417c405f89322a9a020c577001e14dc020884105560da402f81df03e601c202fc5cd012a01347e540418082018c121805e80c7171c02082570b9a15ec2bb856f0af214dc15a83690d8a018c13283e9170d018e1228070808315dc13685cd001e14dc020826307ea02d2020c00f0082077c02fc1af00e10106273800f07c6148c82483bf035e06b409781f5031605940b78063080a010413583c102c5003e2c382ed004212cc00782a70e5e19ac11a873e801f008439f800f0b9218e417684b301fa0234055858700be1c641b380730aa2119c16c83970205017e22a80210df9003e2e4863905da12cc07e808d004202ac2c385730aea15c4136805f00d6115411c89690b5e141c1b48367006208ac0e4806f02aa01dc27f83b90a4e0e242de81cd0242118c16087590dda3c342268db51c5a35340078ebe80ef053c158406f80be0bb4259808d0c7203f42b8826d00d625a41b380310456115401088511ef901ae02f863905da12cc07e808d01561c641b380730aa201ac1cb8f7c80d718e417684b301fa023438c86570b5e00840a982670bd9017e39f802180d619d431c82ed096603f438c810d09ce06bc2a884090a6e161c010851d0752043c0384021815601ac33a863905da12cc07e871900e607a40f3810d09ce15440828141035e102427285870a6e008419d83b7084a154c02f809b05ae068408f813d12ba06b42a081d680bf18e417684b301fa1e6c09f83a50e3a168c2c182d9052500862a8834705da)))) (q (q (q (ReplayFast.packedGroup 6 0x1e44225402b81561bda011c5a50bc1002e22880d88013018402e821a800300042d4858b00030684000868b09321d22000c0010012183c35f400980020214041800b0012056c3bf8023009203042a08d928047002c00480210102029404f802309560592004c00100121da2005c00103361c02004c195000300842c28169016e002405f80850112021c25c85e700020bb4005872f06fa01dc126802b1cb205e46f58e7b011a019c76d8399006e06c469c863d07660e441ef8ed88057002c2c285e70e5e0a942c285e700161cbc1e482ed06fa09340428087005602ec23e84ad0716383472b8087010a0fb431184690aa6396c72e844f061e125c39640bb8bce131423483ec80ef16142f3800b0e5e01dc342894d01760a944a6407780ee022404182ed00160df41238dac80ef0bb4005837d048e021404180771b1102362f3800b011901de00585850bce1cbc03b815b054901de03b80bb88fa18b2046c469035d01de1cb81988017002c33585c7046a1422000c0890106021c000800b20a60f12000c19f0001019e2f386d500cd000608080bb01fe10a423485e7097205a426287c9023605e400083bb025a3d5a000c39900ee000405f80890106366c0468ce6823711a421487c90bb20624395861f0032179c26281a5071604da080c0ff017611a42f3837d0842131408d817b02fa06940808137077612dc23e8190820304041c5411b8bce11a426282e70c46046c0bf872b0c3e006409b81a90715046e2ff80850106021c6c38049045a046c6c28d9309ea36341d58d9081ff108c05dc14b08da06e42f385850106021c0da80bb01fe07040d9823f0d71070639987290d62071438740ff810a020c1f18497091a0dbc35a87450e261cf40f1835b02b639440f78d8a8177179c04285f300c617fc0e0849701fe1cec389874902b602ec1c1853f0aa639b20e0c083010e08fc35840ff891a1c6c3a987650706165c29f80fe836b11b40dc837d036a022404186ef0dd21bcc24b84570dd60fac1fb8dc68373179c173818f0c5a127c0e081b50dde1ba437984570372018c37d81c586ba111a0e0c6af0d6e1aac353859b0c2906e617386e90de6021404185ff03f20e0c6e1817d1cd5067e091819e835f161414f872f035e1d242df8744835f125c38787330fda1cda0d0c089010e14c20cfc6d3004206d438085c7033e142c350877503c219e43bf419f8106021c35f86a103b608ea0cdc1b50da50656245874c832302240418dc8831b199c1324031806209444294145828a3e2403f417785320b72091c2bf024505be18080ac82cf099431f825a824717a4091802082cb12b406e416390a20e8a0afc59d0b8105761808372815315ac0544071874201c207cc19501f1056609681b8815315e405441398bce048e19f846d031e131432283bb080204e400c821082070afc23682c6813b00840ac88550c6e05540c7862d108a127c1808103013a0bac50e8862813b18b4206846d031e061404e81f306fa191481d8122820721140ac810310a905660aa85850c6e1d2c2f3845305ce171c0d985f3018500362e2800d060505560e6887e82a30bac161413f827e030c2878845001e22ec0ed853520ae261c2e382e7039a26dc0a7c37d004104fe4d484971355030e06189b1039a2b1409ec18f0041030e061849f039a2b14106862d1579030e0cd80c3157a3ddc178813d149e073456282bf12e104f609e89b106462b0a09ec13f033604f401085e70b0a2a8414485c70916125c55b8a93031a1cbc186413f839a2b1209eca111586031c06c413b83c604d61208177053504be5bd8121997a0e74657411f952e2824470876312a1035e06b8aa6823b171c173837d0141018e28b8062821f188c010410d8f660a6a082c229157503f607e8f85040503f610184b101f903fe26584f681fb0d2c11840fb899e08c207bc309140903ce3de882f1042078c426406b8a8201aa04ec185009e03ac04e40db900a0e0c3f840c785ee1982061c4b9004102d60e681ed01ee1c8c01080b5018622e421d882c818709dc26e846b1d3a25ac22184e0816b07b407b82771d2e0b0448b897f0e4e206482b8b0b147e122c04a8b2c816709e419740a38a8e1504453409d87ee25b430f4037806e023603a9027040901de23e82ee80e300ec03a406f977e2ef42ed406b89920d4a012c49f14390086037808d004208dc050802507c601c403586e500861af2038c06f004208dc050802500e21a9404d807680d700940358f4b0d4901ae7a5806a813708842a082f70592157c2f0406b8042026c3b1806a8137009438a406b804a01aa046c0210c1202340ed861c811b187401084f100de0234340809520ae03ca04ac2e70512056c182408d80421bd43044025839a009202dc2210591009602d86ff00b6187403782eb004a17141618535011a016c010819d012a124441c805512ed02564b28055106d023602d806f004208dc05086bc80b700942e2806f05d6008411b805b0b0e025404685e9023a0284079408d804208dc03780a10119025602d80950e42008402d80950ec61c7a04ac06f004a17142c382eb004217a408e869d0ec6182202dc05b00de02540108237014202d43b1858e812b09d459a407791421244448407190ba124442c405b89ba0082012c02500b6057a012c15f01fa008411b807103da) (ReplayFast.packedGroup 6 0xe6427980130672010410b8c3d0a02321420283870cb6182c03a8c04808300e41cc84f3002601343008fc50bea0e1c0208405187a1404642404d873201e2020c1bb113500ee01685870b0a00ec2948ccc8077004c5af800100260e7c63a402d807a161c2c283ab0a5100a60098c810b0e16142904027804e00a4009802d07563202016c02d007600f60098c80807700a42c38585076e148401d8113003a04dc2c3814703da19dc00985690aca15b42eb85cf0b0a1754400855b021614540c681c30f36103c07584310c6a06fc15b88ac80770074009803b024a2f3201dc013175a16142c3801d0a4213cc01483b7026e161c0a38013007631cc0098c7b05520a742c381ed046e004c6028c3d00e2180430185f52022045401e8c57212e2e3201dc0130bae173c2c282c1034e0cc2016c01316bd00a60008899025e161c20582d31ecd009e02c80130b0e175c2ea81ed05a6153c1bb83f5031900760098c6c802f224c1af88888027009c2c385850a52009c016801d0026005c5bd8029010e058a00ec013004e15a42b2803b008210645bd801d1ea900ee295802d8026009c00085870b0a00b42928b7b01da013403f8caf003a080c65e839b199a04cc64a402d8082004c01384eb16f603b43fa401380ca009c078840b085e03c413c858700ca009c1fd82d3113216140ec80010f2a017c6668471186e17541fc866f18ce06f460d80e5097e333c0c98cc507fe00ec19b801d005a102c02e85d70b9e1544088806f18ce32540958bdd01ea004c156855719a9019601380010b0e175c2e785850baa2264090836f07ea0f8c5cf8cbd192a0e7c6668471097e12e40988ccf1836222c037405f874232ba01dc03b007230aa020c899004f010400bc017011e009c045820b0ce5010601081cd0b9e161423585ef0101002e2a08b3e80030104091809500be0104000800b004201940c78085013a002403386e30f69017e02f80958002002c04e806720ad017e02f80210082063c042c00b0002027403386e3130d017e0208021031e017a033c065008207540f084110185017e0008041001600842f380650b0a017c06185dd00ce152c04e4067827622ea02fc02101fe0102000c0010042010402f818f1365017e000805f14a1002e0058095124224f402fc041008f0084012c0250c59002e00089570082167404240098b8e019a000c0d7000205bc000800b00ca010400488cb131a144c46a400980020194020811b08ca0a740328041013a0f6c05680c305e2117c007800d07510006000800b0012232c45d805f11aa1e5c0328041008e054202fc00b0002002420f88ca808f151c27980410b8a1f341e3841f05762352004c547000213cc03280410b0a002402f82ed0bb6154c0d680470719017e03280410b0a008402f898708b2107c2e28809132d017e0c78040801303dc0204001801601940208585131a000446a80f70bb9000604e85470b22010413482f105fe0bf41ed8321063a04fc1448001052e158406884f8800312ec004817500be13ec10d84030001017e14480d10081002e2c880410016151c06b805f09ba04fc2f08289013a0bc4068865880bf035c005805f013a01040a481db027e194c14a865904d227d413f81f705e2130202fc0d70a8e16443a0809d00be010a06bc00b008204f449040d183ee037a005c09d0b2207f42a380d109f60c842b0800b054501960328095827a0102032c065033a019449080d700ca0c8c49e4065812a030c29a80d700ca291c24b80ba80cb17642e580950186174439880d9092e238c04e85d90b96025406180d9092e123429a85d10e62076c03240d98bb217442e5809501861cc40208535152e0c8c09f809d023e0a2434d8a95057a080204ac0d9082e10ec04e406591c6019454e90570dc6282c04a89aa81b3054c08280d882a714e454b8105863e027206cc4971549035e0918041839a010202fc4971415010602f87f1020a284c0208a5301ae036456485930646150401189b6820b01047a58a5281af120c55d404181ae0104010408785723252020c959020a284c2f58ac902a623ac0aa850500822aec2468a9880a301042f585050a7a1214028808682ab027418f80c282a71d8c0aa414f8b2a0c043124105866626dc082859505e211ba082c971013a121419989b70bd601244ac87250b2a1bd447582d70daa2b242d581050b1904fe09f89208297052c067411b8b8e046a0a5c13d13aa052c53883231641052e09180cf839a033a05dc0bb039a04f45354101827a02ee0808a67133602ec0fe88668177040453380bb1492266c2cc854712e6297a08dc2e5029d040605f80210bce0404532858510ce29a44cd859501762924264875f14aa046c11388d68237046423d86248203008407fc5170b3a0ed207bc5e7004102ee0e68a6b017614744cd8a5f0b3603dc01086230d92299c2ba8571015a25e4178847b0bbe129c5308781085903de2a08a68817702ec05fc1cd14d502ee05d810f14cd02ee532894107b6219a05bc69f123d0106020850a802b0a241708171005e0052046c7d30ec61e4a000c00105a9004e00080128113048c29040878a6e010433e40858a660082041c537070901de03b880c8103108c220407789322bfa033c2e706f901866998d6d09ea35da024c2eb0612054c07b8183030a170c33188f2806f)) (q (ReplayFast.packedGroup 6 0x8424582eb002500a63a082f70abe016a009c075004d001e072804500420404011811f01b6133401d85c5005201e4136800709320274191831b00da0bc417b85a10026025a003c0bf06460c6c06c82f1000e046a014c06f0932035c01480ec80df00840808023023e14d41f180fb010a0234021806f0139040608f80210846011433c81e100021f8c1ae80ec81cb040424c806081b7039404c8527019e154c0fc8f3d024a126406d40e588460082071c87112962a0c18f8a8881bf0a0c14080c280af0f64019404580ae038c06f804501ca043617d831a81c704bc095802701c601140728497021a0fc483d82f7008a0c6c072412f81c604bc0ce907b02c2125c086412f8256009c0ad80e3092e137c086412b8916038a011c1cd004502360e6808c81b7073406d4127839a0d22092c1cd06b104860e686da823f073421a4099839a026208ec1cd08c5046e0e68646823307345034117839a2b5208ac1cd1381044e0e688f0822307344af410d839a2bb2085c1cd14b904160e68ae2820307343c940fb839a1e8207cc1cd129d03de0e6893a81eb073449840ed839a25aa072c1cd1519038e0e68b1081bf07344f940d9839a273206bc1cd11fd03460e688de819b073450f40c5839a234a061c1cd132902e60e68a2881570734464409d839a1f9204bc1cd0fa5024e0e68860811f0734444408b839a2412044c1cd1171021e0e6882c810b07343d8407d839a20fa03dc1cd10e901b60e687c480c307344494045839a1be400281cd008a29140ce8283123612044554057839a1be2022c1cd008a2cf417185c71236067402b80610ea22bb424d881f06ca1bd44f94061839a1be40e68045167a17ac2e3807100a214ea02bc1cd115501460e680930cf6008a022c1cd0972028424a403f8a6a0d9c07d403985ea009a01bc41b004d002e2a3800a806b1b8c82b810c806707fc000402983b604d200bc2e7030e0f72003c5a10025001601080038206000c0028029000e07340224007800a000c014836f0bd6040c25c823705d605a418c85291d1e32c405c80570c76404400386f71b82038c04b803f006a3abc0ac8d6a800f095477a4005800617ac29b850b001e1414037803700a2027c0528005203210ba002c2b90289000e2358687000608cc28540038006108c0818007039a0012003c1cd0046230c0f08016800b008c33c86d8800717ac211846b0d0e16cc1cc84b9046e05a418c808b017218f431d8ff5204a3f44030806d000a07ec166807b00ae142c0198007000600e403e83b106ee00bc169820f1b420954411407d87320c640438089075613cc03e8eab008e36f203ec33d070e031403e8ead008e36fa03ec2a5079e11cc23e82d3029a3942030c16909720c6404580b90c763f4431e8ff508d61a1c16385b308460e642f58061010a01f4043850b01120eac2798d67067a35a4152817308e611f468280f91a2901861cc8f810d5a0ec41d38d6d1ade0cf427982150aa60182045c46b058e12e40b483190116023c7c083b11a49023e03e8d1e81170e6411b8169000a07ec02b808b1b2e095473e408b82d208dc1cc81fb0762367412a8e82810f08dc7478d6b03f60b346e08039008e3aba03ec12d00fa049c1d684011bf638f47988e8f1e6a045c44a80b8810b062c658807d0801012622b80008047021c042804900462a1a024c2530092245c18c808b13da25fc37a88a4809301241294087804e122c58540498bd6021c02e804916861ddc18c808b011e27b404ac2f10199023e2f5848512e20b5c12a86710da9022e543808b150e245c4bf8b4306ca28fc3b188a48117022c043c087147d022e2f5830700b9021e5a1897f029e27b415c82eb12e20bc43654081942e009a011c08100460216393881880472c7c5a185930646150401189ec81030c6413d831a80f314e402b4015802a29bc4a1802d10d10056359894310d21a4c29a8a73002a003c08e88d90ec627ea00ac1cd14e9004e009801480ef004c351407580261b72038c0130c8501be009899080cb004c3974063802609ba02ec0130bb9015e0098808808f004c12c402b8026176a014c0130bd60ba429c803d00561cbc05584df0dba015c33581f10e9d009e0328047004e0174014899d0bee29dc2f3846d0c5a018c24f85950c6629ea02ec065008e29e40328047004e0174000810106ba2514023806510d6019e0f084e080cb048c013405d808e009c01086230246019c53d4047808e01940148928808f009c023805c80cf0f54316405d804e04f402e802d1095017602e806580420094013405d8052017401380210bce11b43168063093e0c844ef405d93ba00a6010818f004f07342208013004e0174596800f0a6a00a42e380a10c8629f448683e312ea010c44e4029921a2ccc51b802912e9017e173836080bb25d4016889c804f07342478021031e1a640238026809b0d740004027804e1942020c2e50e6100f6009811880770734247402d83c210ea014c7631139009e09181cd00ed007603580928027009c00e812d005a00a400980270bae173c2ea83bb075a32f45ee88af00dd00b601480270776009c0938c94802700740138013026631ea013c027002600a41db8c808053226401e4027804e004c611801316be00b40098c750076004c01483b1190100a6014802d0076004c1de8c730072) (ReplayFast.packedGroup 6 0x40609c800280e7004c03940fb8026087a07bc01310a103d612e800281e3004c2a240cb8026032a076c013075d03ae14f800281d3004c30940e78716000a06fc0131245037600987f881b7004c38840d980260e3a06bc01308f50356009842c81a70df400140d18c5a000a067c61b0005033615e8002818f11b400140c585f2000a061c5b7000503062f38002817f167400140bd8026210a05dc013150902e600987e0816b004c4cc40b3802621ba058c0130d2102ae00980ba8153004c43240a5802624fa050c01314b5027e0098788813b004c188409b8026252a04cc0131061025e0098948812b004c439409380262a0a048c5170005023e28d80028117004c48f408980262682043c01310e1020e28e800280fb16e4001407b802622c203cc01304f901c6087800280d700b403184dd105222442a0806b00be2202037c0250ff9018e012878c80c300943dc40158026005202ac2e7010a088a01dc01300750116134892c807712643d140378026234420a4031802602ec17d892480531e9c012c021004e00a40128924805300a4012c0130006009405d40298006004c0138849017600a44e380ff139209a423d8031117a126c02140318006179c04140298006009c42485e7027613b445e898b007a19fa013c13d0005008e0b5816c803f16442c9814a80170784005401989321ea2009c1230005001e0428778800b1e240f087de8007001400980890052001407680630006001a009c03b000b001c0098005004d004e0138013003e000c01b801900da0182009c055008a004c83280928027009c0378763063e035c0118497002614d4018406f818a01b60ed829a80ab009c00c8020809f217c01c4027800e013c05d802700f1013e0138055009e3d2c036404f85ce0a24022804f0242150408b85930916178404285fc80db02e424b80cc80c7125c088405b809a136a013c02700b6058401d405b808a009c001805b00c60344063808a80c701143b1802880b701ec04d8086804f000c08c80f7004e03141f180430125009e0078023000603dc05c8379001e008c001806301ed000e001802680ab0154022805b004e000c022806d0646125c08a406d804e000c03c405b81760c8c06c405580aa02ec03680d880ab015406f806f023a01c418d80d100b60112038c06f00aa01c40b08079892e042a038c06f00aa4194083898902820b2a037c119018601b6191804480ab01b407b802700060152030c061092e023a036c0f50e1a0572031c1e10125017e264852d07ca1f8a029c7bf143a1f7a018c113011e04443b180cc804f009c2458030807300e4262405183a208f201cc6d509a9000e2e8800300a100de0018037022600e401385d100a100fe7c2803e8073000c24580d6806f000c043803901a209dc02982c1006e0b9c00b805f051e083c77184c31ff6100202fc37505b9014e144800300720344027c2e706360bc4246808505b900e6022800306ca02ac04a8003004217ac02881130b8e01c4173833101e21f2401bc48d010900c6013800301ae01842e3802100e202ec246804301d9009e042800305ce009c2be857f0ae2018a013c01f00620b9c0018037004e036c2c0818505ba3dac7b781ab01d2039c8218003017a0bc42e38071016a127c00180a90132049c0e98ea0806f007c01885c700e20b9c00180370072072c0c2805305ce065c7b981e4806f007c018800305ce160403e8f6b1ede184418b81291ee6008c0c283ef046100c61738003012e00e40138581017e3dac0cb8184803f0284001c003010a12342458045009e008c00e81168007137c03682e7030a017c001801f014a027c0188097011a0372018c037007201f4018405f80f2017c03c8085016211841ab80b305e201bc013849f0bc501be0598079010a02c420e8461008a0efc04883c901821ebc14c80cf013a104c03780370ae615f401889090a2902ce058804500f2021417382dd0b02036c03783bf0f5e033a058c5ed00ba01e404282e7016209340c240b1810a0b9c7b5858100a600e203cc04f004603ec035804480df0b9c23080db00720f240608619082600bc26985430969017e04284de809f013c007806c80a70b9c1f9404f809e007c17385c7010a014c39885ed011a025c0c2809f01b9013e17385c7000602c4042805308c21cc4069804f0826036c2c0807d00f20b7438c8031064a02940b3404f80a6000c042841d01a60b9c06e806f0532017c2c0857f05220a3c111804f0492036c15989688163000c00780fa80a702141738027006e00e4048857d069a14dc018871900a608c2054c2e7010a16047b5857301423dbc05e80970aae03540544027810a009a036c48d0916045a00cc0190246001a00cc1070bd61bdc17586750006060c075806d01663dfc00c8267016102ce08181070dee17ac00182eb016613bc15c848505e21d5c02240b3866a00ac0748255016503ee244848d020900a6386802880030e7c00040f987360002072c3830001009e16f802681b70b6c01340bf87a6009a04ec3d7004d025e2558026811b12b4013408582b6009a03ec43d004d01e621f802680eb1714013406f85c605da036c1a3028500ee00380450076008c076849700d6044201dc03b00ab044424b80ec8077003c0034029808a03dc076802901f201f402a84970046044429a8013800e))) (q (q (ReplayFast.packedGroup 6 0x2ea008c027138d002e0138017000a002c04880128017009c0088005001624ac1b1854712fa002c0088091004e043449540138016008c18d401180221c34014800b06360bdc49a819d003a017c4ad4011800a030c03e870d0042043c24f85df003e1574082805a8017002c0388099005e026a006c0830009002e0058097013200140488011001a086a008c00b012e026400280910136004410b85490339004604c800b012e00140488219001b009c05b400b8156013400580f109c1002e00580050106024404d819d09960054104400b812e02ac0ce800b009a1f8a005c19d012e02ac00280c3011e1504005809b04d2131c3e182f1014a0efc00885390055002e05582ed007500260138009000a030c00680ab0026036c04880870932027c13480e90cf6002a009c0bd0b2a02ac00280190166126400985e10a820252009c09f01860bc407485c7012a004c2a0806909fa015200cc0bd0186024429b8087015a0174074400d80120014086800d003221340488269109d006606184d901e6212401080250916126424b808d0f0a01dc423400d9092030c0748019001a03ca00cc091109e005e1ea8024801b125c01e884680130034371800d002e001400c80091075006641b800d002e0bec0028269107a023c09040098122002200bc0b101560084245849701a202a40468266801b0034013882e801b005c00684ef000a01f414d844508923a741e58ef0802f00340558063109220a441b905710b20b9c1448050801b0014061800d002e415c00c803d0062125c44780af112100c64428679110d006636188590916126403a811c802f20dc2458499092e01d409187828027027c03280a8801b008400280c30a6e003402e806309321e0c82b8786801b00140488083001e03ac2a980a30be2009c00640058042004c0608019000a07540138017006200f408d867e8063009c01a4017820615bc0608047017e011403282ed05a6062448780cd0231004e00c800503aa009c00b8035000a040c05f8f8500961a2406380c101a21b54018808d04ce06dc1b88012806300142dd80d101ce006408180bf1f0a012c0f68571018e03040ea8039034a00c4083829a8063031c0c080e10f9d005e06380c1000a00dc0188017009e0212018c005020602fc01382f10032075401886e3053609a40894037800a040c05f8f85009642540f58807006200141e684ef018e3c0c2228df08063040c05f802700c1006600280270042031c08180bf0ae2015c1788031006e008c03980411f0a012c0f59095100e006402486208097012c02c811880830014010805705e2009c01b8073020615bc060804080e7040c2b88575017e07b4169820703860404334811880af009c286870d0bc10116081856f01d5009606880208037125c050400b892e02a2002c0270042030408180bf000a002c00d8031006e008c0128497008a02940a4803d00f5011626c8027020602fc011803701820bec21c803d0f7a18c2012c0270042040c05f80050036008c0058025005f009c04581570339009600280270036008417d80b51255008e49682fb0135006e0028021020602fc0138045015a0c6c04d400b800a008408180bf004e20bc04c80098a2620f2002c021020615d4013800505e20024074800b0916001c24c8114801702ac17d8848801300140048027001600b406f400b800a0bc40048021020615d4060800b019600f446380d1034a103408180bf018e030401381b7090e03bc00d400b8012008408180bf018e009c27780230036033439589330015006e4128213003600bc1bb805680170024005402389de040c05f80270d1e0334211842700fe008c005c00b004a01ca011c2e7014d002e27780cd00e604246f840058012008408180bf018e0304013800b0192001404e8079007a1a3c066804f0102042c24c8072800b040c2b780bf0182009c7548023007a019406780d7000a0b3c08480cd1be9032601081030b1202fc05185e0801700240108103017e044408180bf0016032c06480cf059e3bb407d80f712a9033e01382148193040c05f80c70182009c04e80d900f203b434780cd021e013c0d580810191008e2778eec8017009c08180bf09de1a3c39580cd0ade154c29d80d300463aa40058f2e8047009c04e82d105ce008c03940098042040c2b880bf018e0304013884101ea13bc7c080090d1e0442004c0210182031c067853500120bec05ac0c1018e033c29a81030b12009c07f80d10a8e11da004c2f1020615d401380ab092e122c06a80b5000e0022024c11703f20124072406181560184289803281af027406b8553061e3cba091c065106903fe01080ff0246125c4de4123804203fc4e440af8a82017a039c0af00e5048602684e0823f030401e411d80ca1e1a072c0e51e710056072801482030164125401f803e177a066c12d0201030e061810080fb01f4080406b805201ac03740058202001406681e10f7e0c8c40b411b8dc6188208cc0c700ad045e0418978822b1e1417d809e822724b408487c08223028c00f85e08203040401040e78352039a087c0c10989042e01282690ffd03160608020806700943ff4013885603bc0608033017e0312002c0130009038e00980e280a7004c029400980261a52001c009000502de00980b681ff03fc001410582be000a081c3b50005) (ReplayFast.packedGroup 3 0x2009c011004e001c002809100120c6c00b803300160bec089806d11890006002807d1dd63ba407c80011dce3e0469e40118042009c00380050122005c08f80dd0635001e00f800900220054009848b092e008c03a800b00260c6c1789065052e0a6c021827f000e1fec00e8a1a8047122c08380810636009c06f40118042007c002807d0026043c24f8a1d0021007e005802d001100760628064802b005400e8027000a01f401080c5098a127c029401d802a126403740158016002403581e10241004e0048005002602ac00b8015009a023c0714019893202e200ac00b00ce004e01380890b2a0084068849f0b1a)) (q (ReplayFast.packedGroup 2 0x140498027021a27aa002c02d0015000e0068001800e00140488017002202ac00980190042001c29a8027000a024400b800f000613bc06e809d01fa0002009c007000a024400b8011003602aa008c10d0022009c003801701fd004600380270042001404880170a6a0044277803f0406004c00180dd013a) (ReplayFast.packedGroup 0 0x201c400180170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27187 : (runProg 6 (evenMask 217) (s27187,get4 s27187 0) p27187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h87 h90 h104 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u184 := (R (R u56 (R (R (R (R Z2904 u24 24) u40 40) u52 52) u54 54) 56) u64 64)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s27187 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5017 u106 106) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z5515,Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z6300 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7156 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z194,(R (R Z5138 u84 84) u106 106),Z194,Z194⟩,⟨(R u57 Z1239 57),(R Z5634 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u110 110),(R (R Z6526 u24 24) u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z4062,(R (R Z7440 u24 24) u80 80),Z4062,Z4062⟩⟩,⟨⟨(R u65 Z424 65),(R Z5277 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1566 63),(R Z5768 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2646,(R Z6753 u24 24),Z2646,Z2646⟩,⟨Z4415,(R Z7727 u24 24),Z4415,Z4415⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5408 u90 90) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1770,Z6032,Z1770,Z1770⟩,⟨(R u121 Z2963 121),(R Z6906 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5058 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5543 u106 106),Z1032,Z1032⟩,⟨(R u104 Z2061 104),Z6356,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨Z288,(R (R Z5174 u84 84) u117 117),Z288,Z288⟩,⟨Z1358,(R Z5666 u106 106),Z1358,Z1358⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨(R Z4183 u84 84),(R Z7521 u24 24),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨(R Z545 u107 107),(R Z5315 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1637,(R (R Z5807 u107 107) u117 117),Z1637,Z1637⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6789 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4494,(R (R Z7764 u28 28) u52 52),Z4494,Z4494⟩⟩,⟨⟨(R u71 Z742 71),Z5437,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,⟨(R u121 Z3059 121),(R Z6957 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5088 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R Z5577 u117 117),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6412 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z309 7),Z5215,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5691,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2488 104),Z6652,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨(R Z4254 u90 90),(R Z7590 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨Z599,(R (R Z5342 u90 90) u106 106),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5855,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6832 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4564 u106 106)⟩,⟨⟨(R u65 Z840 65),Z5462,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z6168,Z1874,Z1874⟩,⟨Z3121,(R Z7014 u52 52),Z3121,Z3121⟩,Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R Z5609 u106 106),Z1126,Z1126⟩,⟨Z2253,Z6468,Z2253,Z2253⟩,⟨Z3644,(R Z7349 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z335 7),Z5247,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1498,(R Z5734 u117 117),Z1498,Z1498⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6719,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4353 u117 117),(R (R Z7694 u24 24) u28 28),(R Z4353 u117 117),(R Z4353 u117 117)⟩⟩,⟨⟨Z647,(R (R Z5374 u90 90) u106 106),Z647,Z647⟩,⟨Z1735,(R Z5988 u24 24),Z1735,Z1735⟩,⟨(R u57 Z2946 57),Z6853,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4632⟩,⟨⟨Z879,(R Z5484 u117 117),Z879,Z879⟩,⟨(R Z1923 u117 117),Z6232,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7092,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5031,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,Z5521,Z942,Z942⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6312 u28 28) u80 80),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3357,(R Z7168 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5643 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6536 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z4092,(R Z7454 u80 80),Z4092,Z4092⟩⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,⟨Z1582,(R (R Z5775 u106 106) u117 117),Z1582,Z1582⟩,⟨Z2658,Z6758,Z2658,Z2658⟩,⟨Z4450,(R Z7734 u28 28),Z4450,Z4450⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5420,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1790,Z6052,Z1790,Z1790⟩,⟨Z3018,(R Z6921 u24 24),Z3018,Z3018⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5063 u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5549 u106 106),Z1049,Z1049⟩,⟨(R u104 Z2074 104),Z6368,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3424,(R Z7245 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z292,(R Z5185 u84 84),Z292,Z292⟩,⟨Z1375,(R Z5672 u107 107),Z1375,Z1375⟩,⟨(R u63 Z2418 63),Z6604,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z4198,(R Z7537 u52 52),Z4198,Z4198⟩⟩,⟨⟨(R u76 Z581 76),(R Z5319 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1650,Z5821,Z1650,Z1650⟩,⟨(R (R Z2718 u84 84) u120 120),Z6794,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4515 u106 106),Z7778,(R Z4515 u106 106),(R Z4515 u106 106)⟩⟩,⟨⟨(R u71 Z749 71),Z5443,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1849 104),Z6120,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6984 u24 24),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5092 u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R Z5588 u106 106),Z1108,Z1108⟩,⟨(R u46 Z2154 46),Z6422,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3505,(R Z7290 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z317 7),Z5220,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5703 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4286 u90 90),(R Z7603 u52 52),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩,⟨⟨Z618,(R Z5346 u90 90),Z618,Z618⟩,⟨(R u65 Z1700 65),Z5956,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2836 63),(R (R Z6837 u24 24) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5468 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,⟨(R u126 Z3195 126),(R Z7025 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5118 u84 84) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,(R Z6488 u52 52),Z2285,Z2285⟩,⟨Z3661,Z7377,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z363 71),Z5251,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R Z5743 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2607,Z6728,Z2607,Z2607⟩,⟨Z4375,(R Z7698 u24 24),Z4375,Z4375⟩⟩,⟨⟨Z652,(R (R (R Z5378 u90 90) u106 106) u117 117),Z652,Z652⟩,⟨Z1750,Z5998,Z1750,Z1750⟩,⟨(R u121 Z2951 121),Z6857,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4643⟩,⟨⟨Z909,Z5492,Z909,Z909⟩,⟨(R u104 Z1951 104),Z6248,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3303 126),(R Z7105 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4992 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5037,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5526,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),(R Z6322 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5654 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6556 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R Z4140 u84 84),(R Z7470 u80 80),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5293,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5784 u106 106) u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2663,(R Z6768 u24 24),Z2663,Z2663⟩,⟨(R Z4474 u106 106),(R Z7741 u28 28),(R Z4474 u106 106),(R Z4474 u106 106)⟩⟩,⟨⟨(R u7 Z713 7),Z5426,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z6064 u28 28),Z1814,Z1814⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6930 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5075 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5559,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6376,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3441,(R Z7250 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z296,(R Z5195 u90 90),Z296,Z296⟩,⟨Z1390,(R (R Z5676 u107 107) u117 117),Z1390,Z1390⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6624 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z4211,Z7548,Z4211,Z4211⟩⟩,⟨⟨(R u76 Z588 76),(R Z5325 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1656 u80 80),Z5830,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6808 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4530,(R Z7801 u52 52),Z4530,Z4530⟩⟩,⟨⟨(R Z780 u12 12),Z5448,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 Z1856 104),Z6136,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3104,(R Z6989 u24 24),Z3104,Z3104⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5098 u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z5593,Z1115,Z1115⟩,⟨Z2207,Z6440,Z2207,Z2207⟩,⟨Z3522,Z7312,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z322 71),Z5229,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1476,(R Z5712 u106 106),Z1476,Z1476⟩,⟨(R u121 Z2542 121),(R Z6704 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4306 u90 90),(R Z7616 u52 52),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩,⟨⟨Z625,(R Z5352 u90 90),Z625,Z625⟩,⟨Z1706,Z5964,Z1706,Z1706⟩,⟨(R u63 Z2842 63),(R Z6841 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4590 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5474 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z6196 u28 28),Z1897,Z1897⟩,⟨(R u126 Z3201 126),Z7050,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5122 u84 84),Z160,Z160⟩,⟨(R u7 Z1149 7),(R Z5620 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6500 u24 24),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3742,(R Z7404 u80 80),Z3742,Z3742⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5266,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1553,(R (R Z5754 u106 106) u107 107),Z1553,Z1553⟩,⟨Z2612,(R Z6737 u24 24),Z2612,Z2612⟩,⟨(R Z4386 u107 107),(R Z7708 u24 24),(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩,⟨⟨Z657,(R Z5390 u90 90),Z657,Z657⟩,⟨(R Z1760 u106 106),Z6006,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2955 121),Z6878,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4668⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5501,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,Z6264,Z1960,Z1960⟩,⟨Z3318,(R (R Z7126 u24 24) u52 52),Z3318,Z3318⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5045,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),Z5535,(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148)⟩,⟨(R u71 Z2022 71),(R Z6340 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z269,(R Z5167 u84 84),Z269,Z269⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5661,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6572,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7514 u24 24),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R Z518 u12 12),Z5305,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,(R Z5796 u107 107),Z1606,Z1606⟩,⟨Z2695,(R Z6780 u80 80),Z2695,Z2695⟩,⟨Z4482,(R Z7750 u28 28),Z4482,Z4482⟩⟩,⟨⟨(R u7 Z720 7),Z5432,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6076,Z1818,Z1818⟩,⟨(R u57 Z3033 57),(R Z6939 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5081 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5566,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3469,Z7258,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z304 7),(R Z5206 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1426 76),(R Z5683 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z6640,Z2454,Z2454⟩,⟨Z4231,(R Z7584 u24 24),Z4231,Z4231⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5336 u90 90) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z6823,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4554 u106 106) u107 107),(R Z7828 u52 52),(R (R Z4554 u106 106) u107 107),(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨Z811,(R Z5454 u106 106),Z811,Z811⟩,⟨(R u104 Z1862 104),Z6148,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3117,(R Z6998 u28 28),Z3117,Z3117⟩,(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5105 u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5601,Z1121,Z1121⟩,⟨Z2245,(R Z6452 u24 24),Z2245,Z2245⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z329 71),(R Z5238 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1490,Z5725,Z1490,Z1490⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,⟨(R Z4334 u107 107),Z7661,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩,⟨⟨Z632,(R Z5361 u90 90),Z632,Z632⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6847 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4602 u107 107)⟩,⟨⟨Z868,(R Z5479 u107 107),Z868,Z868⟩,⟨Z1919,Z6212,Z1919,Z1919⟩,⟨(R u126 Z3208 126),(R Z7075 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5128 u84 84) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5626,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2304 46),(R Z6512 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3866,(R Z7427 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z398 1),(R Z5271 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,(R Z5761 u106 106),Z1558,Z1558⟩,⟨(R (R Z2635 u52 52) u179 179),Z6745,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4398,(R Z7714 u24 24),Z4398,Z4398⟩⟩,⟨⟨Z683,(R (R Z5399 u90 90) u117 117),Z683,Z683⟩,⟨(R Z1764 u106 106),Z6020,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2959 121),(R Z6890 u24 24),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4695 u117 117)⟩,⟨⟨Z919,(R Z5511 u106 106),Z919,Z919⟩,⟨(R Z1975 u110 110),Z6284,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,Z7149,Z3322,Z3322⟩,(R Z5013 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5019 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,Z5516,Z938,Z938⟩,⟨(R u7 Z1995 7),(R Z6304 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,Z7160,Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5141 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z5638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),(R (R Z6528 u24 24) u52 52),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z4078,(R (R (R Z7442 u24 24) u52 52) u80 80),Z4078,Z4078⟩⟩,⟨⟨(R u65 Z430 65),(R Z5278 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1568 63),(R Z5769 u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2647,(R Z6754 u28 28),Z2647,Z2647⟩,⟨Z4422,(R (R Z7728 u24 24) u52 52),Z4422,Z4422⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5410 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1773,Z6036,Z1773,Z1773⟩,⟨(R u121 Z2964 121),(R Z6915 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5059 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5544 u106 106),Z1044,Z1044⟩,⟨(R u104 Z2067 104),(R Z6358 u24 24),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3390,(R Z7240 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z289,(R Z5176 u84 84),Z289,Z289⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5667 u106 106),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u63 Z2404 63),(R Z6596 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z4191 u90 90),(R Z7522 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5316 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1639,(R Z5809 u107 107),Z1639,Z1639⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6790 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4506,Z7769,Z4506,Z4506⟩⟩,⟨⟨(R u71 Z745 71),Z5438,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1843 u40 40) u52 52) u164 164),Z6104,(R (R (R Z1843 u40 40) u52 52) u164 164),(R (R (R Z1843 u40 40) u52 52) u164 164)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6963,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5089 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5579,Z1103,Z1103⟩,⟨(R u46 Z2147 46),Z6416,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3498,(R Z7276 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z314 7),Z5216,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1447,(R Z5694 u117 117),Z1447,Z1447⟩,⟨(R u104 Z2497 104),Z6664,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z4266 u90 90),(R Z7594 u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z605,(R (R Z5343 u90 90) u107 107),Z605,Z605⟩,⟨(R u65 Z1694 65),(R Z5858 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2828 56),(R Z6833 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4566 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5465 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z6172,Z1876,Z1876⟩,⟨Z3123,Z7018,Z3123,Z3123⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5115 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R Z5610 u106 106),Z1127,Z1127⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3645,(R Z7355 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z336 7),(R Z5248 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1530 126),Z5736,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2589,(R Z6720 u24 24),Z2589,Z2589⟩,⟨(R Z4355 u117 117),(R (R (R Z7695 u24 24) u28 28) u52 52),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩,⟨⟨Z649,(R (R Z5375 u90 90) u106 106),Z649,Z649⟩,⟨Z1739,(R Z5990 u28 28),Z1739,Z1739⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6854 u52 52),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4633 u117 117)⟩,⟨⟨Z882,Z5486,Z882,Z882⟩,⟨Z1924,(R Z6236 u80 80),Z1924,Z1924⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7096 u24 24),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5032 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5522 u106 106),Z943,Z943⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6316 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3359,(R Z7170 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5149 u84 84) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z5645,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6542 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R Z4107 u117 117),(R Z7461 u80 80),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5288 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1585,(R Z5777 u106 106),Z1585,Z1585⟩,⟨Z2660,Z6761,Z2660,Z2660⟩,⟨Z4462,(R Z7737 u28 28),Z4462,Z4462⟩⟩,⟨⟨Z705,(R Z5421 u106 106),Z705,Z705⟩,⟨Z1791,Z6056,Z1791,Z1791⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6924,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5066 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R Z5551 u107 107),Z1054,Z1054⟩,⟨(R (R u104 Z2077 104) u120 120),Z6370,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3425,(R Z7247 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z293,(R (R Z5188 u84 84) u117 117),Z293,Z293⟩,⟨Z1384,(R Z5673 u107 107),Z1384,Z1384⟩,⟨Z2429,Z6614,Z2429,Z2429⟩,⟨Z4199,Z7539,Z4199,Z4199⟩⟩,⟨⟨(R u76 Z582 76),(R Z5321 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1653 u80 80),(R Z5824 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2735,(R Z6795 u24 24),Z2735,Z2735⟩,⟨(R Z4518 u107 107),(R Z7780 u52 52),(R Z4518 u107 107),(R Z4518 u107 107)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5444 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1850 104),Z6124,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6985 u24 24),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5094 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5589 u107 107),Z1110,Z1110⟩,⟨Z2194,Z6424,Z2194,Z2194⟩,⟨Z3517,(R Z7292 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z318 71),Z5223,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5709 u106 106),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6692,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4288 u90 90),Z7609,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩,⟨⟨Z620,(R Z5347 u90 90),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,(R Z6838 u24 24),Z2837,Z2837⟩,(R Z4582 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5469 u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6188,Z1888,Z1888⟩,⟨(R u126 Z3197 126),(R Z7042 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5119 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5615 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2286 76),Z6492,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3663,Z7379,Z3663,Z3663⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5256,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u126 Z1542 126),Z5745,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,Z6731,Z2608,Z2608⟩,⟨Z4379,(R Z7701 u24 24),Z4379,Z4379⟩⟩,⟨⟨Z653,(R (R Z5380 u90 90) u106 106),Z653,Z653⟩,⟨Z1754,Z6000,Z1754,Z1754⟩,⟨(R u121 Z2952 121),(R Z6861 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4650⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5494,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),(R Z6252 u24 24),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3306 126),Z7112,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4993 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5038 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5530,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6324 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3376,(R (R Z7191 u24 24) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z247,(R (R Z5155 u84 84) u106 106),Z247,Z247⟩,⟨(R Z1282 u90 90),Z5657,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6560 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R Z4142 u84 84),(R (R Z7472 u52 52) u80 80),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z493,(R Z5294 u117 117),Z493,Z493⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5789 u107 107),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2664,(R Z6769 u28 28),Z2664,Z2664⟩,⟨(R Z4475 u106 106),(R Z7744 u28 28),(R Z4475 u106 106),(R Z4475 u106 106)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5427 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),Z6068,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6931,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z5076 u84 84) u90 90),Z35,Z35⟩,⟨(R Z1074 u117 117),Z5561,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6380,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3443,(R Z7251 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z297,(R Z5196 u90 90),Z297,Z297⟩,⟨Z1391,(R Z5678 u107 107),Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z6628,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4214 u106 106),(R Z7550 u52 52),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5327 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1657 u80 80),(R Z5833 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6816 u52 52),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4531,Z7812,Z4531,Z4531⟩⟩,⟨⟨(R Z781 u12 12),Z5449,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u104 Z1857 104),Z6138,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3106,(R (R Z6990 u24 24) u52 52),Z3106,Z3106⟩,Z4952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5102 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5596,Z1116,Z1116⟩,⟨Z2242,(R Z6444 u52 52),Z2242,Z2242⟩,⟨Z3524,Z7313,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z324 71),Z5233,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1481,(R (R Z5713 u106 106) u117 117),Z1481,Z1481⟩,⟨(R u121 Z2547 121),Z6708,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4307 u90 90),(R Z7636 u24 24),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨Z628,(R (R Z5354 u90 90) u107 107),Z628,Z628⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6842 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4591 u107 107)⟩,⟨⟨Z859,(R Z5475 u107 107),Z859,Z859⟩,⟨Z1899,Z6200,Z1899,Z1899⟩,⟨(R u126 Z3203 126),Z7061,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4977⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5123 u84 84) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1222,(R (R Z5621 u107 107) u117 117),Z1222,Z1222⟩,⟨Z2295,(R Z6502 u24 24),Z2295,Z2295⟩,⟨Z3756,(R (R Z7412 u24 24) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z387,(R (R Z5268 u106 106) u107 107),Z387,Z387⟩,⟨Z1554,(R (R Z5755 u106 106) u107 107),Z1554,Z1554⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩,⟨(R Z4387 u107 107),(R Z7709 u24 24),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩,⟨⟨Z663,(R (R Z5393 u90 90) u117 117),Z663,Z663⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,⟨(R u121 Z2956 121),(R Z6879 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4686⟩,⟨⟨(R Z915 u90 90),(R Z5504 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1962 104),Z6266,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩,(R Z5002 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5047 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),Z5536,(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148)⟩,⟨(R u71 Z2023 71),(R (R Z6342 u52 52) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,(R Z7213 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z270,(R (R Z5168 u84 84) u117 117),Z270,Z270⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5663 u106 106) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6576,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R Z4158 u84 84),(R Z7515 u24 24),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩,⟨⟨Z519,(R Z5308 u117 117),Z519,Z519⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R Z5798 u107 107) u117 117),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2700,(R (R Z6782 u24 24) u80 80),Z2700,Z2700⟩,⟨Z4483,(R Z7751 u28 28),Z4483,Z4483⟩⟩,⟨⟨(R u7 Z722 7),(R Z5433 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨(R u57 Z3034 57),(R Z6940 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4929⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5082 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1097 u24 24) u30 30) u150 150),(R Z5568 u117 117),(R (R (R Z1097 u24 24) u30 30) u150 150),(R (R (R Z1097 u24 24) u30 30) u150 150)⟩,⟨(R u57 Z2095 57),Z6404,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3470,Z7262,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z305 7),Z5210,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1427,Z5685,Z1427,Z1427⟩,⟨(R u46 Z2458 46),Z6644,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z4238 u117 117),(R (R Z7586 u24 24) u52 52),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5338 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6829 u24 24) u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z4555 u106 106) u107 107),Z7829,(R (R Z4555 u106 106) u107 107),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨(R u1 Z814 1),Z5457,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1863 104),Z6160,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3118,Z7006,Z3118,Z3118⟩,Z4958⟩⟩,⟨⟨⟨Z88,(R Z5107 u84 84),Z88,Z88⟩,⟨Z1123,Z5603,Z1123,Z1123⟩,⟨Z2247,(R Z6456 u28 28),Z2247,Z2247⟩,⟨Z3613,Z7339,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z331 71),Z5240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1495,Z5730,Z1495,Z1495⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6714,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4342,Z7674,Z4342,Z4342⟩⟩,⟨⟨Z635,(R (R Z5363 u90 90) u106 106),Z635,Z635⟩,⟨Z1724,Z5980,Z1724,Z1724⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6848,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4614 u107 107)⟩,⟨⟨Z875,Z5481,Z875,Z875⟩,⟨(R Z1920 u117 117),Z6224,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7079 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4983⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5129 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5627,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2310,(R Z6518 u24 24),Z2310,Z2310⟩,⟨Z3868,(R Z7428 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z415 65),(R Z5272 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1560 63),(R Z5762 u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z6746 u52 52),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩,⟨Z4399,(R Z7715 u24 24),Z4399,Z4399⟩⟩,⟨⟨Z684,(R Z5401 u90 90),Z684,Z684⟩,⟨Z1765,(R Z6022 u52 52),Z1765,Z1765⟩,⟨(R u121 Z2960 121),Z6894,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4702⟩,⟨⟨Z922,(R Z5512 u107 107),Z922,Z922⟩,⟨Z1977,(R Z6288 u52 52),Z1977,Z1977⟩,⟨Z3324,(R Z7150 u52 52),Z3324,Z3324⟩,(R Z5014 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5027 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5517 u117 117),Z940,Z940⟩,⟨(R u7 Z1996 7),(R (R Z6306 u24 24) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7161 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5639 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u110 110),(R Z6530 u24 24),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4082 u106 106),(R (R Z7446 u28 28) u80 80),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5283 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R (R Z5770 u106 106) u117 117),Z1574,Z1574⟩,⟨Z2648,Z6756,Z2648,Z2648⟩,⟨(R Z4430 u106 106),(R Z7729 u24 24),(R Z4430 u106 106),(R Z4430 u106 106)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5413 u90 90) u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1787,Z6040,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6919,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5060 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5545 u106 106),Z1046,Z1046⟩,⟨(R u104 Z2069 104),(R Z6360 u24 24),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3415,(R Z7241 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z290,(R Z5181 u84 84),Z290,Z290⟩,⟨Z1372,(R (R Z5668 u106 106) u117 117),Z1372,Z1372⟩,⟨(R u63 Z2407 63),Z6600,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z4194,(R Z7524 u28 28),Z4194,Z4194⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5317 u90 90) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1641,Z5817,Z1641,Z1641⟩,⟨(R Z2716 u84 84),(R (R Z6791 u52 52) u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4508,Z7772,Z4508,Z4508⟩⟩,⟨⟨(R u71 Z746 71),(R Z5439 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z6108,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨Z3071,Z6968,Z3071,Z3071⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5090 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R Z5582 u117 117),Z1105,Z1105⟩,⟨(R u46 Z2149 46),Z6418,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3501,Z7277,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z315 7),Z5217,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z5696,Z1461,Z1461⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6666 u52 52),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨(R (R Z4274 u90 90) u106 106),(R (R Z7595 u28 28) u52 52),(R (R Z4274 u90 90) u106 106),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨Z606,(R Z5344 u90 90),Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z5864 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2829 56),(R Z6835 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4567 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5466 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1877,(R Z6176 u80 80),Z1877,Z1877⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7020 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5116 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R Z5611 u106 106),Z1128,Z1128⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨Z3647,(R Z7359 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z339 7),(R Z5249 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),Z5738,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2590,(R Z6721 u28 28),Z2590,Z2590⟩,⟨Z4362,(R (R Z7696 u24 24) u28 28),Z4362,Z4362⟩⟩,⟨⟨Z650,(R (R Z5376 u90 90) u106 106),Z650,Z650⟩,⟨Z1741,(R Z5992 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2949 121),Z6855,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4635 u117 117)⟩,⟨⟨Z887,Z5488,Z887,Z887⟩,⟨(R u46 Z1929 46),Z6240,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7100,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5034,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5523 u107 107),Z958,Z958⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6318 u80 80),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5150 u84 84) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5648 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6544 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z4114,(R Z7464 u80 80),Z4114,Z4114⟩⟩,⟨⟨(R u76 Z467 76),Z5290,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1591,(R (R Z5779 u106 106) u117 117),Z1591,Z1591⟩,⟨Z2661,(R Z6762 u52 52),Z2661,Z2661⟩,⟨Z4470,(R Z7738 u28 28),Z4470,Z4470⟩⟩,⟨⟨(R u7 Z707 7),Z5423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1792,(R Z6058 u24 24),Z1792,Z1792⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4911 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u87 87),(R Z5552 u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 Z2078 104),Z6372,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3427,(R Z7248 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z294,(R Z5193 u90 90),Z294,Z294⟩,⟨Z1388,(R Z5674 u107 107),Z1388,Z1388⟩,⟨Z2431,Z6620,Z2431,Z2431⟩,⟨Z4202,Z7540,Z4202,Z4202⟩⟩,⟨⟨(R u76 Z586 76),(R Z5322 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1654,Z5826,Z1654,Z1654⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6806,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4519 u107 107),(R Z7792 u52 52),(R Z4519 u107 107),(R Z4519 u107 107)⟩⟩,⟨⟨(R Z754 u80 80),(R Z5445 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 Z1851 104),(R Z6126 u24 24),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6986 u24 24),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5096 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z5590,Z1112,Z1112⟩,⟨Z2196,Z6428,Z2196,Z2196⟩,⟨Z3519,(R Z7300 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z319 71),(R Z5225 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5710 u106 106),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6694 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R Z7610 u52 52),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨Z621,(R (R Z5348 u90 90) u117 117),Z621,Z621⟩,⟨(R u65 Z1703 65),Z5960,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2839 63),(R Z6839 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4583 u106 106)⟩,⟨⟨(R u65 Z853 65),(R Z5471 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z6190 u24 24),Z1893,Z1893⟩,⟨(R u126 Z3199 126),Z7045,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4971⟩⟩,⟨⟨⟨Z141,(R Z5120 u84 84),Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5618 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2287 76),(R (R Z6494 u24 24) u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3665,Z7382,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z366 71),(R Z5258 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1546 126),(R Z5748 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,(R Z6733 u80 80),Z2610,Z2610⟩,⟨(R Z4382 u106 106),(R (R Z7703 u24 24) u52 52),(R Z4382 u106 106),(R Z4382 u106 106)⟩⟩,⟨⟨Z654,(R (R Z5383 u90 90) u107 107),Z654,Z654⟩,⟨Z1757,Z6002,Z1757,Z1757⟩,⟨(R u121 Z2953 121),(R Z6867 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4654⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5497,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),(R Z6256 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7121 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5040,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5532 u106 106),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z6328 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3378,(R Z7195 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z267,(R (R (R Z5161 u84 84) u107 107) u117 117),Z267,Z267⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5658,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6562 u28 28) u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R Z4146 u84 84),(R Z7490 u24 24),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R Z514 u12 12),Z5296,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5792 u107 107) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2665,Z6771,Z2665,Z2665⟩,⟨(R Z4478 u107 107),(R Z7745 u28 28),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩,⟨⟨(R u7 Z716 7),Z5429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),Z6072,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6935 u24 24) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5077 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5562 u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6392,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z298,(R (R Z5198 u90 90) u106 106),Z298,Z298⟩,⟨Z1392,Z5680,Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),Z6632,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4215 u106 106),(R (R Z7578 u24 24) u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5330 u90 90) u106 106),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1658 u80 80),(R Z5839 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2815 126),(R Z6818 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4534,(R Z7813 u52 52),Z4534,Z4534⟩⟩,⟨⟨(R Z783 u12 12),(R Z5450 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1860,Z6142,Z1860,Z1860⟩,⟨Z3114,(R Z6992 u28 28),Z3114,Z3114⟩,Z4954⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5103 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R Z5598 u106 106),Z1118,Z1118⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨Z3609,Z7325,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z326 71),Z5235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,(R Z5715 u106 106),Z1485,Z1485⟩,⟨(R u121 Z2548 121),(R Z6710 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4322,(R Z7639 u24 24),Z4322,Z4322⟩⟩,⟨⟨Z629,(R Z5355 u90 90),Z629,Z629⟩,⟨Z1713,(R Z5972 u80 80),Z1713,Z1713⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6845 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4594 u107 107)⟩,⟨⟨Z864,(R Z5476 u107 107),Z864,Z864⟩,⟨Z1902,Z6204,Z1902,Z1902⟩,⟨(R u126 Z3204 126),Z7065,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4980⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5125 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5623 u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u46 Z2297 46),(R Z6506 u24 24),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3823,(R Z7415 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z389 1),(R Z5269 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1555,Z1555⟩,⟨Z2632,Z6739,Z2632,Z2632⟩,⟨Z4392,(R (R Z7710 u24 24) u52 52),Z4392,Z4392⟩⟩,⟨⟨(R u46 Z665 46),(R Z5395 u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1762 u106 106),Z6014,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2957 121),(R Z6881 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4687⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5509,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),Z6268,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3320,(R Z7143 u52 52),Z3320,Z3320⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5049,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5538 u117 117),Z1023,Z1023⟩,⟨(R u104 Z2057 104),(R Z6348 u80 80),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3385,(R Z7216 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z271,(R Z5170 u84 84),Z271,Z271⟩,⟨Z1341,(R Z5664 u106 106),Z1341,Z1341⟩,⟨(R u46 Z2370 46),Z6580,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R Z4162 u84 84),(R Z7518 u24 24),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5313 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z5800 u107 107),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2706,(R (R Z6783 u28 28) u80 80),Z2706,Z2706⟩,⟨Z4486,(R Z7756 u28 28),Z4486,Z4486⟩⟩,⟨⟨(R u7 Z723 7),Z5435,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨(R u121 Z3046 121),(R (R Z6944 u52 52) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4930⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5083 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),Z5570,(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z6406 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,(R Z7270 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z306 7),(R Z5212 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u76 Z1430 76),Z5687,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,(R Z6646 u52 52),Z2461,Z2461⟩,⟨Z4246,(R Z7587 u24 24),Z4246,Z4246⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5340 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z6830 u24 24),Z2825,Z2825⟩,⟨(R Z4559 u106 106),(R Z7832 u52 52),(R Z4559 u106 106),(R Z4559 u106 106)⟩⟩,⟨⟨(R u1 Z817 1),Z5459,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1868,(R Z6162 u52 52),Z1868,Z1868⟩,⟨Z3119,Z7009,Z3119,Z3119⟩,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5108 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,Z5606,Z1124,Z1124⟩,⟨Z2248,Z6460,Z2248,Z2248⟩,⟨Z3632,Z7342,Z3632,Z3632⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5241,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1496,Z5732,Z1496,Z1496⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6715,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4346,(R (R Z7690 u24 24) u28 28),Z4346,Z4346⟩⟩,⟨⟨Z644,(R Z5366 u90 90),Z644,Z644⟩,⟨Z1726,Z5984,Z1726,Z1726⟩,⟨(R u57 Z2939 57),Z6849,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4622⟩,⟨⟨Z877,Z5482,Z877,Z877⟩,⟨(R Z1921 u117 117),(R Z6226 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z3231 63),(R (R Z7080 u52 52) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4984⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5131 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5630,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2336,(R Z6520 u24 24),Z2336,Z2336⟩,⟨Z3931,(R (R Z7436 u24 24) u80 80),Z3931,Z3931⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5273 u106 106) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1562 63),(R (R Z5764 u106 106) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2642,Z6748,Z2642,Z2642⟩,⟨(R Z4406 u117 117),(R (R Z7716 u24 24) u52 52),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨Z686,(R Z5403 u90 90),Z686,Z686⟩,⟨Z1767,(R Z6024 u52 52),Z1767,Z1767⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4704⟩,⟨⟨Z926,Z5513,Z926,Z926⟩,⟨(R u7 Z1990 7),Z6292,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z7152,Z3325,Z3325⟩,(R Z5015 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5029,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,Z5519,Z941,Z941⟩,⟨(R u7 Z1997 7),(R (R Z6308 u24 24) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,Z7167,Z3355,Z3355⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5144 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5641,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u110 110),(R Z6532 u24 24),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z4086 u107 107),(R (R Z7450 u28 28) u80 80),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z440,Z5285,Z440,Z440⟩,⟨Z1580,(R Z5772 u106 106),Z1580,Z1580⟩,⟨Z2649,Z6757,Z2649,Z2649⟩,⟨(R Z4434 u107 107),(R (R Z7732 u24 24) u52 52),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩,⟨⟨(R Z703 u110 110),Z5419,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1788,(R Z6044 u80 80),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5061 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5547 u106 106) u117 117),Z1047,Z1047⟩,⟨(R u104 Z2071 104),(R Z6364 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3422,(R Z7244 u24 24),Z3422,Z3422⟩⟩,⟨⟨Z291,(R (R Z5183 u84 84) u117 117),Z291,Z291⟩,⟨Z1373,(R Z5670 u106 106),Z1373,Z1373⟩,⟨(R u63 Z2413 63),Z6602,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z4195,(R (R Z7529 u28 28) u52 52),Z4195,Z4195⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5318 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1643,(R Z5819 u117 117),Z1643,Z1643⟩,⟨(R (R Z2717 u84 84) u120 120),Z6793,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4514 u106 106),Z7773,(R Z4514 u106 106),(R Z4514 u106 106)⟩⟩,⟨⟨(R u71 Z748 71),Z5441,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1845 104),(R Z6112 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6976,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5091 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,Z5587,Z1106,Z1106⟩,⟨Z2151,Z6420,Z2151,Z2151⟩,⟨Z3503,Z7289,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z316 7),(R Z5218 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1464,(R Z5698 u117 117),Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z6668 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7602,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨Z609,(R Z5345 u90 90),Z609,Z609⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6836 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4570 u106 106)⟩,⟨⟨(R u65 Z847 65),(R Z5467 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z6180,Z1879,Z1879⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7023,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5117 u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5612 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R Z6486 u52 52),Z2259,Z2259⟩,⟨Z3651,Z7370,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z361 71),Z5250,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1536 126),Z5741,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,⟨Z4374,(R Z7697 u24 24),Z4374,Z4374⟩⟩,⟨⟨Z651,(R (R Z5377 u90 90) u106 106),Z651,Z651⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u121 Z2950 121),Z6856,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4636 u117 117)⟩,⟨⟨Z897,(R Z5490 u117 117),Z897,Z897⟩,⟨Z1931,Z6244,Z1931,Z1931⟩,⟨(R u126 Z3302 126),Z7104,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5036,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5524,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6320 u80 80),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5151 u84 84) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5653 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6548 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R Z4134 u84 84),(R (R Z7466 u52 52) u80 80),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩,⟨⟨(R u76 Z477 76),Z5292,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1600 u87 87),(R Z5781 u106 106),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2662,(R Z6764 u80 80),Z2662,Z2662⟩,⟨Z4471,(R (R Z7739 u28 28) u52 52),Z4471,Z4471⟩⟩,⟨⟨(R u7 Z710 7),Z5425,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),(R Z6060 u24 24),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5073 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5555 u107 107) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6374,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3428,(R Z7249 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z295,(R Z5194 u90 90),Z295,Z295⟩,⟨Z1389,(R Z5675 u107 107),Z1389,Z1389⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6622 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4203,(R Z7544 u52 52),Z4203,Z4203⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5323 u90 90) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1655 u80 80),(R Z5828 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6807 u24 24),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4528,(R Z7796 u52 52),Z4528,Z4528⟩⟩,⟨⟨(R Z779 u12 12),Z5446,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1854,(R Z6128 u24 24),Z1854,Z1854⟩,⟨Z3102,(R Z6988 u24 24),Z3102,Z3102⟩,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5097 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5592,Z1114,Z1114⟩,⟨Z2198,Z6436,Z2198,Z2198⟩,⟨Z3521,(R (R Z7305 u52 52) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z320 71),Z5228,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1475,(R Z5711 u106 106),Z1475,Z1475⟩,⟨(R u121 Z2541 121),(R Z6702 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4300 u90 90) u117 117),Z7614,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨Z623,(R Z5350 u90 90),Z623,Z623⟩,⟨(R u65 Z1704 65),Z5962,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2840 63),(R Z6840 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4584 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5473 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z6192 u24 24),Z1895,Z1895⟩,⟨(R u126 Z3200 126),Z7046,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4972⟩⟩,⟨⟨⟨Z157,(R Z5121 u84 84),Z157,Z157⟩,⟨(R u7 Z1148 7),(R Z5619 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2288 76),(R (R Z6496 u24 24) u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3666,(R (R Z7400 u24 24) u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5261,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1547 u90 90),(R (R Z5753 u106 106) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,Z6735,Z2611,Z2611⟩,⟨(R Z4383 u106 106),(R Z7705 u24 24),(R Z4383 u106 106),(R Z4383 u106 106)⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1759 u106 106),Z6004,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2954 121),(R Z6872 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4666⟩,⟨⟨(R Z913 u84 84),(R Z5499 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨Z3317,(R Z7122 u24 24),Z3317,Z3317⟩,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5043 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,Z5534,Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z6336 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3380,(R (R Z7200 u52 52) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z268,(R Z5165 u84 84),Z268,Z268⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5659 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6568 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z4150 u84 84) u106 106),(R (R Z7512 u24 24) u28 28),(R (R Z4150 u84 84) u106 106),(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨(R Z515 u12 12),Z5301,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5794 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2694,Z6773,Z2694,Z2694⟩,⟨(R Z4480 u107 107),(R Z7748 u28 28),(R Z4480 u107 107),(R Z4480 u107 107)⟩⟩,⟨⟨(R u7 Z719 7),Z5431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z6074,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3032 57),(R Z6938 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4925⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z6394 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,(R (R Z7255 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z302 7),(R Z5201 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1393,Z5681,Z1393,Z1393⟩,⟨(R (R Z2453 u107 107) u127 127),Z6638,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4219 u107 107),(R Z7581 u24 24),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5333 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨(R u126 Z2816 126),(R Z6819 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4539 u117 117),Z7827,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R Z784 u12 12),Z5452,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 Z1861 104),Z6144,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z3115,(R Z6994 u28 28),Z3115,Z3115⟩,Z4955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5104 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5599 u107 107),Z1119,Z1119⟩,⟨Z2244,(R Z6450 u24 24),Z2244,Z2244⟩,⟨Z3610,Z7336,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z327 71),(R Z5237 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1487,(R Z5723 u107 107),Z1487,Z1487⟩,⟨(R Z2556 u117 117),(R Z6712 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4330 u106 106),(R (R Z7641 u24 24) u52 52),(R Z4330 u106 106),(R Z4330 u106 106)⟩⟩,⟨⟨Z631,(R Z5358 u90 90),Z631,Z631⟩,⟨Z1715,Z5976,Z1715,Z1715⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6846 u28 28) u52 52),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4598 u107 107)⟩,⟨⟨Z866,(R (R Z5477 u107 107) u117 117),Z866,Z866⟩,⟨Z1908,Z6208,Z1908,Z1908⟩,⟨(R u126 Z3206 126),(R Z7066 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4981 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z5127 u84 84),Z164,Z164⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5625,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2299 46),(R Z6508 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3854,(R Z7416 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z392 1),(R Z5270 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1557 63),(R (R Z5759 u106 106) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6741,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4394,(R Z7711 u24 24),Z4394,Z4394⟩⟩,⟨⟨(R u46 Z670 46),(R Z5397 u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1763 u106 106),Z6016,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2958 121),(R Z6883 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4688⟩,⟨⟨Z917,Z5510,Z917,Z917⟩,⟨(R u104 Z1966 104),Z6272,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3321,Z7145,Z3321,Z3321⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5052 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z5540,Z1027,Z1027⟩,⟨(R u104 Z2058 104),Z6352,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z287,(R Z5172 u84 84),Z287,Z287⟩,⟨Z1355,(R Z5665 u106 106),Z1355,Z1355⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨(R Z4182 u84 84),(R (R Z7520 u24 24) u52 52),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5314 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1633,(R Z5805 u107 107),Z1633,Z1633⟩,⟨(R Z2713 u120 120),(R Z6785 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4490,(R Z7763 u28 28),Z4490,Z4490⟩⟩,⟨⟨(R u7 Z725 7),Z5436,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z6094 u52 52),Z1827,Z1827⟩,⟨(R u121 Z3048 121),(R Z6948 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4931⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),Z5575,(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),(R Z6408 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z7274,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z308 7),Z5214,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u76 Z1439 76),(R Z5689 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2485 104),(R Z6648 u52 52),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4247,(R Z7588 u28 28),Z4247,Z4247⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5341 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1689 65),(R Z5853 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2826 56),(R Z6831 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4562 u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z5460 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6164 u52 52),Z1871,Z1871⟩,⟨Z3120,Z7010,Z3120,Z3120⟩,Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R (R Z5608 u106 106) u107 107),Z1125,Z1125⟩,⟨Z2250,Z6464,Z2250,Z2250⟩,⟨Z3642,(R Z7346 u24 24),Z3642,Z3642⟩⟩,⟨⟨Z334,Z5245,Z334,Z334⟩,⟨Z1497,Z5733,Z1497,Z1497⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6716 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4350,(R (R Z7693 u24 24) u28 28),Z4350,Z4350⟩⟩,⟨⟨Z646,(R Z5371 u90 90),Z646,Z646⟩,⟨Z1729,(R Z5986 u24 24),Z1729,Z1729⟩,⟨(R u57 Z2941 57),Z6852,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4624⟩,⟨⟨Z878,Z5483,Z878,Z878⟩,⟨(R Z1922 u117 117),(R Z6228 u52 52),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7084 u24 24),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,Z4985⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5136 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z5632,Z1235,Z1235⟩,⟨Z2339,(R Z6524 u24 24),Z2339,Z2339⟩,⟨(R Z3935 u106 106),(R (R Z7437 u24 24) u80 80),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5275 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1563 63),(R Z5766 u106 106),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2643,(R Z6749 u80 80),Z2643,Z2643⟩,⟨(R Z4408 u117 117),(R Z7717 u24 24),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨Z695,(R Z5406 u90 90),Z695,Z695⟩,⟨Z1768,Z6028,Z1768,Z1768⟩,⟨(R u121 Z2962 121),(R Z6899 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4715 u117 117)⟩,⟨⟨Z928,Z5514,Z928,Z928⟩,⟨(R u7 Z1992 7),(R Z6296 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z7155,Z3326,Z3326⟩,(R Z5016 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27187 ok27187)
