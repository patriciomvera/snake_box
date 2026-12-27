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
private def s29687 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126450682626059) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 123151745466422) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 999900281473581064) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 909828291207708714) (lf 1007699) (lf 1007699))) (node (node (lf 614411) (lf 981896878281670732) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412697187890150195264) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 882806691430170636) (lf 114912724066449) (lf 114912724066449)) (lf 3195149)) (node (node (lf 14161207443) (lf 7379535384781250838556) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221098) (lf 8412724223781565628506) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321693) (lf 7305649325995941199894) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 10478164982626875768844) (lf 1116998268757737512) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 97926681079912863791333380) (lf 7231790284410349322248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365607) (lf 855771896036704288) (lf 61029808365607) (lf 61029808365607)) (lf 3424627))) (node (node (node (lf 1597579) (lf 125353386082358) (lf 1597579) (lf 1597579)) (node (lf 11074289796) (lf 1117018059967332406) (lf 11074289796) (lf 11074289796)) (node (lf 51132727140365) (lf 8191291192222633558024) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147447) (lf 909823887658270768) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379338) (lf 136348502523990) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1450033) (lf 981894675970048072) (lf 1450033) (lf 1450033)) (node (lf 14161584277) (lf 6493929535256949604372) (lf 14161584277) (lf 14161584277)) (lf 3195163)) (node (node (lf 47832447049751) (lf 8633977032190565351452) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732412989545260630046) (lf 9150639028225121796196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 8781442895090918227990) (lf 53332690018385) (lf 53332690018385)) (lf 3391821)) (node (node (lf 4228128799) (lf 119852807929896) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 8191029983444245594120) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 7453250307880231714852) (lf 136904835915977) (lf 136904835915977)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 1008908580441292858) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8043699252721969889338) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697804) (lf 7305577262904345001996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905708339384) (lf 127556637884486) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 9150611991234194735176) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 7674593213570546450452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424553)) (node (node (lf 1261025489326342152) (lf 8634058096983858167836) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 106115691421873) (lf 90168208588836) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1044943975268007958) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 14966579351) (lf 1117018059967332392) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245291) (lf 1071957877390688292) (lf 131407546245291) (lf 131407546245291)) (lf 900805696709787676))) (node (node (node (lf 1368199) (lf 109960223178824) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 9150639005135377612858) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 6051225687487578062860) (lf 14966972619) (lf 14966972619)) (node (lf 135255903944894) (lf 999906875724726340) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10805715081) (lf 918820090991149084) (lf 10805715081) (lf 10805715081)) (node (lf 1573049) (lf 9150639015030982262860) (lf 1573049) (lf 1573049)) (node (lf 50033349713947) (lf 1071938082557329428) (lf 50033349713947) (lf 50033349713947)) (lf 3424567)) (node (node (lf 120409073868947) (lf 123151745204264) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 6124949611188743929864) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 127553684307994) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851)) (node (node (lf 123708011454621) (lf 1026926274868150326) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 828755799051681800) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943847) (lf 936849888703545382) (lf 16040943847) (lf 16040943847)) (lf 9328574504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263909990454) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 136347495612470) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 7305793433487435923464) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 891806190613872682) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 1053954472051294284) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8412724209487914467392) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 999900281742016524) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535)) (node (node (lf 1220629) (lf 8412553052910864777244) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8634103167064992415834) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 828753600967917590) (lf 53332690001999) (lf 53332690001999)) (lf 3227973)) (node (node (lf 86322065875085) (lf 1008916274136809512) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543875) (lf 8191020976244990836744) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219110) (lf 891800693055733792) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 128651921014838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 7379562422871689527354) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249052440094493409292) (lf 1071931485487562760) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2040055) (lf 891817192172601406) (lf 2040055) (lf 2040055))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 1187975) (lf 1187975)) (node (lf 401449) (lf 1053952271081717832) (lf 401449) (lf 401449)) (node (lf 14094467220) (lf 7453160227091591118868) (lf 14094467220) (lf 14094467220)) (lf 3375389)) (node (node (lf 10134634630) (lf 8265060165114212745244) (lf 10134634630) (lf 10134634630)) (node (lf 12953575599) (lf 738667312957390860) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 936849887629803542) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 6375596059) (lf 128649974693928) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 6051252706886319079432) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108541542600) (lf 7231916400593078714404) (lf 128108541542600) (lf 128108541542600)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 1053944576446644282) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1008908577555529786) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1044916486805815308) (lf 5436465223) (lf 5436465223)) (node (lf 1007709) (lf 127557308973136) (lf 1007709) (lf 1007709))) (node (node (lf 2214731789) (lf 1117018060974129252) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1008918473160179788) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 7305703368091958116372) (lf 6510288983) (lf 6510288983)) (lf 3391789)) (node (node (lf 50031738740763) (lf 9150593952646429409308) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 101166479269930) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 8191291199919214952470) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 4362346527) (lf 918836583665713206) (lf 4362346527) (lf 4362346527)) (node (lf 48933166948361) (lf 7453223270889304653832) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 936838888352776228) (lf 131407411765419) (lf 131407411765419)) (lf 85771235803164))) (node (node (node (lf 4899086345) (lf 1008916276754251848) (lf 4899086345) (lf 4899086345)) (node (lf 8633913991695749628042) (lf 8412616123096857378880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 720652912099065868) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 1044949476047454278) (lf 3260675) (lf 3260675))) (node (node (lf 14027071633) (lf 1026906483658653724) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 1053962166686400598) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 6051252714582900473878) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440955)) (node (node (lf 8043618172539877081226) (lf 136347495350312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 7305541231908302716936) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681061) (lf 738678305724858400) (lf 130307497681061) (lf 130307497681061)) (lf 3539307)) (node (node (lf 1008911880453079196) (lf 981894675969933366) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044945627757707400) (lf 7010555456314998652936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 1071957877524906022) (lf 16040911055) (lf 16040911055)) (lf 109960223064104)))) (node (node (node (node (lf 1335429) (lf 112159246352438) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1053962166686400566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 8191237149027105013768) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023603) (lf 891813893100847152) (lf 2023603) (lf 2023603))) (node (node (lf 5167620109) (lf 119855827861590) (lf 5167620109) (lf 5167620109)) (node (lf 12819243183) (lf 9150620994035402981440) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 909804096448970764) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 10537312403) (lf 8412580074508629049372) (lf 10537312403) (lf 10537312403)) (node (lf 105565801365660) (lf 9150639022727563657306) (lf 105565801365660) (lf 105565801365660)) (node (lf 123710025195727) (lf 6494019608349008805910) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 103914654638221) (lf 1117002666804314152) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 6272568599774962565128) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394310) (lf 127554086961184) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 864793392096739386) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 7527172404258653405242) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 5903624713299868942348) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161176) (lf 891820490707484740) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 8486484168583169130568) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 828750302298767380) (lf 52232775720983) (lf 52232775720983)) (lf 3490077)) (node (node (lf 5972877333) (lf 981870486714236956) (lf 5972877333) (lf 5972877333)) (node (lf 864796144299262110) (lf 936831194120192022) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944727638820388896) (lf 1071957876451164182) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424599)) (node (node (lf 10805829787) (lf 1035947767908483112) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 7010483398720960593928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 792723700276658212) (lf 1925227) (lf 1925227)) (lf 136348502523915))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 6272568601973985820684) (lf 6375989323) (lf 6375989323)) (node (lf 16577847519) (lf 130854232637528) (lf 16577847519) (lf 16577847519))) (node (node (lf 5435957257) (lf 1117019160485757030) (lf 5435957257) (lf 5435957257)) (node (lf 20669939732) (lf 8265123241897275113548) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769417) (lf 7674728321559367811092) (lf 66526963769417) (lf 66526963769417)) (lf 3375413)) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 12349038680) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 6272631660065350516762) (lf 15772475619) (lf 15772475619)) (lf 3375461)) (node (node (lf 4362346513) (lf 1026922976333217846) (lf 4362346513) (lf 4362346513)) (node (lf 12101460473106039078920) (lf 1044925282630533128) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071985919098699946) (lf 828759099599880230) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035913685262712860))) (node (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288637453) (lf 8265060184905422045248) (lf 3288637453) (lf 3288637453)) (node (lf 6510223437) (lf 1044925282898968588) (lf 6510223437) (lf 6510223437)) (node (lf 3449251) (lf 999913472794493008) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 900805692213346332) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1053965465221333078) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489244874) (lf 7010483406417541988374) (lf 122060489244874) (lf 122060489244874)) (lf 3244351)) (node (node (lf 18143888187405) (lf 1026922976333217832) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1044912088490803208) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 747685504979615776) (lf 130307497435301) (lf 130307497435301)) (lf 3408241)) (node (node (lf 1335331) (lf 1117002666804314166) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 7674638242969750470664) (lf 50033081294923) (lf 50033081294923)) (node (lf 24696963152) (lf 891803991590617126) (lf 24696963152) (lf 24696963152)) (lf 9060401192)))) (node (node (node (node (lf 1335431) (lf 119855827861558) (lf 1335431) (lf 1335431)) (node (lf 6778331173) (lf 1053965465221333046) (lf 6778331173) (lf 6778331173)) (node (lf 51132727140427) (lf 1044943974328483848) (lf 51132727140427) (lf 51132727140427)) (node (lf 135255098540210) (lf 7305793455477668479024) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112710479093893) (lf 126452897726550) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 8265060189303468556360) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 5903633724897170210836) (lf 1728707) (lf 1728707)) (lf 3326231)) (node (node (lf 3691175955) (lf 900805693153017884) (lf 3691175955) (lf 3691175955)) (node (lf 35738356211759) (lf 8634112177562782056544) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 828759098526138390) (lf 14967070927) (lf 14967070927)) (lf 3408201)) (node (node (lf 846764701413228684) (lf 1026932871938015272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369543813) (lf 7231799291609604079624) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 747687704002871332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 102263910219834) (lf 4630618117) (lf 4630618117)) (node (lf 95668720124038) (lf 8412616119798322495546) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456441) (lf 127556503666756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 105564995960976) (lf 8486511190180933402696) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 7674584206371291693076) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 2214764553) (lf 1053928081825906716) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028256) (lf 101165405528090) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709957996704) (lf 7674728322658879438870) (lf 123709957996704) (lf 123709957996704)) (lf 3391835)) (node (node (lf 10671579287) (lf 1035951066443415592) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 8191075019440519381000) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992209000575549482) (lf 909828290805055524) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 85770967105564))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9150593969139103825978) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 7305586270103599759372) (lf 14027448519) (lf 14027448519)) (node (lf 16510730462) (lf 7674737355146901635140) (lf 16510730462) (lf 16510730462))) (node (node (lf 9731940489) (lf 1117021359777448042) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 8634085144969901506636) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 936830092259754004) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 102814874558611) (lf 109955995058216) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194036617376) (lf 5460866824533992112136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 123705863954589) (lf 918839882200645686) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035271) (lf 747672310840082440) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233612) (lf 855785095410728998) (lf 130307833233612) (lf 130307833233612)) (lf 1053928084040663068))) (node (node (node (lf 1138699) (lf 1117002666804314123) (lf 1138699) (lf 1138699)) (node (lf 164929965686796) (lf 1035933474257289280) (lf 164929965686796) (lf 164929965686796)) (node (lf 114912858317001) (lf 828759097855049740) (lf 114912858317001) (lf 114912858317001)) (lf 3383707)) (node (node (lf 12013707411) (lf 1008892084880850972) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 1117018059967332438) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321755) (lf 6125057705276382412822) (lf 6510321755) (lf 6510321755)) (lf 3375425)) (node (node (lf 10477894764999764770828) (lf 105558888153128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 792721501253402656) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506545)) (node (node (lf 2886000675) (lf 1026932871938015286) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 882806691161735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 999890383050309670) (lf 1007735) (lf 1007735)) (lf 123154631229480))))) (node (node (node (node (node (lf 548869) (lf 136348502523944) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 125351037157430) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 127555697967112) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007667) (lf 101166478983210) (lf 1007667) (lf 1007667))) (node (node (lf 1155211) (lf 1008918475777507404) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8486484164185122619456) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 909828289194442764) (lf 123709085556881) (lf 123709085556881)) (lf 3244301)) (node (node (lf 12013756563) (lf 7527109337371195686940) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221082) (lf 8634085152666482901082) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241755165) (lf 738672808166719510) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 88521223397525) (lf 918844280247222312) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495683) (lf 7305577260705321746440) (lf 13490495683) (lf 13490495683)) (node (lf 56631493189671) (lf 7305793446681575456800) (lf 56631493189671) (lf 56631493189671)) (lf 3506547))) (node (node (node (lf 1335443) (lf 126452897726518) (lf 1335443) (lf 1335443)) (node (lf 15302172834) (lf 1053968763756265526) (lf 15302172834) (lf 15302172834)) (node (lf 12249052440094493458500) (lf 1044949471886704648) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7986798679) (lf 936845485422542896) (lf 7986798679) (lf 7986798679))) (node (node (lf 918820095354028164) (lf 1008926172627337306) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719401) (lf 1008916274136924232) (lf 3288719401) (lf 3288719401)) (node (lf 1720516) (lf 828744804740546580) (lf 1720516) (lf 1720516)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 9150485866255372320796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 9150639029324633423974) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018337) (lf 855785094336987158) (lf 53332690018337) (lf 53332690018337)) (lf 3457357)) (node (node (lf 6375612447) (lf 123151745466408) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1044917586049024008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 765702102512386084) (lf 136904835899593) (lf 136904835899593)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1026922978682372154) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 8412634134196832010298) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 7674512144379207122956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007723) (lf 936859785516154954) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574581133446) (lf 1117015862219309152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417811) (lf 9150620998433449492552) (lf 417811) (lf 417811)) (node (lf 103367511432038389123694614) (lf 747678907909849108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3457321)) (node (node (lf 1261056276323024916) (lf 9150566931048665137180) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691421857) (lf 127554355683364) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 7674755344256643710998) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 14966841503) (lf 1117019159478976552) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 828752500516749320) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900137643) (lf 7674737337554715590692) (lf 130307900137643) (lf 130307900137643)) (lf 918820094950866972))) (node (node (node (lf 1630343) (lf 981894675969933319) (lf 1630343) (lf 1630343)) (node (lf 1053937981793255562) (lf 900825484362317888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 6125012663782550487052) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 127556502880324) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 85767678656540) (lf 11879456905) (lf 11879456905)) (node (lf 16644571321) (lf 1008926169741606998) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 828747003898052630) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522871)) (node (node (lf 6862900449933387776138) (lf 125351036895272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644359235) (lf 6272523563778688778248) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 6125057710773940551712) (lf 195719848296484) (lf 195719848296484)) (lf 3441003)) (node (node (lf 123708011454609) (lf 1053947873035026486) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 7674611221371986198536) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411994831) (lf 101166210547750) (lf 131407411994831) (lf 131407411994831)) (lf 102263909990440)))) (node (node (node (node (lf 1106053) (lf 105562176487478) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1008926169741606966) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 7453367386077380771848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13651140118577370775602) (lf 127554758049834) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1155085) (lf 1117004865827602439) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8634085138372831739968) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 127555697999884) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244303)) (node (node (lf 172051) (lf 9150422815860589019164) (lf 172051) (lf 172051)) (node (lf 12953559227) (lf 9150612001129799385178) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001951) (lf 7305658333195195957270) (lf 53332690001951) (lf 53332690001951)) (lf 3342661)) (node (node (lf 103914386186389) (lf 1026930672914726952) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758963909) (lf 5903633718300100444168) (lf 13758963909) (lf 13758963909)) (node (lf 135805726957799) (lf 1044943975939096608) (lf 135805726957799) (lf 135805726957799)) (lf 3408249))) (node (node (node (lf 1089541) (lf 128649974431755) (lf 1089541) (lf 1089541)) (node (lf 15302172804) (lf 864793388808405050) (lf 15302172804) (lf 15302172804)) (node (lf 114912724082885) (lf 8781650052977196253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 936853188446388286) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1035947767908483083) (lf 1302673) (lf 1302673)) (node (lf 532529) (lf 1117002666804428872) (lf 532529) (lf 532529)) (node (lf 1605780) (lf 675621313871790100) (lf 1605780) (lf 1605780)) (lf 3391773)) (node (node (lf 10604437638) (lf 8412634117704157593628) (lf 10604437638) (lf 10604437638)) (node (lf 12953575583) (lf 720658412006014998) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 101165136805910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211601)) (node (node (lf 4228112407) (lf 136347495612456) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 6125039683181291503624) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020816129425608) (lf 7305703376888051138596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060401163))) (node (node (node (lf 13221601413) (lf 1116994971229945914) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 1116994970223034426) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 8781316788803793485836) (lf 6376005711) (lf 6376005711)) (node (lf 25502367836) (lf 1071971072872398928) (lf 25502367836) (lf 25502367836))) (node (node (lf 5435957261) (lf 1117018061242564708) (lf 5435957261) (lf 5435957261)) (node (lf 102266595197074) (lf 1026932871938097228) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426882121) (lf 792714904183635988) (lf 66526426882121) (lf 66526426882121)) (lf 3440941)) (node (node (lf 50031738707987) (lf 8486529180390187106332) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 101166881923120) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772459235) (lf 999881586957287446) (lf 15772459235) (lf 15772459235)) (lf 3490145)) (node (node (lf 4362346525) (lf 102260353220662) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852041) (lf 7674584199774221926408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458690250) (lf 999889283538681892) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 981870489734168604))) (node (node (node (lf 4899282953) (lf 1026930672914726919) (lf 4899282953) (lf 4899282953)) (node (lf 3288686629) (lf 9150485886046581620800) (lf 3288686629) (lf 3288686629)) (node (lf 1712209) (lf 828752500785184780) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 999907975236354118) (lf 3293443) (lf 3293443))) (node (node (lf 14027202705) (lf 1035913683047612444) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 1117012562409111638) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 6125039690877872898070) (lf 122610245066955) (lf 122610245066955)) (lf 3473723)) (node (node (lf 1286173) (lf 900822184887795752) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7453115184498247565320) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1044925284241145888) (lf 130307766132933) (lf 130307766132933)) (lf 3285391)) (node (node (lf 8265006124671624773776) (lf 1008916274136809526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476249747592) (lf 7231916385199915925512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 1044939578295173158) (lf 16040911023) (lf 16040911023)) (lf 109960491499560)))) (node (node (node (node (lf 1597573) (lf 112159514787894) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1117012562409111606) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 7674737322161552801800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 936849889374634032) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 119856096297046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 9150639008433912496192) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 936825694213242892) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 10537312389) (lf 8633941003393546321948) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 8486529217773582450784) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 7305676347593705472022) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 103914386137229) (lf 112155958018088) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369609413) (lf 6493929528659879837704) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 828753601907441700) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 900822189384204346) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 900822185827434554) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871693) (lf 6051198665889813790732) (lf 130305886871693) (lf 130305886871693)) (node (lf 25233924214) (lf 909834889216999492) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 12886352046) (lf 8634058121173113978952) (lf 12886352046) (lf 12886352046)) (node (lf 48934106488855) (lf 720657310145576980) (lf 48934106488855) (lf 48934106488855)) (lf 3522845)) (node (node (lf 2214780937) (lf 1008892084881113116) (lf 2214780937) (lf 2214780937)) (node (lf 1581121) (lf 82471627194390) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 855766398478565398) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 10805829783) (lf 1053962166686400552) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 7231844327605877866504) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 8191147092427720228900) (lf 61030076604459) (lf 61030076604459)) (lf 85764591550471))) (node (node (node (lf 1105927) (lf 105562445103168) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 8412724206189379584058) (lf 3959808043) (lf 3959808043)) (node (lf 6375989319) (lf 6493929530858903093260) (lf 6375989319) (lf 6375989319)) (node (lf 16577847487) (lf 127558248497246) (lf 16577847487) (lf 16577847487))) (node (node (lf 3288604689) (lf 1117019159478976523) (lf 3288604689) (lf 3288604689)) (node (lf 169328146415636) (lf 8412697194487219961932) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510288969) (lf 7674737328758622568468) (lf 6510288969) (lf 6510288969)) (lf 3391797)) (node (node (lf 87421711769747) (lf 9150638988642703196188) (lf 87421711769747) (lf 87421711769747)) (node (lf 869299194305118384) (lf 15570763899) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007363) (lf 6493992588950267789338) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 6510092321) (lf 1053944574500094006) (lf 6510092321) (lf 6510092321)) (node (lf 114912455614661) (lf 6494001586253917896712) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726117) (lf 7305703377987562766374) (lf 15906726117) (lf 15906726117)) (lf 1035913683047514123))) (node (node (node (lf 900799099506311300) (lf 1053952273028038728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 164929965735972) (lf 9150503900445091135552) (lf 164929965735972) (lf 164929965735972)) (node (lf 6510223433) (lf 828753600296828940) (lf 6510223433) (lf 6510223433)) (node (lf 3482023) (lf 127557308186704) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 918820090991263772) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1117015860944044118) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489244826) (lf 7305631311597431685142) (lf 122060489244826) (lf 122060489244826)) (lf 3277119)) (node (node (lf 51129505521685) (lf 1053944574500093992) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235342531) (lf 5534689829625983565832) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 1044926383752790048) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3441009)) (node (node (lf 2617548835) (lf 112155958018102) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 792708307113869320) (lf 50032947060803) (lf 50032947060803)) (node (lf 24696963120) (lf 909818390100131878) (lf 24696963120) (lf 24696963120)) (lf 119855827861544)))) (node (node (node (node (lf 1597575) (lf 119856096297014) (lf 1597575) (lf 1597575)) (node (lf 6778331173) (lf 1117015860944044086) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921869) (lf 7674755336560062316552) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 882802289893998640) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 126450683002891) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 8412634141893413404744) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 6051207677487115059220) (lf 1728659) (lf 1728659)) (lf 3408153)) (node (node (lf 3691241495) (lf 8043681221830785957916) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 9150621011627589025888) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070879) (lf 7305703369191469744150) (lf 14967070879) (lf 14967070879)) (lf 3457353)) (node (node (lf 846763051944411276) (lf 1035940071326973992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412634141899923931268) (lf 7305586267904576503816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 8191102056431446442020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 981886982408585274) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8486403096093294919738) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 828743704692031500) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712122600) (lf 936857586492899398) (lf 16712122600) (lf 16712122600))) (node (node (lf 1695879) (lf 1035951066443415563) (lf 1695879) (lf 1695879)) (node (lf 12886352016) (lf 8634085142770878251080) (lf 12886352016) (lf 12886352016)) (node (lf 65426780905495) (lf 738671708655091732) (lf 65426780905495) (lf 65426780905495)) (lf 3227943)) (node (node (lf 5972959253) (lf 1116978477548617756) (lf 5972959253) (lf 5972959253)) (node (lf 1441187619047604256) (lf 936836691678330912) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101198496) (lf 882787996242837526) (lf 15101198496) (lf 15101198496)) (lf 3440987)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1044923083607244808) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355992209000575352874) (lf 101166076330020) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 85771235541020))) (node (node (node (lf 581639) (lf 1035933476472012864) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 8634103149472806371386) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 7453160222693544607756) (lf 14966989007) (lf 14966989007)) (node (lf 16510730430) (lf 891820484265033796) (lf 16510730430) (lf 16510730430))) (node (node (lf 10805715085) (lf 85765531172892) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 9150593979034708475980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 1044949472692011028) (lf 52233044189211) (lf 52233044189211)) (lf 3522869)) (node (node (lf 120407060603027) (lf 112155286749224) (lf 120407060603027) (lf 120407060603027)) (node (lf 869298094524989600) (lf 5534653800828964536328) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876069) (lf 828755800259641370) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 123708011454623) (lf 105558888153142) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 8191102041038283653128) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 882806693175001126) (lf 1957999) (lf 1957999)) (lf 1116978478555529244))) (node (node (node (lf 106507) (lf 1117002668079775816) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1053947873035206720) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 7305703363693911605260) (lf 123709085573325) (lf 123709085573325)) (lf 3178761)) (node (node (lf 14161191059) (lf 1026906483658768412) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 1053968763756265558) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 6272631657866327261206) (lf 6241869901) (lf 6241869901)) (lf 3408193)) (node (node (lf 10478164982626875818004) (lf 981890277923356712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 6272559592575707807752) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 891813892027105312) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3539313)) (node (node (lf 3422871587) (lf 1053954470104891446) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 891813890416492552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1071984265803972646) (lf 974947) (lf 974947)) (lf 125353386082344))))) (node (node (node (node (node (lf 548871) (lf 136348770959400) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 126450683002934) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 855758701897170952) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 127555698245674) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 1008918476045942860) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 8634058116775067467840) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 936849886958714892) (lf 123709085524113) (lf 123709085524113)) (lf 3326221)) (node (node (lf 14161240211) (lf 837755298369716252) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844155546) (lf 9150593986731289870426) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 1044925283570057238) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 88521223397517) (lf 109956934729768) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 7674512142180183867400) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 882793493800976416) (lf 61029808136231) (lf 61029808136231)) (lf 3539315))) (node (node (node (lf 1597587) (lf 126450682740747) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1117019159478976566) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249052440094493458444) (lf 999873890375893000) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7986798647) (lf 8191291214212866113584) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 1026940570868416602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 1026930672914841672) (lf 4362477615) (lf 4362477615)) (node (lf 1720468) (lf 7010438369321756573716) (lf 1720468) (lf 1720468)) (lf 3277083)) (node (node (lf 86871553228934) (lf 918820091662532636) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 675614719150833672) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 891813891356016662) (lf 53332689952801) (lf 53332689952801)) (lf 3490125)) (node (node (lf 2080595991) (lf 125351037157416) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 6493947543058389352456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 1044928583044513828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1035930177937129530) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150503897146556252218) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027648652) (lf 666609716570521612) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1007707) (lf 111063023157322) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 1035953265466703883) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9150639012831959007304) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 765693306419363860) (lf 53332287348809) (lf 53332287348809)) (lf 3522857)) (node (node (lf 1269787) (lf 8412724189696705167388) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 792724802137096230) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 909809594007109654) (lf 7181459523) (lf 7181459523)) (lf 3375457)) (node (node (lf 1318945) (lf 1117021358502264872) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 7231862342004387381256) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 891802892078989348) (lf 131407411962059) (lf 131407411962059)) (lf 918820095219302428))) (node (node (node (lf 1122313) (lf 981894675969933323) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 8043681241621995257920) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14966972615) (lf 828747003226963980) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 936857580050448454) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 981870486713860124) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 1026940568519524438) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 7453178242589612261398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359035)) (node (node (lf 8043492070650799079562) (lf 126450682740776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644392003) (lf 6493884492663606050824) (lf 6644392003) (lf 6644392003)) (node (lf 128108474425541) (lf 6493992592248802672672) (lf 128108474425541) (lf 128108474425541)) (lf 3457387)) (node (node (lf 864779649745649808) (lf 918844280247222326) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1044949476249747652) (lf 765686709349597192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943823) (lf 999900283486847014) (lf 16040943823) (lf 16040943823)) (lf 105562176487464)))) (node (node (node (node (lf 1138821) (lf 109960223064118) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1026940568519524406) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 7674728314962298044424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 855785096081817648) (lf 2023651) (lf 2023651))) (node (node (lf 5167521805) (lf 1117004866834595916) (lf 5167521805) (lf 5167521805)) (node (lf 11879702699) (lf 9150593972437638709312) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 882782498684698636) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260687)) (node (node (lf 237589) (lf 7379562406379015110684) (lf 237589) (lf 237589)) (node (lf 12685107357) (lf 8634112174264247173210) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 747680007421476886) (lf 52232909938767) (lf 52232909938767)) (lf 3162439)) (node (node (lf 88521223348365) (lf 1035937872303685672) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 6051207670890045292552) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 936836689329520672) (lf 131407277777095) (lf 131407277777095)) (lf 3424633))) (node (node (node (lf 872488965) (lf 128652189450294) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 8043645209526441345082) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 5534689831825006821388) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023655) (lf 104465953390654) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 1053962168632688730) (lf 1433745) (lf 1433745)) (node (lf 4362477609) (lf 8265123239698251857992) (lf 4362477609) (lf 4362477609)) (node (lf 48934106587207) (lf 8781325800401094754324) (lf 48934106587207) (lf 48934106587207)) (lf 3440925)) (node (node (lf 2214780949) (lf 8633995046589074866204) (lf 2214780949) (lf 2214780949)) (node (lf 12819325103) (lf 101165137092630) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517664) (lf 999900282413105174) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244369)) (node (node (lf 6375596055) (lf 1008926169741606952) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 6493974564656153624584) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 7453277329477995986980) (lf 136355080093896) (lf 136355080093896)) (lf 126452897726475))) (node (node (node (lf 11074183301) (lf 1116994971498381370) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 8412697184591615311930) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449747535) (lf 5682272791614206427148) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 122058139484248) (lf 1941693) (lf 1941693))) (node (node (lf 2214731785) (lf 1053968763756265483) (lf 2214731785) (lf 2214731785)) (node (lf 169328146415636) (lf 1035940071327055948) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973401673) (lf 101165002588180) (lf 5973401673) (lf 5973401673)) (lf 3457325)) (node (node (lf 85231410240267290920763402) (lf 8634103132980131954716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 127555160989744) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 127553415872534) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 6509830173) (lf 981886979388424246) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039095364) (lf 738665111585325064) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690218) (lf 127554355396644) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 981870490002604060))) (node (node (node (lf 79791760605864921497911300) (lf 1026930675263766600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288686605) (lf 918839882871832640) (lf 3288686605) (lf 3288686605)) (node (lf 6510223439) (lf 7674584201973245181964) (lf 6510223439) (lf 6510223439)) (node (lf 3318163) (lf 127556637098054) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1053928081825529884) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1026943867054456918) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 6493974572352735019030) (lf 122610245066907) (lf 122610245066907)) (lf 3506491)) (node (node (lf 18143888236565) (lf 102260353220648) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7674476113383164837896) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 6494001599448057430048) (lf 130307766132901) (lf 130307766132901)) (lf 3342703)) (node (node (lf 1008911880453079184) (lf 1026930672914726966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044949476249731208) (lf 7305703361494888349704) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1076488969238724782) (lf 882796792335859750) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112159246352424)))) (node (node (node (node (lf 1138823) (lf 9060401206) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 1026943867054456886) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 891787498916200456) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 101166881636400) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 123154362794070) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 918844280918343752) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 127552744783884) (lf 5839151171) (lf 5839151171)) (lf 3227927)) (node (node (lf 85771907383428) (lf 9150449837458353291292) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 8634103170363527299168) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 7674611229068567592982) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 720662262378037388) (lf 981896874993221672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931077) (lf 828744803935240200) (lf 13758931077) (lf 13758931077)) (node (lf 8781695141208057757862) (lf 7305658340891777351716) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 918836587625283642) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 8043681238323460374586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 6124985642184786214924) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 936856486981271620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 1026943869403299936) (lf 1695883) (lf 1695883)) (node (lf 11879694480) (lf 9150566955237920948296) (lf 11879694480) (lf 11879694480)) (node (lf 52232641470535) (lf 6125057704176870785044) (lf 52232641470535) (lf 52232641470535)) (lf 3178785)) (node (node (lf 5972959255) (lf 1026906483659030556) (lf 5972959255) (lf 5972959255)) (node (lf 35738356162593) (lf 127553416159254) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313232) (lf 7305793441184017317910) (lf 15101313232) (lf 15101313232)) (lf 3539287)) (node (node (lf 12819112095) (lf 1117012562409111592) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 7305631303900850290696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 1044931881579446308) (lf 58830516477995) (lf 58830516477995)) (lf 85764591550475))) (node (node (node (lf 73735) (lf 981890280943468608) (lf 73735) (lf 73735)) (node (lf 3959775267) (lf 8486511182484352008250) (lf 3959775267) (lf 3959775267)) (node (lf 7449731143) (lf 828744804203675660) (lf 7449731143) (lf 7449731143)) (node (lf 16577716415) (lf 130857454469230) (lf 16577716415) (lf 16577716415))) (node (node (lf 5436088337) (lf 1117019160754192486) (lf 5436088337) (lf 5436088337)) (node (lf 20669825044) (lf 9150566957436944203852) (lf 20669825044) (lf 20669825044)) (node (lf 8120967257) (lf 891794095985967124) (lf 8120967257) (lf 8120967257)) (lf 3424565)) (node (node (lf 102815008792731) (lf 102258474139688) (lf 102815008792731) (lf 102815008792731)) (node (lf 869299194305118368) (lf 127556100513854) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007331) (lf 828752501724708890) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 87046201075363972919820304) (lf 1116994970222805046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128106595147973) (lf 828753600028393480) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 792724799788285990) (lf 15906726093) (lf 15906726093)) (lf 1035913685531148316))) (node (node (node (lf 109960357789828) (lf 1117002666804314119) (lf 109960357789828) (lf 109960357789828)) (node (lf 164929965735948) (lf 1008911876090413120) (lf 164929965735948) (lf 164929965735948)) (node (lf 6510223377) (lf 1044926382410612748) (lf 6510223377) (lf 6510223377)) (node (lf 3514795) (lf 1071984268622544976) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 85767678771228) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1035953265466703958) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489179290) (lf 7674566193072293806102) (lf 122060489179290) (lf 122060489179290)) (lf 3309887)) (node (node (lf 51129505521677) (lf 1116994970222805032) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 5903624711100845686792) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 828759099197227040) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457393)) (node (node (lf 2885984291) (lf 981896874993221686) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1044931879700398088) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522141232) (lf 936839987864404006) (lf 202317522141232) (lf 202317522141232)) (lf 119856096297000)))) (node (node (node (node (lf 1204363) (lf 123154362794038) (lf 1204363) (lf 1204363)) (node (lf 303109) (lf 1035953265466703926) (lf 303109) (lf 303109)) (node (lf 42336231399437) (lf 909801897425715208) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 126453166162006) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8633995070778330677320) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 6124994653782087483412) (lf 14698569923) (lf 14698569923)) (lf 3490073)) (node (node (lf 5838725143) (lf 8265042150715703230492) (lf 5838725143) (lf 5838725143)) (node (lf 11732417495893935570974) (lf 9150639026026098540640) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1008928926708908190) (lf 792716003695263766) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443)) (node (node (lf 846764701413179532) (lf 1053954470104891432) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56629748359235) (lf 7674521149379438624776) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835916005) (lf 1044926384021225508) (lf 136904835916005) (lf 136904835916005)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 981886982677020730) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 8633977048683239768122) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062963875027697860) (lf 7010429357724455305228) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905708339384) (lf 108863999901766) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1433759) (lf 1053965467167572064) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 9150593976835685220424) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 6494001592850987663380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309863)) (node (node (lf 5972860937) (lf 8265123215508996046876) (lf 5972860937) (lf 5972860937)) (node (lf 175926222913568) (lf 87969185333280) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7674737329858134196246) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 14966579355) (lf 1035953265466703912) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992207350703931434) (lf 999900283352629284) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 837755301658050588))) (node (node (node (lf 1122439) (lf 1035933474257109003) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 9150611983537613340730) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 7674521151578461880332) (lf 16040730831) (lf 16040730831)) (node (lf 16510599358) (lf 8191246189211708604484) (lf 16510599358) (lf 16510599358))) (node (node (lf 11879456909) (lf 837755296490520604) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 9150611993433217990732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 999880487445659668) (lf 51133398212635) (lf 51133398212635)) (lf 3359031)) (node (node (lf 120409073885339) (lf 5771804712) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 5903588682303826657288) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 7453250302382673575962) (lf 195719848542276) (lf 195719848542276)) (lf 3457383)) (node (node (lf 106113677893777) (lf 981890277923356726) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107132035269) (lf 1044926382142177288) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960551) (lf 891813892429758502) (lf 7449960551) (lf 7449960551)) (lf 1116978478823964700))) (node (node (node (lf 221195) (lf 112159246434380) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1116998268757917760) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 792710506137124876) (lf 123709085573321) (lf 123709085573321)) (lf 3227913)) (node (node (lf 10403111059) (lf 1053928081825644572) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1117019159478976598) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 6493992586751244533782) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 10478164982626875817996) (lf 1026926274868150312) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55530505183301) (lf 6493920521460625080328) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 101165807894560) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 6644097059) (lf 1117004865827602486) (lf 6644097059) (lf 6644097059)) (node (lf 120410416455883) (lf 936849886690279432) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 7453277332776530870314) (lf 974899) (lf 974899)) (lf 125351036780555))))) (node (node (node (node (node (lf 548899) (lf 102263641554998) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 128649974693942) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 8191210127429340741640) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 882798991359115306) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 1035940071326973963) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 9150566950839874437184) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 101164465717260) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 8043618171436002656284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846779546229620890) (lf 8486529214475047567450) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690034775) (lf 6494001593950499291158) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 103914654638235) (lf 981894675969933352) (lf 103914654638235) (lf 103914654638235)) (node (lf 13758931139) (lf 666607517547266056) (lf 13758931139) (lf 13758931139)) (node (lf 13208400242012121219142) (lf 8191237162221244547104) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3252619))) (node (node (node (lf 1597603) (lf 128649974431751) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 1117021358502264886) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249052438445024641036) (lf 127552476348424) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986667575) (lf 999895880608448560) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 1187979) (lf 1187979)) (node (lf 4362477609) (lf 1035937872303800392) (lf 4362477609) (lf 4362477609)) (node (lf 14094467220) (lf 7305586274501646270484) (lf 14094467220) (lf 14094467220)) (lf 3293467)) (node (node (lf 86871553228934) (lf 8043699236229295472668) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575611) (lf 74775045799944) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 909828289865531414) (lf 53332555735073) (lf 53332555735073)) (lf 3539277)) (node (node (lf 4228112411) (lf 126450683002920) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 693629115311538184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093924) (lf 828759099465662500) (lf 136355080093924) (lf 136355080093924)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1035930175722176523) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 981886979388653626) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 8191020978444014092300) (lf 5436465227) (lf 5436465227)) (node (lf 1007675) (lf 114361558040656) (lf 1007675) (lf 1007675))) (node (node (lf 1140957193) (lf 1053967666190827620) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 981896874993303628) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 828759098391920660) (lf 66526963769431) (lf 66526963769431)) (lf 3260715)) (node (node (lf 50031738724379) (lf 8634085118581622439964) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389089) (lf 127554489901094) (lf 106115691389089) (lf 106115691389089)) (node (lf 106993846205060452603936802) (lf 936831191771381782) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3408225)) (node (node (lf 2214846493) (lf 900822184887795766) (lf 2214846493) (lf 2214846493)) (node (lf 44535120437257) (lf 7305649318299359805448) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 1044943976207532068) (lf 131407411962027) (lf 131407411962027)) (lf 85770967367708))) (node (node (node (lf 4899020805) (lf 981894679258415176) (lf 4899020805) (lf 4899020805)) (node (lf 1053944578863022218) (lf 8265042170506912530496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714439) (lf 7010456379322219577356) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 8191291226307494019142) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 1008892084880736284) (lf 11879587985) (lf 11879587985)) (node (lf 2031801) (lf 1035947767908483158) (lf 2031801) (lf 2031801)) (node (lf 104576584816600607743361050) (lf 693636811892932630) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803)) (node (node (lf 8043618172539944263818) (lf 128649974431784) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 7231754255613330292744) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 828752502127362080) (lf 128108474425509) (lf 128108474425509)) (lf 3506539)) (node (node (lf 1008894837821505680) (lf 109956934729782) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 936859236700815496) (lf 828759097586614280) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 127555698212902) (lf 16040943791) (lf 16040943791)) (lf 105557411561483)))) (node (node (node (node (lf 1204357) (lf 109960491499574) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1035947767908483126) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 882780299661443080) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023635) (lf 882806693846089776) (lf 2023635) (lf 2023635))) (node (node (lf 5167489029) (lf 1117004867103031372) (lf 5167489029) (lf 5167489029)) (node (lf 11879702695) (lf 9150611986836148224064) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 891789697939456012) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293455)) (node (node (lf 172037) (lf 864776896133988380) (lf 172037) (lf 172037)) (node (lf 12953559197) (lf 9150621008329054142554) (lf 12953559197) (lf 12953559197)) (node (lf 105784551419033653416149022) (lf 8191102048734865047574) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211591)) (node (node (lf 103914654638229) (lf 1053952271081603112) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 6124994647185017716744) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 999887084515426336) (lf 131407277777063) (lf 131407277777063)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 136348502523958) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 9150449853951027707962) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871749) (lf 5682263784414951669772) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 127556101013566) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 1053962168901124186) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 8412697192288196706376) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 6125012668180596998164) (lf 52232775721031) (lf 52232775721031)) (lf 3473693)) (node (node (lf 1543675913) (lf 9150503880653881835548) (lf 1543675913) (lf 1543675913)) (node (lf 12819325087) (lf 855766400827375638) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738332016672) (lf 127555698081814) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 6375858207) (lf 1026940568519524392) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 828750301493461000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080077512) (lf 7674638258362913259556) (lf 136355080077512) (lf 136355080077512)) (lf 136348770959367))) (node (node (node (lf 13221666949) (lf 900825487650652224) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732491784) (lf 8634058113476532584506) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5302214727) (lf 6051207673089068548108) (lf 5302214727) (lf 5302214727)) (node (lf 1933500) (lf 15570763864) (lf 1933500) (lf 1933500))) (node (node (lf 3288473609) (lf 1117019159478976519) (lf 3288473609) (lf 3288473609)) (node (lf 20669939748) (lf 1117004865827684428) (lf 20669939748) (lf 20669939748)) (node (lf 8120901719) (lf 127555698065428) (lf 8120901719) (lf 8120901719)) (lf 3522861)) (node (node (lf 85232590831888008332066826) (lf 9150611967044938924060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 114361558327376) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1071939182068957206) (lf 15369789603) (lf 15369789603)) (lf 3195235)) (node (node (lf 53330676293661) (lf 1008908577555300406) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095304) (lf 8191093033839028895752) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1062978719843958954) (lf 828755801064947750) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1026906486276390940))) (node (node (node (lf 79174032212100) (lf 1026930672914726923) (lf 79174032212100) (lf 79174032212100)) (node (lf 2885984269) (lf 8043699256020504772672) (lf 2885984269) (lf 2885984269)) (node (lf 5436448841) (lf 738667310608580620) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 127556905533514) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 1116978477548240924) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1035951066443415638) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 828750302432985110) (lf 122610245001371) (lf 122610245001371)) (lf 3522875)) (node (node (lf 18143888236557) (lf 1008908577555300392) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 630578720528236552) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 828753601639006240) (lf 128108474179749) (lf 128108474179749)) (lf 3375473)) (node (node (lf 1008911880453062800) (lf 1053952271081603126) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 7453277314084833198088) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 7674737338654227218470) (lf 7449747505) (lf 7449747505)) (lf 112159514787880)))) (node (node (node (node (lf 1204359) (lf 9328836662) (lf 1204359) (lf 1204359)) (node (lf 335909) (lf 1035951066443415606) (lf 335909) (lf 335909)) (node (lf 44535388921925) (lf 8191246156226359771144) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 127555698294832) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 125353386082390) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 8043699260418551283784) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 5682272796012252938260) (lf 1794259) (lf 1794259)) (lf 3277079)) (node (node (lf 1237015) (lf 7527172387765978988572) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 9150612004428334268512) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 765694405930991638) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 846764701413228692) (lf 1008918473160097832) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125907840311429) (lf 7010438362724686807048) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076843046387410583718) (lf 7453232293481722200100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 102263641784378) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8265042167208377647162) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 6272559594774731063308) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924184) (lf 107764488273988) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302663) (lf 1026943869671735392) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 8412724213885960978504) (lf 105564995960976) (lf 105564995960976)) (node (lf 47834326425623) (lf 6493992585651732906004) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 5972877321) (lf 1035913683047989276) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 1071939182941552662) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101313184) (lf 7453367393773962166294) (lf 15101313184) (lf 15101313184)) (lf 3359067)) (node (node (lf 14966595743) (lf 1026943867054456872) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 720650713075810312) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575549514) (lf 891813892295540772) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 85771235426332))) (node (node (node (lf 188423) (lf 1008911878707740736) (lf 188423) (lf 188423)) (node (lf 7181131819) (lf 8634085135074296856634) (lf 7181131819) (lf 7181131819)) (node (lf 14027448523) (lf 7231799293808627335180) (lf 14027448523) (lf 14027448523)) (node (lf 16040845503) (lf 891817185730150462) (lf 16040845503) (lf 16040845503))) (node (node (lf 5436219409) (lf 1117021359509012586) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 8412724216084984234060) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 909808494495481876) (lf 8120901705) (lf 8120901705)) (lf 3473717)) (node (node (lf 120407194837147) (lf 105557411676200) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305052832) (lf 15570264152) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442819) (lf 1044925283838492698) (lf 15772442819) (lf 15772442819)) (lf 3457381)) (node (node (lf 106113677910173) (lf 900825483422728246) (lf 106113677910173) (lf 106113677910173)) (node (lf 110514274869385) (lf 7305658325498614562824) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 1044931881713664038) (lf 15906676941) (lf 15906676941)) (lf 1053928083772227612))) (node (node (node (lf 109960827576454) (lf 1117002667811340360) (lf 109960827576454) (lf 109960827576454)) (node (lf 164929563033612) (lf 1026926274868330560) (lf 164929563033612) (lf 164929563033612)) (node (lf 101553310987325458780586000) (lf 765688908372852748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 127558247759960) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 981870486713974812) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1053967664244621398) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410617757850) (lf 720658409657204758) (lf 120410617757850) (lf 120410617757850)) (lf 3350935)) (node (node (lf 51129237020685) (lf 900825483422728232) (lf 51129237020685) (lf 51129237020685)) (node (lf 15235375299) (lf 6051198663690790535176) (lf 15235375299) (lf 15235375299)) (node (lf 1044961022799544484) (lf 7305703374689027883040) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3482023)) (node (node (lf 6644080675) (lf 1008918473160097846) (lf 6644080675) (lf 6644080675)) (node (lf 58829979639883) (lf 8781442887394336833544) (lf 58829979639883) (lf 58829979639883)) (node (lf 24696717360) (lf 1044949473899970598) (lf 24696717360) (lf 24696717360)) (lf 123154362794024)))) (node (node (node (node (lf 1335435) (lf 123154631229494) (lf 1335435) (lf 1335435)) (node (lf 827429) (lf 1053967664244621366) (lf 827429) (lf 827429)) (node (lf 44535388872717) (lf 936823495189987336) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 891809489148756016) (lf 8121147479) (lf 8121147479))) (node (node (lf 918813498284261508) (lf 128651921014870) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 9150503904843137646664) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 6272568606372032331796) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 5838921751) (lf 8412616103305648078876) (lf 5838921751) (lf 5838921751)) (node (lf 11732417495893935505438) (lf 9150621013826612281444) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 8191147084731138834454) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 2214846491) (lf 1117004865827602472) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 675614716802023432) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608659657) (lf 828755800930730020) (lf 128108608659657) (lf 128108608659657)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1008908580172857402) (lf 9463472261) (lf 9463472261)) (node (lf 126455515504774) (lf 9150485882748046737466) (lf 126455515504774) (lf 126455515504774)) (node (lf 936861435992506508) (lf 7231790286609372577804) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712122552) (lf 999907981276201030) (lf 16712122552) (lf 16712122552))) (node (node (lf 1695903) (lf 1053965467436007520) (lf 1695903) (lf 1695903)) (node (lf 450611) (lf 8634103157169387765832) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 828753600833699860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408169)) (node (node (lf 5972959241) (lf 8412697168098940895260) (lf 5972959241) (lf 5972959241)) (node (lf 106115691421881) (lf 101166076616740) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 891795195497594902) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 12819095703) (lf 1053967664244621352) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 6272631650169745866760) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245323) (lf 127555698196516) (lf 131407546245323) (lf 131407546245323)) (lf 837755301926486044))) (node (node (node (lf 1237127) (lf 1116998269764829248) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 9150620990736868098106) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 675616915825278988) (lf 13893198023) (lf 13893198023)) (node (lf 15973728446) (lf 936856480538820676) (lf 15973728446) (lf 15973728446))) (node (node (lf 14026940557) (lf 900805692213231644) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150621000632472748108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 127553281654804) (lf 52232909840411) (lf 52232909840411)) (lf 3408183)) (node (node (lf 120409073901723) (lf 119852807667752) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 6051162634893771505672) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 101165405241370) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 123705863938193) (lf 1008911876090232886) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455598217) (lf 6494019600652427411464) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 909828290939273254) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060139048))) (node (node (node (lf 352267) (lf 981896878013235276) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8265123235300205346880) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 1044931879968833548) (lf 123709085556937) (lf 123709085556937)) (lf 3178765)) (node (node (lf 12013723795) (lf 1116978477548355612) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1117021358502264918) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 828752501456273430) (lf 6510321741) (lf 6510321741)) (lf 3473729)) (node (node (lf 10478164980977407000588) (lf 1053947873035026472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953832472922519257092) (lf 828743704423596040) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808365639) (lf 127555698163744) (lf 61029808365639) (lf 61029808365639)) (lf 3391859)) (node (node (lf 11208532131) (lf 119852807929910) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 101164197281800) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007715) (lf 792726998811541546) (lf 1007715) (lf 1007715)) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p29687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c1314265810e0992750c0871d41099e0438266875f018c1d7407780ba01da04ec0830139028604180a0824f017c093407380ba01ca747c0851d1d0596042816482c702140b143b180c60ec21d9c06307653b3e1b78ece848301841204fad8bae193a7d5c55700513ea621b84889f4f1b5c366c7770d993e9621c864e9f47193c7d0c5d704493b260d9812b80be04aa3c3c0db0137020c04d412580be06cc09247418a663b22379c03f01b207ba12cc07d04b11b1e37a83208d4b1bcc19043b580c60ed212cc15104b21b1c35246f58e821bd235dc6bb0f0e1bc2772c0431dc91a7e3cb869e9f3f086c74e4f9d8366030a751c0871d451a36232859a814b1a340524f9b80863b127ccc0eb1e5f116c061468389722b1a333c0090cce1a0a092c125001e3cba7cbc0df03393e567a1867a9f0f0154040866d1f0d3e4e3bd87030e020cf238fc7990e3d3e46043828d0185103e044840e9f1f039c0f344138112104a7c6c061051e030a7c5c3c708ed3d2e0d3807d1e953e2605780c105693d2e07982d91e9516062c08ea49f0f111c02a836107820e92345c0a50d1619f403646918d220292333c7870ccd3e1605580bd05691a1e34380a49e733ce411a470d8e1a1e5c382837e8de71bcc052477f8f3e1dfc305476b809a0452379c68d0d471dac37946958d2a1a8a79fc009014a3cfc3324f8381ea3e02094c05f02513e0602f81c1024d3dfe02f80f51efd1c263c387089eff06cc09347178dee1c5a7bec20104411a2634480a49e830bbc0528f4102993dee7ba833c9ef313e4249850709c93dde153833c8dcf1e7c37346c78ed61b1a1d6c06308b20d9c1d64f49810603747a44f758f1a1bf27b9c6331ee3192c3c5879f0f393dbe1c985789edb1b5c361c7770d853dae05580b700dd3da602f80f50251123e247852c8e731e7c39c4f67855a0cda3c6c78f0f191a3e34780a49ecb04b416846e585820b4233cc3370cf21b927b1c1e106ad3d8616082ce9e6f036c79b4f5f85820bcc37287a90f1218ca7aec45d018519be06c866e9eb707fc1104f5980be06fc0924f5585823d527abc7870d7519f63c3867c9e97015c0528f4b02453d561678f0d05e53d4e3d486e49ea30b3c7a7cf1d0c6501c602080708d031e643404ea58c16192c752877c9e7b182c79e87509e93012404d46bd83c20d6a35bc19f02de19fe05280930d0e1e5c33f466f810600fc04d466d8e2e029433786908cc71adc35e86630cda19ec38a8f4900d93d3605283a50d161c463c3871080df010403746958f0e1a527a5c6950f0e1a2a7a4c00307493cde041818d1e6d3d1e3b586a49e8b0f8425146a18f321a827a1c7970e193d063508f3f8f321a220b3c08502cd3cf63d4877c8457021c1154ecd81123b3279dc66d0d791d863cf87609e731af4052866d0d1d08ae14b82648447088c008822a82d3021407e81689e6f011c04d407580ba01d23bac5f30ce719cc3ba4f3580c60d9c1d84f338026009c1104eb3808a3aca3cdc79b0c953cc607182b49e5f03840374f2d871e128a795c46b08791b8e04281688cef19dc3714f0d9e1a1b92104c20904161862794c11f173d3c9e2d0863a859b042410982cc9e4b14040e6852c9e47025c2224f218c3a18c278fc14702f53c1678286e49e3b1e2c369c79f0da53c6e24b8f198716128a338c78d0ce21bf419b4f178c460e8425e4f15892e129237cced1005119e633c86f89e27074c19c4f118df21b763d486dc9e1f0ab47574f0d8f521b42769c2d10dab192c76986d48f03047c16e47378f02182a354c7370f521aa234ec6290cb519d633a869c9e1701ac2668b9e9e13013411246ed8e7e1d343764f078f521cda782c7a90f113c0e0f0853a8e5f1ea43974f0186060c1416382629dff1ab477ec78f0da93bee107829904c53be631384c9023e12fa77bc29704c10abe15781d106793bd614a82629de7175c1c9843c9de31754202843c9ddf18c4776c52b091f1e343c78748890f121c057848e9dd70c0c183808704020a5c1314ee984020982773c32706053b9602e80e300dd3ad61b78eb49dc7045401182269dc302ac76fc0af0a393b7605780bf03cd3b6e03183ac80e3017407080708d2f1c4c3b586969db302d405d80289daf158c76ac64b0eaa3b4e3c787a09da3080c10286189d9f018c22f83ac9d9b11842094ecb80c618ec31583b49d93116c763c1b70a39190631586409d8b03840f7c05d00dd07ae05480b703d507a60f780ab03d13b0e314863e9d8314cc22d848c9d7f01741f080729d7b039c15b4ebb81ce3ae61a882b89d6f18a431685a49d6b022422f840a9d6302241b48eb09d67017407283df00e13ac6215845708153abe32583370f3a1e7c37d46358c42135431a4ead861e193a755c4fb0c8a0fd4754c4e31d4f192c39b8ea58f521e6a751c29904c93a8610382609d3f19141fa85ba9d3b18cc2af8e9b8f161d4e3cf87529d3309cc74bc64b0d9a1ddc3d14e958c8a13ec1fa84e69d2711f424280c29d23187c26786349d1f04140b24e8d8c4218d2745c499093600a2744c2ab0bed3a1e32382c5062a0bc2120c207052a0902742c4f90c8a141c24984e29d0713fc2114e819d02131c2658a669d03298c2688a749cff39fc4f384d1140139fe26384cb13d539f653e8a8d098a29aa73dc2ab04e539e6237847315b5) (ReplayFast.packedGroup 6 0x20403f90390676183430d862911a618cc3c586e70ec216ec81387670bb63574462865f052e175c1c987270af10cee46686af1176020403f865d0cb20c4c2ed829f0b7617b43b4845d0e021bbc29c902f038a2174155833aa073233481c865d0cb2118c14f85eca07318a4469861b0c1e40f4443807d010201fc81c86330f161d8481385bd0ece13cc30388c511560bdc2eb84fd108e193c18687d2a07b1abc45d807d00fe13ec28188ab0fa6144c24b84f109e605744239039104b0bdc1628824a0731abc45d86eb0eca1d9c82188c485eb40e417a88aa85f3183c32e81bb0cb20a7c2ea85e50c9e030c17c8483201e077c29c42f58d5e22ec289849709e213cc17a861b0c52234c319878b0dce1c7481e9041110d410e29a85370946115c0748393071e1222820c6af1176144c20288cd0c86409c81fc7650f05409e040807f0b7616f43b385db0c0e231432f85d70c9e409c17c8846a07b020403d842508d614d217ac6af1176144c24b84f309e201f403f865d0cb20c4c14f84630bda171430c82fd108e191c7e282f4a07301f404084e70926226a392c31306711abe392807d00f601fc35785010fa640de327830d108e0b0417b903d0dd51abe392903710ba40e442386af0c9d40ae32585f90c611abe03d807f20561abc81ec6cd100309dc10b8800a073191c03e807f207140de03e807f206e211c81dc64720731e6c1608f5305ed40de39290358616193a817c07d00fe0c4c17a8327108d40b616082f68e4f08041314725a06e1c94393902d110e17542eb88cd0ece2312816c08100f640b2393c7230e4e23142e990388e4f1c9c367807b00fe40d23b3c08100fe4092392d037010201ec3b387650e4a40bc2ea9039919a190c3c15037810201ec03f84ff110e17542eb88cd118a15042de87690d9e40d613b8219100140ce3c68762a0633dc4318502f910e40b62388424a0570c3481585010fa540ae03e807b061a1f4c0e7817ca0533de439d878d0c61409e03e807f05ed40962a085bca0470b2c810c00f0441407e326843ca03b012c04e4f95874a3e540364f2f836e03a4797501b8aa2172a70cd0191c3e0f2470c5019877a0f0c70d5017852611742f6501589da3a3a809c0e31d7f011475f501181ee06c40c181629fa7174c7e9500f82c6059c08284f0a01b0ad40608488a01703ac15a4fab8ab23eaa804c49709ed0dce1b983710c313d0603f82851e810a46148834520090d3e1a7864e86830d0432750079f4e09ca802c0eb05713f860738fe0a007112c34350018a6607b27ffc04d1ffb1db47fdc02302293fe61a5864e9fef17542e74ff58baa3ab27f9c5e50cb13fc60718e809fdf0a4415a4f599eb2003c0f74fed8a9615ca7f5c4f90ef93fa614982b49f3b017c7ce4fe781d612227f2c3491fc70a4475e4fe186920ae27efc32501853f7614881c31f313f6e2a885ce9fb314a423b4fd788ca0ed27eac46507653f4e2a585ce9fa3119476d4fcf89f63aba7e6c2c105e13f2e20f80929f93116476d4fc7859e1b4c37d83368d8f036c3634fc59ea61e6a7e1c3671db53f06013839a840b17541024fbf8e0e10541c04fbd838614727ddc36707693ee600c82209f6f3b441144ca9995204bc09e8d4499af19f40364ca9995204dc66b4fb58cd61b427d9c04303dd3ec61ae83a49f4b11641da4205844208142e74f8b81b6064404d474f8baa193a399c7330e9d3e1e0df812a9ebf15bc1114f5581be10dc04f436d8c961c0419c436b86da0dac30c4f4b83521a1a79cc6dd0da13b8e27d87209d070384740c04103dd39f63ce874b0a551ea607a8f6b024d1e9e392879c8f4b03d409346c79f4a1222353c6c70d4d1e8e02c8f388f4318847af46b781921ada3cfc44f1f0d198e02d86628f3303447c54797850e3d2a3c7c04d1dc51e167408e7c8eef191c7aa476d809a0882036c05500d916ee32185ba8b7b190c2de45b98c8616e22dbc6430b6d13a632284e889c71914271414d80fa0532119c0590465053e03e814e82a301f40a843a580b60e921fdc08107f50e8e02d83a2874f016c1d3423780b208da11ac0590469048e02b812287f302041fc409380f6024a3aac4711d050bc632382f089cf191427344e58c8a139217bc64705ed0bd632382f485e7191c179406f80be01ba39bc78f0e6d1cc63c787308dc31e3c37046c18f1e1b023a6c78f0ea91c863cf87848e3b1e7c39046c98f3e1b22355c79f0d551a1e3cb86868e071e5c38e47018e061c02377c7030ddd1b6e38186da8d9f1c0c36746c58e061b12359c7030d651d2e3a6874a8e7f1d3439f47338e9a1cca392c74d0e491ac63a686b08ecb1ddc3b2475d8eee1d72391c7770e451c6e3bb871a8eaf1ddc3ab466b8f5219aa3afc7a90ebd1d6e3d4875a8def1bdc3b647438dee1d0a385c6f70e15151e3cc85468ccb1e6433247078f321c1a325c7a70c951e763d2864a8f0b1e7432547838f46192a3bec7a10c95182e3c2860a8e9f1e0c305466b8efa182a2a3c74f0a8d002633580088cd319a400446658cca00227bcc6451ef13ebe3158f269df7021c77d4ef5810e3bd277bc0871ded3ba60438ee89d8303a4760440b8112102a051c0830145027e041809e8473018411c440d81121032208c089082108f6030823c8477018411d423f80c208fa134c08704d10986043826084c7)) (q (ReplayFast.packedGroup 6 0x1ebc044808300f20034043801f010a3f4c4658229043e35546358db91b3e05240a5808f011a094c12a83f29127051c632481b918602d405380890106206c46c85d5212d206e84488b309f2095c84488b30c8e1e0c1078fc50d9a0c4c0a387dd061e193c1a985d70542232c10f8272902f167c2b948138626196a3ecc089010a13d23e7c7cf18ba105c62b47cf8836107469c47cd8c520bbc31f47c5803e08e23ddc2cb0c3108161029091103e191c041808509f21f143dd830f0332205c0e2850709921f26825852c8f8b051c40f84f90c8e205c7538f78840b0bbc84887d5040a1eea377c2ef0f92426437787bb2112206c102c1470112020c0068087010a356c6328257012209bc4168813040a3552377c7c921060bbc84c87c5058a191c041800d010a1f3427e81470c963f146328ce30dde09bc1798d5505b23d6c6ac47cd85de1f2484c87c521121f3483a84cf11251f368448313112642343c48e908f8b42243e687cf0c42191c17787d90f8a13ec7b947d98c8e022404380850baa1f6412b86331ab638043c584dd0e411f3e84487cd0c42022404190a109f61f14221837b07261f3c10f905ca14318843238f72a13b11fc29d50998faa426440f509b84ae0fd470050998c420c3c0418085033604247a786e48f9342743e490890c8e426484d87cca133020c042830f0336042484c509b89f2426a84cd0990c691f2628f87bb061e1f2284ec6470a0242743cd90891e0e206c0a38f79102d427e28e865ea13b1404323909b8e421e2c31a50998f161b4c3725097888611041c5848ca12b0b44849c6db0f2a18c2848d0891035423e2ed865aa10f157c7a8c7570dad368615f810d05a132be15f82d0994b020c042819a8fab0c3c04180850fa9328610b8c67857e3d42631cefd1ec10fce1f883f31e7d31366268c6305b2319a64fc6d51ec1325e3c586d31ec1318612b8fc4915f18847b942ef85de0b9a3fcc089010a144c27a47d583c20662177c2ef061e35440f087d5061e35440f0835101060214844864f0336042415f800d003e088416886d70db63bf43ab88af0c8a1fe432548bf87ea16da3fcc089010e13ec27c88410ff2221410b85d518c222fc26e82571b4122be41e87f51146191c10b877d09fe22042eb85d5114e22bc41cc5410abd1f5640487c9903e0b043e482d10db6191c844908710351f2604180850f6f04240cd42efa1060bbc086801d001a0454059801f0472029c0f787bb0f6e1f2408f8f0b0f8222ac7d787cf044e1f5410d822f19f10bbe00e800d022a420c043808505de1eec3df82c505a21b4436e87c9058a32ba177c2ef003a003408a80b3003e08e405381ef2106020c0428c9f0fc620e408f8c9d16e6325c12383511941327e177801d001a045478a8c9e85df00740068115014e07bc8418083010e021440482ef05820b4436c86b1194a13f48484ca5a11e32940998b86a1233c5440d508f826a329678a817b028e206a177c2ef192e0d1c6524caf8c4e047c17782dc992f325c616816f1931327e84180b3003e08e41628087010a0b44368908d05de047c16c8893028e32ba177cc9f05de325a846c2c50dba3d4c179814711261e063138780a11722cc844c089010a4022843c4f90c9535460418085033131860418087010a31846a8826d1aa542162498e94a10702c400e8126a1031e0c33985f09f8b191c7e282f68eeb1dd43c1507f8f061d5c2ae503fa07e16e283cd0790c6541f63238720841f191c107507b8c420b7431890798cee1e5283bc2c11da541d604380851abe380c1778e2ca0e702cc05382b4a0e3012c04f420f84ae1e6c7a982f0841b08341078618a0df18641078306a0db03ac24543a78b0a0e9a835c5230a5230826c3d06b0a4214a46c3506b9cc214946c25069836a030a833c42f0c9d41960739063836e030a830c4670765417e14682b4a0bb158c74dce9b0c65416e2a08560a0b33dc47464d4f85563aba670c5f3195b19cc3c84ca9995232b4097813d1a9e16cc68b4cad99c204dc64f85b31959338666285b319c1415e6228137185941562e885d50815414e170863ea0a3137c1fc504f87960f1c69d504d834a03cc0a6504b8e961e72824c087052e030a823c5d50b99411621c88d281fb06e407e8126a08706ec17f829706610aee06e809e85670aec05682b2a0833bf437e503d86b63f7429d50398a7e157a81bc0f702c540be1c584aaa04f125c2514f7585323ba26aec7830ce617da469c0df013d233615f86db059d231624b84a89177125c1c984a891570e3c255489b8dd23bf437248878a96172a42ec1e106a9211e20284f0904b1d1c295480186f6128a3e9c15d09e51c1e383872a8d5f1abc16847ad86f615723b3c11309511bae2a7854d00511abe2fe863089d3125c278433b82ba0be624b84f285eb0bd439e86cd00f601fc40041df9eea0ce20ecc1df03b2030a17ac6af117613a43d6807900fa01fc17a833b0ece22ac17c88870a061f4c24b84f302ba211c41282f500f21eb435788bb09d20cec3b388ab05f2221c24b84f10a061f4c37486eb0f1a1b3442e889b0c9e16fc32c489b8c3618a431988d290bb01ec03f830f10ba1da6155827485f3101427a82f909e11d9e03e807b00fe13f427d87d3110e175481b44e980fa020428285131156226c24984e88677233481e888700fa) (ReplayFast.packedGroup 6 0x2dc05481ed1cad362e6fc8bfa800f11cc40e4001800e00047ca4d419a8204cc6c54e5780be0174855411b843e33fa08cc11b02323cfa6fcc3c1078e38c26a4c2d9104521c64388d0f8c5218ea438d0a11cae37e4687806100be42fc40688711a92426c68650bf8b4621c685090c110e237e4030800b00323b0c11390a71a3e36641a882491ba9429e1228247217e0d446d850a19cae437468748719cae37e405c80b70152018402e800b00322f6476186290c7621c40f68bb72142168c15c8bf3044e2f3412190a690e3017c02e8b9f211a018402e8bd900be2e7c005801910e2089c5e6824317e60d1460282d90436208272bc05d1bf2343c054806100be002c00c8ec30c5218ec8718e57173e2f648468d49044e2f341218bf321cf0d147f4869c9caf018c030805f0782438469f8df1068e395c03590e585b21f7a871c0b7015207b487080b7015207b402e8bb70172429c239885705720ab45f950e180c6017c1e08d3f21bf04cc6c450dd88d6018c02e87f70fd20f9c1c584710fd9436e7138b8f026a2eaa713c06100be04dc09f8cea9bf3343c235806300ba37e46e583eb0c723b0a6fcc63b1b9637e47134fc7857e3f1a6a4c59d10e211cc6a450d9896633e286bc21b10b14356031806100ba2f5c6cacd950492374a869c06300c201741df83cb17ad434624b851ca19f3ed416750cd84364322438c59d0b4621c2865c243048a2fca864d039218f3d4416750c586ba0dfa861c06300ba30a42c28c149a1f343c860c2e11d8542fe02f805d217b340c5e681331ad142ee5bb90b982622e3285bc247027a32da6b8cb9302622df268fc06100be01745ec8d0d026635c2687c6291d86018402f805d0016006431d8d0f1c4e2f646fa8d0d1a3e089c6cc81331ae20d446ea82492119347e05d80a91a3d42d6030805f00ba42d45c7813d193942d6030805d026e04c45bc4bbd80c2017c02e8bbca167191479e4e279b96168c713800b0032089c030805f099220743fb88b5023e086c67c4e2780160064113806100be01743f8889704362ef65de813719f1343e314863b1a1e372c6fcc5a1216642c26e5cdcb112a134c4304dcb899213344344d49903a08bc45c4d0f817602a402f805d001600646878b9f183e42343148fa50c762fcc1218bcd044e347e2d1848c9a1f3b0c687805f1a8e42341238e2306a204cc6c64d0f9a1e02ec05b851d0c5218ec24b84a307ba3f12687c06100be002c00c8d1f180e343c6a58df9211a091473b8dcb044e168c6a44d0f80c2017c7138d0f1a3e301c859862b0c7616846a450b3899239c640e88b9045e1fda713cd1f026e301a712c5d50bd9301e031805f00ba30945d084b3182d2ee602f805d1742205409a8c07068e2ee268fc05f00c2017468f8df917b604dc6874d1f8fe23b0c314865d1ce2347c05c80a9048e091415c86290c76002c00c8e251b663f142d182269a3f017c1a287f1048e389c09b8d1e9ce318a431d805d18423f142d090b09a93017c03180bb015212347388d491cce0f0c2598860a163226440a822f0fe142be5ff8135172942ae65890ab16fe017c02e90ad825a2e52855c05f196201745d74cb1996204cc09c8ca2996332c40978ceea15307b418781e6980f017c02e8ba105b2301a853c7f703a61f92852c24317e93e8600580191f41428e36982d08e8b1d1477c50a190d2074c427509b823e218284cc2171781425e05c80a905714246193830b06ad42363f8811f0fbd422e12382451b4d420e3f48871901a08bc438507580c601842a485969fb7002c00c82268e8b1cbc3a24fc5817602a42464fa5817202a415a4f7584fa1e8a331c66304693c4678883389ec7184c30b82109eb70d741dd83a29c1b24d4263894499af11dc66b872c98af00fc62b4e018026006c01080271d16129a1d7c467075d367e2a885d09ab70da42054d5789da1b8a6aac20904712f8e136826317c534e6186864e98d70694079812298cb015c0d6868e98c30d1c1a6830098bb0ddc30c4c5781b201ca5a4c399009a15e20c5c18b206d2ce60f184830a71224e0cc819d01ee1b8a426c4630b8a0ddc206484183b214e239ec7650e7920f63af86d09037087c10b87fa902f1e2c3a9855c8d5313940bec6a902f9202631686588fc70fa47d283ec8f9b010403a47bf8a8215723d7c7af0eae157c2fd86070c663c7416947af8dae1e4416987a78bfa18ca377c64d1ec518f63268199032e011c04f44419eea172a1f9c405088509662a4881684ab1e0c391842884a713fc3d38754840b17742a185b683f3012c051414b8112021c7ed408f8e9a1dca046c6290c7901e603c87cd109a0bbc40486212106023c1898633011a188404380850f161e2436e87210c8a180c3218b49165a2ce416d828303f206940798258811f01e41778809210602cc053801f011d05261c783e8811f05243f1408d811e21043ea87bf09fa02320a4c2a904720ad468c8dd105b23832047c4f9011b422441e407985de3b0c03c87d5040a1bbc17787dd011a422c3ea87dd058a051c27e808f18c22362047c08901060034043801f010a3f4c2ea88cb0882173c23f85510b4a08a410f8d56811b020c042888f0122422444988b280f3081416286ef05de022404387cd211222cc40d888f00f2426c46c40798dde1f341778205058a206c44790891166))) (q (q (ReplayFast.packedGroup 6 0x12ec1e18b6d1766017c0c98d9117d304cc6a641939712062c25d83c316da017c00c8be91a3a43bc681819317e309c462f4be99712062c25d83c317662fa40998d7897d32e240c584bb07862ecc68f818b048e370c5c44be3843e0b545dccf510ac52db65b683c3077a0edc05d80b9015200643278b27203212242ea843904c632341368e0696db0f0c1de83c1076e006c00580191ce6397c711864f21de15ac6e4839b087609c464944bb971212ec0c5806300be2db45dc83cb026e34f25dcc06319a20edc05c801b0016006471e8e65078e396c877853b1b8a2ecc327856b1d760e6c70f843b21f92db60c5805f00c62ee469f84bb17122db429990de9773062c25d8b8916da14cc031805f17723502593c0bb01522c9a5dcc18b079212ec5c48b6d0a66018c5dc8d8300c6017c0998d34977302a41db80bb09122e240c5801921de10d43278bb917d22fd4150824721a92ee6327801700164374031805f212e04dc68d4b6d876e02ec05480631cd60f241e58e5d1cce14dc5d98c1a831712ec5c483b700c601740c5879716da30546098c19078a302402e8063003243bc5e380b90036002c29d8bb30c9e15ac75d839b17da10ec1388b6896db1e5c02e83b70172006c005801916da307c61383b9181e43bc5e6853b1766193c2b58ebb07362fcc21d827116dd2db63cb805d076e0efc1dd8c23181a017405c801b0016006429d8bb30c9e15ac75d839b17e210ec2ea8be316d92ece00b800b031e04523cbc06300ba2fec5ff83bf17f9062e5c484bb1772017c02e853303162e545ff8135175d062e1db80bb0152122425d8b891772062c3cb41938152002c0c94b5d9eae08d23cbc797017202a402e801916ba2ecc32785d508720ad41318b6f18422fca5d9c05d179a01845ec80b917662fcc1218dc397d22fd615587e497d3005c00590dc96bb14cc031805f00ba2d745cd813517692ece1a5900496bb017c02e83bb173204d45d9442b84863dd20c5c437171210d40c5842b1a1e0baa215d0350856336c3cbc0190ed910ae02e864f06962fd20c5c435086e10ac25d8b89177214cc05b806300c2017c02e801921de2d7481a8cdb0c9e0cfc1a5818b17d22fb45e98bf3175a2e4c5f78b65174a12cc22780c90f2d35265c68bcd026a2ea266dc0b900ba00641308c2116be09ac5b14b5d971210d400b800b0c9e2d74186811497b73d3c6574b5d886e12ec5c48bb90172401400c90ef0a6601745ed82611842017c02e8b6f16ba04d45ad4c2184da09c45df4c1185562142600c5e10cb52f6e02f805d17e62eb409a8b9297730174600805d00c6305c61283bb18220efc6108c0700c22f6c1db80bb016e02a429b8bb903ca063c60dc64f164f10d42444883983610745b6452fa1261b9225dcdc30a5e21c4460806300c212ec1e083c321a2434c45c8cdb112a187c318878b0f221d4c33990f10c5a166c2ed85f0897714bc25d88711182017444a84cb184d12ee6e1852f10e223045c4805f00ba43d46128b9f164e43b425090d31172225425b84bb1a9218c41bd806300c21e2c3c887530e3643c41e8859b0c32178415e88bd0efe11bc2a08883072622d2869c3a1112943461de83c1076e02ec054848d1cbd370e6e180bb016e018c87a8e6b21a2128a6e1c52f1712018c02e80191b8611ac66e90f521a543fe05b80a900c6079c0c690fd84e2323a6e1c52f171202ec05483b7091a370a87dc5fd05a143d6297887121ea23026f7c78b0da632ba6e1c06300c2017400c8def1b86304a87ac4cb1129434e60a8dc399a243bc87a8cd299bb018c0308df121a637ba669cdc50796370a668ce69079639b2660ccd3079633525c4c05d00c62e245c1805f194e04dc66a4cb9876e3f125c4cb890786337c5c4852f076e33747e283bd078233446608fdb197133060308cc121eb09143fb4cdd97120f0c1e08cdd19b2017c2998cab026632ca5c4c05d17120edc87a8dcb170d43d602e805f16e643d45ba8135170d07ee0fe81fb0cd543e631890f78cd61e2287ac533170b2e1c1df8b84a1e30dec29e85650aba22d2297c51f0a5d43761878114a14b08bc401452f90e24374297424d8dae1b0c126452f88e614bc1db80bb015201742468c1e97bb42945ee47db8fb6073c42f50ed817602dc02e84a3092e147461283bb18211fb62d785ad0a9215e208cc27d00a61a3c79d811904651ade03e86b68a5f11cc1db90ed07861fb431b87930e9643c429750f38a7e1572878c0bb0152017c24690eb8266351a3f6d0ed07860ef487587ed08e60edc43880bb0152018400c848d1bea397c8778dc9048a200a877c56f1e1143b643890dd08e60edc8764cdb876e02ec05483c319b543b605d80a900c643ba875d0eb21d943be2468e64a1db21c486e80631cd943ae1e18473076e02ec0548cdb891a39ca3f6c473076e02ec05487ed091a336a2ccc6d305a916562cc860d0b291fb623983b7017602a403187ed091a334a3f6c473076e0ef41e18fc519a21fb443885ae9ddb02dc05481ec8fdb01846608871072615bc65c824510061fb431b84ff1dd943a61de8e348327064c04d4fdb8ade3f6a871c4050b95437626884c51141430e1a381eca17f0d841fc4d4980c201745ec805f173e194431686552186352460250ab843e2322850c78b0da60b3a84dc21b1ec13e5610f85629caf) (ReplayFast.packedGroup 6 0x38403b479f81a21e7a1d3c455074d2e860658fca8193111c5d04035806a0322712c2931d75387e0718f589c3b0c2c77348878ba6221a082c1bd020938660de90148b8f171c77d4e09852a3a82703c6450c953726207840d092e0da425440018b0a00026e2c15d09e936b60ae84f30c2e0c1a5f7c4690532030a5e4cbef1792091c6d64bef848609145f74dc39dfe0b426cac4710a55363608484a89b0b19143c14d838c8e1e0a6abc6110601350615083569a7b087c13b4d358f1a18ca66ec1e10a71336e2ce863a99b307fc11c4cd38436157a668c46b0a75332e2518cc98c1e18ea661c3270cb5330610c903899730a3c11f4ca78046003c1134c9383fe08f2646c40b1fa531968198630984b152c2e98574984741542e64c218bee32b431b4c1981be0282331c463053217242f640018002198a082c1051aad30460f9828704652fee0de903697d713f478f4ba38c320dac2aac55500512e861af841707f10ebe2c683ae9733081c77a4b8980a208925b4cd95048e2da22abc5d50aae100c2e5470d842e087c474431d8c8e0c72383c3c5083e00e4224835d0e0e1c347ad4707878a107c01c80cb09920dfc38384768cdb01f407981a51e7d06a603e805b095e06a43368f5a902f187429f88170c651eae15f8ea48a67122c1f34067817602e47124007800e1eac03383b70a660f0c02f83c11a8e0ef469d8d4d1f4a34745c48c5f1fb609c4681453380be01740308b9f171e0efc1dd8b9d17322e8c7d28b93197214cc5d084af1fb62e3412187f08a67017c02e8b9f0a662e9e09d8b8a885707cc2154b6d88d62c9e28985388cff412c298419189de0592003c067025e019c098800683170c4c32e400780ce001c077c1090955001e02e8067025a2edc0308bd917f61eac08483b7016e02a40c58c1f01de07b41a38c0505b2001a077c7ab076e019c0848bfb00ba04b45db818b16da02dc00d8017001600640778351069a07845f9864f0ad63c54252839b02ca185c21d8ee71f46336a077c3b70f560174033810917f604b45db818b183e11245b6806117b202e405b80a900a6006c00581e502d603bc3278ebb0ad62fcc1cd827d01ae105421d8c1116de047403d80350cfd03be0b5844900ba03bc05c80b700a600640c88187061a2dbc5d38261019606945f28f41066230120c5c05d016e02a45f58b27183a3f14299864f184a2e1425c81e5030e062c5d34bfb80ce01745fd812f02622ffa5fdc7ab00be01745ca83c31a55199e1b08666971302ec0548fa88f57019c3d5812f17112fae78a8eb09713018c02f813d1a7d2e06155833c96d309146d540c982e2032404947ab80ce0174031805f173604c460a47978c1e1292363c5730977184c254448d995a17c221bc00b1f710e762a48572869f1e4431b41938db60b520c5c4f509be224208cc11917f60f24718411987860eec5fc40cf8c3e18c2033c18b0a0a018402f805d0032064c21b8797069e019c067845316da04645f98c1f173e2f6406b827d077212e460787ab21de31945e68f3b03e6090c11982d9180a14d405b80a92186323208cc505076e14d46e540cf80c60174282805f182630545cd8521096214d444a406780c6017c0338cdd019e0f2c69e8e1d09622da2067c06319a2141402f80191cca387c69f83c71cb643bc669853521fe437a033c06100be006422984bb077a0f0c1e08e5f1bea351c71190ef035a12e406782471b921eac03381f31eea0e7408c443783260edc05d80a900be006424686c7077a0f0c5c08cab1a3a34ec6a690ef1a06122421b8bf09703062c36384b9076e064c2468cb9077a0f0c5f58b8116d2332a5c0c4b9076e14145c08b8916d240625f5c50500c2330c5f58dec8d8f062c2468cb90a0a0edc031805f0d8e34fc65383c917022e2469a46c78316064c2468cb90a0a0edc03186c7199238645f5cb8117111b1e0c5848d197214141db80bb017202a40318019026e04cc66a8d891702193c3638489191e1754131826d1c112e0e3198f1d05a12da612387f0891b32e42468193031614141db80bb017202a402e800b00322e045b48bf30912193c2ea843904c62e0c5b74b69831612340c9850517020edc05d80b90152018c02e800b003212245f58bed0c9e175421c826317062da25f5c0a9076e02ec2448505170201741dd8b8917d6017405c800b0032193c2ea843904c62d9c5c1cfa318412e065d98536891b064c0c58505076e018c02f805d16fa2e0c5bf8b73170e12e41dd8b81164e304405d80a9091a2e16327834d0a6d0d3e031834f19820f0c1e08cd8869f018c02e8b851705064e0c58193069e1e5c1a59096869f193428283b7017602e4054848d0a6e0d3c8024193876e018c02e81930f2e30645fd8bff07762e245fc4c1980c6017c60c8e3d026e349260cc797076e0ef41e18e3717132c9c327479780c61e5c5c483c30782391a5c4ce3d079638ea5b6c05d09762db41df8c228327062c28281930a6e2e2225dc3c309752e261db8fc5171230646e58c8d80be01745db8c1f173e149460dc4b91129306602f83c1078643ac6c64b89876e3f140318b891b9643847324b898a0a018c02f805d176a30548358b9b096222525b6c05d184d12ee1e08e72832702e40548eb883173e945c4818b09762db41e183bd00be2ecc0c98d85026634ea0c9cb890316)) (q (ReplayFast.packedGroup 6 0x180c3be4eeb89fe13e44fa4b03a1fe110a4efd0271dd62c0c7e784a9021246944ef4e07851a098a302cb05163a286c56d83f5057e0b4436b86d10eca3c1c10284e316361814316908f0b6d277e282830d13be474c15f82d10db6381c34e846923af3b1c28e8d51234f06f48d34e07960a45dc70351d39432282c4fb8eab092628027e7cb03061a47341938313234a183c7758fce96073bac8e991a516053aee19391c51cd6355c32f861b0c5a2bcc5828b1d14362b6c12885db1d762c6a581c4a90212277c7358b05143645dc3228eb093bf0c4c1938b030c86277c15f82d10db61b4c32586fb22d247561558336a3a744f48d2860f238a3bac1898fcfa0a6474a4efd1a11a9e277a581cad916062a2c15586451f9d474e5828a8d22ee19146a74ebb857e3a7c24985431d753bae8138eeaa3a30c9c7808305239f0a6432d51ad8c3e18845004eeb89463bac18691a5239a0c9c8d651cd8c2e183c18181bd23971474234865aa393030428e4eeb9dd6128a2e3c3010b8e1862775c30d1dd6183c8e291ad895604248e091ad238f0afc3108b82a3832bc426791c0a38b0c9c32e51c38f363c1c74a51c195b22c0c50c864509f641628d6ca0b234227dc8d689dea37f17f415f91a1206146c656c8b0315762bc427d864523613bae25185d7061a184c30b8f6f1dd647048df8442a383185c18685d70c263dbc77584990826115c22291bf831212aa8dec47109fe39f28ddc39306d210328dcc2c70a9e18628dbd17715b646cc55e48258a0e209474251b588e62a5a6c6c4910c1236328d9c78307ea1c8c2378422a363187c2659030a35f0af416751ad8c861e6c78382ab09463abc248861706263a548d5c14506054406309854f0a9a440425451a9842e0b3a8d3c0bd03863c0280ac5d7202946962eb8d38a347042484a51a1941613ec4fb519f9da208823dbc30d0d961bf419b833d06260714180819d04a2022c13a42778efa1e0c77e86cd05a609dc04587b6a33b085c892519b8d5a06028ccc5db0be5109623880910849465e7ca808f1d112ca60488b28a32b087c76b519384e20b52496c50109fe24b28c8c73b0e623be28c7c7310e75450e231912c9d430c2c7509142a31b187c818518b8556087c7e34ee79dce17e43019094a313084c8c1505d843e1ebe3d7810920ba461e1bd84aaa0bb087c82e8f950bfa431a6c6cd8d05a1461630984a2a3073e8c31b46ad8d5a1acc77e864b0c060b428c0c21f224a45fe7a89038a2fb124c271517b89fe13e456951798122370a8bbd17709f613e456d5177960a13fc56a517585ce0d528b9cb0b09f22c5a8b8c49315f945be8b78b0509fa25228b7c4f90a02250a8b6c30706060a5c131516b942a13e4506411b823e046a8b4ca6f14e213ec53f4a6f89f213fc53750a38c6212a43c581092145458677e874d05a645842b04dc3857e04346e1817ea2cf125c2518f1506d24596027839a9dcf40c43be85fd1dcd161e2a18586a2c7085c4db516186f636328afd08705a945768ae892f09fe25228aec5030a022b6a069c0d30855455e8ab84ff0a0224aa8adc1091e29456628188e6a2af2b5c2818944a2ab125c8a9c05122a30134254514f9dfa4492338c6710c653a6e74d87bea29b0a9c7e34ed59daa1efa8a4c6db2291452e0a28251060d43e615f90f8a29317f41675147812206028a2c02304c5450e1938d56a2830afc38682cea27f1df477e91228b0f0e84265858682bf057c19784f3227b183c32e45878b0e18c289dc75b0f11161e3c8875d0b0d44e615f86250cd544de7a882d4a26b449c50d5133843e44368868e8ca263087c850c2bf214218c2897d04105a944b63148658a257187431951298092028a893c21f224b0afc1674dad861a36b262ec37518b9064e0c9864aa247087c16a44278122109a466c8cd0c954486024809ca22f0afc88b511f839e0db288ecf5105a5446e22b8534a233037c04e511784260b3a88ac49f02c213ca889c6111c39355e6ab865ca223001c434510f8c86150476a855ea21b0afc850510b8c56166a884c6e505a20afc4e851079606131c57451059f4618c2881c0891d16128c25283692203044401450ff8826115c22250fd839a244287dc4d509ae2ada876d0fb21da135455d50fb958a2c742628afe8ecf0e543b350f581ee0452878d0110a6d43b626884cb15e143ae18a81dea1c3001c43b484f800e213a439c00710e543761c590dca1bf1fb42bd50dd822a12a2376c6ed05ed397630f8e5c904b1ce441250d582121b92869c10905a1434615f82d2a12712040614f7b9ef618c2835c6210c650dde1bb8412a0ab18b42a4859a9e1b3c347e6504b8c8e41da134c463053209a2819c62d0b3509a613480270825319630e8c65040940561c68258a00b428431b4ea1864e3a827edc7210efa1e2c77e90fb0c650e762ce839c9f971dc42f84fb98a82334a7d4c11f1e153e8e2cc878a9eeb410419e4f598026089a7abc1b106ad3d3e00c80b904d13d068168f0d1ec13c7e1d085869e3b11fc29a4efb8742335277ac6db05a137be6f78e8c83bf077c7464ee79dfa0b4275dc7370ec53ae60d880c29d631df477e8cae9d4b0ab46ae4ea18cbe197431686629cd718a432e4e679ee218da72ec4c72061335e0e7867e8d5313f435447a181a2335a229c6470f4106a622981a89c63) (ReplayFast.packedGroup 6 0x3874193815501fa0c045098251173247dc15f923104c6401c3b1820103ba16e406185db023e197c32d8cf908ca18b46808585161d29be0e9811f19dd1ede5378d9520de05748e98b11150e26d45098aeb043e150415392310f6d41be6ca830d060641bc1898a87136a284c10f914c94df087c5374d6782ba41ba537cd9505d602d41118a6f030605746b381d3150d29be0848d95061a0c0c189906f150e29bc509506f861a0c0c24b833b0caa41ba923c61f0c4227fa803c25105fe0d5c1509007059d4916154824e9d4f3a9c7bc8af8a4872a3c32183131d5e0a9c4e04f3f888e3cfa919c21f1f9d0d3e3ab834ea4131c843cd910f0ee21d7c2f9826b2449452e3c687b6a1f3188487c5135943648cc89a4e95a2963a528feca27141247f450951dba3b61b42200c15d092e482427b876708014906186815d238148fe154806b049d48f63ac87530e021dc419b91ed0be5433e15f90cea4771ce42725239843e0afc3358751107148de4cb84fb135948d6735920b0a3948ce31382bf1f6948c615f87370922458213bc21f057e09da39bc2bf0c4e1cda917c145032d19fe238867e829b0aac0a6522d8e4248ae37d8b80a4530dec2b052278e022e02412c30d032e209405e81b51e0148962a085b894df0afc537522184364882837d06f22d93b563218ed48803100476c4d95861a365486052238ece0e1c76c5221a24a3d4441c521f83a63dd290ec21f218f431c41c521b8efa3bf43a69219859e485e303855ea42b11cc0e982ab1f273e4c2fb51fb85563a248fd8336811f023c2fb52138c8a190c584521181c2067234dc6d30d35483e2a186250bba48361178588a3fb3de439f91fca4171a742348e6aa4130c348b68307092e0832903c4610a39424e23c90928e7b1cf42db500982ba4022902c5d90c9d4646249850723223de2901c373076948062b98051044147fe2d18d0ea3fb190c3ce51fb8ce61bfa8fcc505225947de0608299213d47d61568c20a3e70554234851ca3e3040409451ef8c5a196a8f6c5db23d70c4c34e518fa31e3a12795c3ef1e5547a665685f6a3c713548f151e785560aa44bd51e5855217ca8f1c471055230828eec2ab0ee9476e78384e48ef31d2c3bc51d9a34e475e025819aa3ab124c2838ef8a3a30aac2f94d95a38205746ca476f8eb61dba8e0c32723a146fe230840ca377176c32c51b9842e26d28dac29d047146ce1008e06a36315242bb47858a0a19720a6c1d3067903c6078814c8cd3138c3c284e6829b05347a38668a34f065c0cd80db013d45a630182cea1ef18742a190f71e41450e2eb801301320e5c5815111855209ca87fc2bf0c420b6a00ac30d06060c1400a82c703bd005604280151dbd43b67398d910a4a39da847ced90601077e0ef91b89d77021400f916c9b2b18a419391c50d3a11a428e80b1234d2d4608884a8951711848a14a7189263be23c2c1451d7518162a185dd0b71077e05c8262816b02d40ef84970676057428c91bb09ed077e05a830d1b2a18145a880b507260c341c781df1516193c084856b0f0a13548bb8a709dbf0c0c18280871db11e1608484870f0a45dc0848a709d7714148894a71a3a643fc76947859dce46c473941df890e1e140ef82e514e611c4723460596a202d41c9838f06f618145384dcb810a021c1824605861a2a2c0848605236e372a302c32722ee474c75d85050c09372e8d691c10c8646fc8ee4a8b864e129430791c50cb63b7c53fc4691d8d29c68b4908f151629fc53891b314cd2d4605a830d16a23656327856b1a1d2d4605a8399071e0e241c98d95061a0ccc8e68b511b9643b476c864309aa45dc325879b0e021b6c78391b523ae0c342528491222246ac8ec51b589922baa888c31323a92d4619982e5061a473420884871c8a391c5a891b10c961c0436d911121c23b648dc8023025246d48ebc10905a243fe30482bf21fd46d6695830d094a124487f91d506260b641808b991bc544468889030a36313fc27c91b4a223188430f8a0713e60fd44ff4d95861a0ccc8e680b507120e4c1cc838f06f6444476c8d950c8646c48db91ad237e18c484a878d021244028e6c0a7016207b46a851b9861a3b64014815922d946de26784d715453b7e186819d032e41c40aa8edea36346dc582510185561eda76cc2c7059200a26cad1b1163902d681380b493bf13fc6ca418b89fe3b4a05ac18b0a0a0c344ef862910e247348dc91d70952044c08880b508c2119476c910106f1473618689df031618a48e6832720a5277e4ef84a2a3a30c1418180870c2247424efd1a5031614144ef830d09224734189832723b6077c5498a871d5629ca8edc4ab021229bc15f91da94df0b443698a6e8317062c2515113a22647128f0c32706a9477e1939174a3bb0b4484a8efd22ee474c3be418b8c1e4714829818aa3b73bac815872114df1bec789418ba34a12444ef818b21fe45dc8e9877d1dfa276615f80ef05a1062e30791c5234a277c0c581df89aa077a0c5d13d062613540c54825832e066c06d81ec83bf29bc0ef8621211e40c20efca6f13ba27644ed89e308e220920c5c60f0316074c0ef418b9dd640ac0c58d4ea3b33a547bc8acea3a719143218b10a1ff284c50489fd144e141c755508f8c8a190c542482587ea2092815c6450c862842802c79520553f3e31b878d200a)))) (q (q (q (ReplayFast.packedGroup 6 0x46ee8df84f6a36f055c279508b800e2f0c3f44aa389722a8a728c1d31eed2f0e7288bc32116364a107c2c1041d46b626a91b68497085c125518d842e3d828bdc1010c3144762a585cf1efa15d27aac04b1ea939468bd911c9c8b001c3f44e2d853a08ea6afce471c8a378c7168e3d17fe39446af82890b0a069c3cf517b8492090c5ea51739806385c8a5c2471bcd44d674580290222129288ecdd121162f9a1b5c2cb06d503e607c80fb0c31443e2ce862b0b2d440616082bf139d416e2378d5ca0b326ec1178b1aa053127c27945998b321dc2803c3151f8d3f7e2398471152d3aee1918fde802b3aec00a4ea78526196a46cc21f22bd077e23283ea802b00540ef80b5116e133c46c84d71551236626b85410c86279c2b0c6210ac12326216864e916f3c6c75341dfa182077c30b82bd1e32129425190e102120dec464905b11b1077e45b81de9f972ee41674015861a005432785d91d7702d4186864f03c214ec21a84a30c2e0c9c0ef45b383c20c348ef4015802a16cc30b84a50c5e0b9416381130452087c6dd4d6794c6047c4eb45b3802a02d41868d670c9e176475d8ea70b653aee1868ebb016a10040ef832d1f953a9e1c5847f1e3212ac24c853b0a6a0634701cecd087d16ce003913310190bee0ae84f684b712641c384a2823716bc2c84015816a0c3432785d90236077c30b84a509461d9c1c38435002a060c29d41df816a0c3475d840106020bec12d82990cb6183c2518767070e077a17dcea71f95046e05a830d0c9e176419788b70c2e0b1c16482fb09461d9c114812720ce10d429a8657200e0b94701811b1ca216cc72250078c22414a45bc32f065a02d4186864f1d763f2c00c916d200e060c25284ab09220e2c45b50078a7611fc21a84a3092222de0038873101a218432188b69f97062c78fc5350a7614540ec411b944e046c57f4ea78032098a74ec11f1a55365628987d29613177478f4ad78ea63f2a45bc627114f150491c48259e7a40e2200c30d065e05541814277865a473c180418b890611ec06140b5816a365413b818b162e18d413b818b016a100445b88b5114e185c6ca8b17142a188415e9095021212a44648ad709f6209458048c98c2e488a412c8a7016a09dc6ca818b162e285431082bd212a042445b815d24822092453c18b016a09dc50a8277031602d46b38b0115da124c6ca8b170c3e2c5432182bf212a18c487b81090f1a2c4c3168e9d22022a22200c277031602d42008d95162e18d62678aec880309dc05a818b162a190c6ca8b17231a2bb20c5c2771b2a02d40c58b21114e18d427c84011611229e2638af68c6b02d413b818b15ee02d46ca827703162c8430f8401242640c2200c0b51b2a09dc0c58b21223a359a0c5c401031618448d6418b84ee359c05a863509f228340c5863504ee02d42008d670c4213e457284c70c621e2c3b08277016a0c341938e9d060218b41288605160d18d605a84011ace062c13b84d50c8618d48149059140518d63219059141910060c58277016a100431a82bd0c2e23248bd916b09f21d9c31088a7114a2b9476c84c7070e428a464c6431cba280c15f91348c6b062c05a8277080218d48b584f90c420afc5408ae5098e0aac84a8e8d0212452a31ac18b016a09dc32187210f16397431a8a0288630714045819c8803062c3218277016a0c3424b815d1ace1f4c84484f7057a184428c843102120b4436d87951da613fc46484010c6a27e2464c6351041062e05a82771b2a190c186818b238205140ae8b0b22e63a9a0c5c8c90c2e02d413b8d950c86062c8b982bd2269372608484a4919309dc6ca80b50c86062c8b98b0b061a232246bca2102123ac2464c6430f363c1c921910f15f1062e05a82771b2a2324465830d092e05746b387d309ee0af4308851908621004084818b15b909de6ca8277057a235c6e48b1d1432087c16786db0f2a41aa46bc27705920b1c30b8d951b92401c25284a30226135446c88d70052134c1c18ac4a00f372413b9007223a46ec27c9133142146ee13b9007057a401436d821f059d447615e8617061a05743e984f708c210c408490950c3e188450350079b92365413b8617223a474c58884f9200d44766e48d95043e235c46c8277058e184430b80b5061a05743e984f70802470428c843115c2044c27f82e504522cfc803505b843e447482d5135a26a12928d6d2411d3946ae26389fea1430af47694e9d861a0c9c8e091c523e6196a6e4c277057a4872218c4a9033610c46e4427784ee3a7410f8d95163a2bc430f8a19099e42828a7c64309f6470a89ac1091da53a7610f91350a8209dc8d68e9c8aab154c2aa513584ee36546b38b050a82190c5798493226945360ae8302a0df0e1c254427784ee135483751318212461a887d1ab1ef141be837827709f248ca883d22f1ef140a630f90291c39433e2a08f9ea0530514814434f869e157a2b0c21f219e124410f82bf059e1b5c3ab88010ac141be13b8d67248e087c83785411d3941be9238a11220e44c2803c21f0f6e1df25ccc50523751ede3a68efd05aa0b3c0848607245212a213bc7b71b2a2e640a282769733087c27c864509b21df48a791fc84ef36543db84f90c8a0c34183825104ee087c5cc427784ee289a5ccc4f9221d1ede3db8d951ace2c442a08aeb1162474c1868ebb043e) (ReplayFast.packedGroup 6 0x287c2ee88bd05ae0b6c15e82c5107e0c9c70e909f1bd6197c27788870b4d0b5e40e8895017202a4031806100be0ad41548dd31a0e2d142bf84b705ae1dfa50fce71103a22e405d80b9016e018400c8dfb0b12169c29e86070a860b6c45e8313110e174c32d909f0cbe173430884ef1c3a0982508c4bb0af123f6003886900c2018c2ca859f116a40cc29e882b903a18847cf471980c2018c38c90552066154445e88b50b2a001c43485a11182209e00388690c2602ec054806300ba225478c861f09163a6c1bd83e68e33215c05480b9057222e4413882b1182187431987950e021c62413c827105b2304415d1f910e1209e05480b90572018442b82ad00c6374c02f8d07104e12cc44a482790ae22e430e86330f2a1c0405480b905720ab40308dd50e330ab4031805f00ba1c645f68d1b1dda04cc6bb471980be01742c28d2117ee04cc19e4259871e0962134c5c904d117ae2eb8f6e87e717541f94553848a42da246c62b19b510ae7ba86e487fb1c843be86fb1dfa464c19e43d189f61df208ec11d07fa14ea1e7c5531db5047608e89fb08fe27bc50384cd079e0f444f1842b0ee61dec3988701091a1c6428285131422124c78b8a230bd61a744b383131ecd1c663148659053e39aa246c11d13f60f3c414882d0316145c1e889e31cd60c4c23591fa88570f444f183f188d63a221e8c3cf0c5204744fd847f13de281c266848308f620b441492510cb639ac28b80c30bd6288c1d9896700ee0e840358c14879f04744fd847f13de281c266848308f611ac1fe882d1052289c30f8e910f2219cc2fb82a1079e494492e8356879f289c5038e910f2219cc74489e2823b0f3c503846b0bb604744138a27099e0f44511848d1e410f462f588fc823b281c932841508d6122405680ab018a03ac07285ed0256176c4f78ea5144e1334316857d082a20ac6a9865d0a262844207863b0b1e167450f896706fa01ac7858df317e62f641e8811d07e210ac38c87530ac53a962f88cad1d21354e1fe86570a6d23f61fe882d10523a4c28b8536904f499423583fd0c523c9c8ff8a1f079e259c80b85ed017a0a7c32e8513142240ac27d8ea513c60d5c185830f0446274c47e816704360aa40a38d52879f49941e7869d225a144c508902b09f63c3c89685170256281c932841507fa27bc2668ee3104d3c3e189882d1052121492889671e1e278a771c57d140e27bc24483b3074203946c48c15185304cc69f48278c5244b428b812b082a4994289840f142220b4414869d1fba281c415882714463c9c4f7848912ce0314072806b1e1630a45f98c1d023a0a041f886910dee177a1e7ca07144e187c26786310f160f3c7718658879f289c503861f099e18c43c58ee308d6289c503861f099e18c43c886730bee0a841fe83cf24ce495c4f1526786b64976326830f24ba23f21e7c65f24ca20b441483cf090a494417443cf8c5a288c2358a27140e187c26786310f221c6c4f783a1079d4996235851508ba11f432c912d101227bc503861b144e288c26683a10c621e4438d83cf879e01ac4b352638c5a17ac32d51e9a3d218ca771c513142240ac7715257a3ea259a91dd0170cbd3bfe28a853687fb20b441483fd1dfe196432e81b5053e48ec0748f5ca47714d477fc3fd105a20a428a8a071dfe289c30f923b24ae278c0f181e124aa23f432684cf24b9495e77f8a27140e187c92b526189f640c291dceff05ca3bfc5138a070a26284424985150a2e14141fe882d1052078c0f08347069a030c47e82771d2213f44e9878b028e48ea77fc5131422145428b83fd038a20b4414863f24c2278c0f181e1068e0d3406188fd021a09dc4e98beb97d63bfc37242778cb60a6413b830502060592930c33307fa414a92fc1e324a10ff63148a2707fa278c30d9257838a18cc913d2270f293dc6289865e87fb0ff45038629144e133c0f088fd0c5a288c92b8513142240ac27e8f711e41495e5038629144e133c0f088fd0c5a288c30d860f0cbe3c843c5925d24ae198c2788a11205613f4818525da06a274c92dc2c124b3043484a52578c22183c326830113a6191c39084fd0a0628444fd84f109e6419c80884a887fb078447e81e3105a20a4193925113a6145492b860f0c3618a45038a2724b213f42818a1113f60ff427852598c8e133c8185257905220b40f192510a2a196422e8534a4ab494432d865d06aa0d4c929c29320c9494619583290185493e194865b05261bba8f0c30b23c13336666924d97fe04bc695524b808a01d2924c04b009e0652921c5cd1c12166a6ddce151b7609c46435241a3fa0ad291cc0830112110a083c60f0c22041a919c0d9013d15362a683890ae548c618781e1033948a624b849b0dc542b60d886e282b300a40ac8ede9c0b095c81d4e0184ae09ca658cdbf191609bc702483d99622ebc8568b7e8b7320f42dc4dff8726111263ec3891c0131de63b8dff18fa09bc6d84c77a45209ac1388c76a45331bc911c26d1b4516f62a182570b7940a60ad9028a4030a3413251fd851a0a4c2e651f3851a098288ec54b0aea4474028c0510ae52e8601c8ba0a3bf080413351cf8c2a080c900502183761b8a710c023204137ce6f98c1d048e3882659d1c319662e1c0998caaa3872edc5cf813919ed2ede096812f176d46fe1ba840a82a7054c0cb81b3020d)) (q (ReplayFast.packedGroup 6 0x2dc054805f0a5516d629981eb10e222820f5c53303d618a4450452b83da0b9453741eb8c5214cc029862d11a2183c171882f05ae141c4588505017202dc031806100be16d46928ddd05b214ac19887d30fb607ac6bd45b580c2017c25c90a51a11165e031805f1c7a12e469545478c52217a299c0530a6618bc30d880b05ca0afc8d18e568a67186c16b86310f2a1c043178053016e02a4030805f00ba074c78981ed067a0b945d78d6f19de091c872452b80c6017c69184b91c51142627f8720897b057418683028463001c430416d8b921032033c6e708a5014e118871905ae02ec05b831f00a6147432a8067097a165c3088e1d0c3618b4318878b0ec2183c0b684f707de101428485010e42191c32188488a131ef43e885bd0fad05b631887930e9602a4005809d0a6614ac29686bb057e42540b684710f8512f632680530caa0b5c30d87190c5a0c7c31887930e9608c405b80bb0a3a019c25e85090a67140427f87c2897b193430d86110c1e02e405b801700321754131830102c613dc1f7842f097a0afc85144bd9046319441440678c3618b431887930e961e2c3a9830f0c9e019c41189df1022175c410831d843e40e2141c9df1021019e187864f0ca2186c31686310f161b4c30686110c1e019c27b82fb028a0a0c05c801904c2174489988491086190c2eb872109fe20d2141c6e70c1a191c816872104a213fc2e8828304ae2222141c5d72266095c4634067861e02a400583ef09de387403386e50212066c219809e80cf019c42240538c361c6416b862d063e18c43c586e70462183c18e805309e213cc2cb83ef028a20ac32f831308a62114403806798ca21242e991331085014e30d86310f161ce4054800b00a60c3c04d8067102a206440387b903f7051c7bc40678c3618c43c9874b03f614b405b80170dc61e2439782bf212a019c189816d0f9629c43e3416d80c2017c0b68171189907ee27c85010f95019e15f861b0c621e2436e82dd0f161b4c7b240538c3618b431887930e961e2436e878b00ce0c4c32985330a5614b406a854700a6191439c86e70c36183440a880709263a141608fcd0efe0fbc2da82510ba220a2029c6450e5e1b7439c86e70da6014c15f82db05ba1a8c44c884509263a147bc86e51ec23f3425e81fb06c2113c01d82830cd91a8e099806300ba305c2c28c2a8a8f206445482bf0fe60b6a299c4f909fe193c40c887f057e17542eb88ad243a2292033c62d0cbe14cc27c84ff0c9e019c43f45338c3618c43c9874b0a1314b40e28fa506ad0c7e31682d7098e0c7c44c431d8c5a0c2c1938d570cbe02ec05c90350b8217b2118c2d70e320c74118431f800e218430780bb0152018c02e8f190a66001c430837b071e205c44b431d89aa141430d831f0a12151c08f87b9105a0c722a3c8150f8e142e15f831c8a13186c30880b7002e059470e85090582142c18e87c68a17141c08f8818863f186c318878b0dce1414187831f0a16205428388188a17141430d862d0c621e2c373830f063e1d8408f889109f2142c41b9113064e355c2cb865f04a217042ed8067113e3a7c43e450b8c36191c8184509906e141c41d431f8c5a183c3e984f109e6193c0a2882b0cbe0c4c18f8453023e201a229c2c105e50c7e40a8453106d0c7626a925884631c6430d862d0462205415f90b120f20b7a118c62d0a0a0b5c38c861b098e142c28385090462208c45482bf019e41ec3c5878906261b4c36e865f05be0c7425a881c863b0ccc18e82870e5e001c05d80b9098207ec3358363074a1c3c38987150d463cec18f82351ec2086c2a385b10bd90c76143805f00ba191c59282cf063e09140f98b5d0de108c616b85070a161c6426385050666186c02f805d104e18c43c487930dba1cbc3a584c107420c7415f82df20f6160c117823121f2191c3248b25212a0c7c01786f10cfa01b409c80d10a610c7630d84c70c621e2439784c10f161b4c199806100be20644168d0d0c36017c2c28583063a19ac3298b368d7711c4408431d80be01742c1866b165e2c94167831d048a1aec608482d8c1e180c16088070fa61ee42808e5c905702ec05c85bf0bd9209e16b85070a0a12d440e806300be018468588190fe708bc3f9481d80c6017c30780bb003613c427985971d42209c2068f4f08663e8440e8d12904f018c02f80a90016006420285c30ba6344c04f8229103b31641378d008fef11ac1f347198c520b9c00388771142183c02f8017001620bc38c90dd061e193c08f8fa10bae42ac67f4719905e18b446882d7017602a4031806100be223424584711c76378469482d90b0a38ac3298e4a8b2f02dc00b90350c9e0c3c0b144b78c8e0b0433542d78fee12dc00388690e32230440e85970b3e22d416b88bd0a8220aa16bc4b70bc20b5a40ec62d096d165e38c88c1096e018c030859720ea154445a882711791c660038869096e018c02f800b003221c42bf85a1116a089c10d8d051836371a2bfc54900c6018488744b7896e230445c800710d247fc45a853f0436334c3ac86db224a207225bc8b905ae176c30e86330f2219cc25b8857055a17ca25bc2d7017602e42f688b90c3a18cc3c8875d0bb61e2c3698e710b1214fc45a85d3231a40d441f42d7905a1c6405d80b700c218bc47e88b90c3a18cc3c587910f121d7436e881d1ce2) (ReplayFast.packedGroup 6 0x35f45d7813719dd2e4609b813d027e32625bdcb7b02622e42629cd5304de09ac6294d53989e09b467e4a4f8c8a191c5274d4b88ce0ed2691cdbf1bce09146014d21843e2852081c10302c5346e10f897c80e701140394d1381c601da033c067066d342e048919a8cff13fc33f4d0588e214c2680c089010e0214184861709ed22162eb888499ff3a347828e869147043477343e5876a0f92442c39324712206451888509f22202451c4fb09fe228a66dc62f05d51cf62838e7c89c70fd439e84e299af02240438d9e98cf095c33c4429812210a262cc501223d2d96185807896c7124c2724b5f96c631645af826b16c93166136826f178102ce2808cd6816302cc0588079066120fe38b883e97bf021c0428bbf86160c125b1cb63177e09c45ef45918c5a15442c842cb804e009416548d18bae15ca39bc54911a116de321849307ea1cdc3b185b689770e4c25d85ea989b190c615c5030e41306e3df8e9b0eb217f477a471989ee1c642784c17810e02247e94c1181ba0272603c5010e412fee1ff843c97c3061427b4bdd88c613c25e8c62118cd2ee610f9162970f181c167477784361dda5b9c5630eb21b6c8b48ed696bb078429b4b459e7a1572382cf430e092cde16082f784ae0bda597c5510b992b5e312920c94e3379c69782d91c5d29be7b6824a944706dc0d891128b130afc312822f235216243ad86d0943f17842e648fd862a191c75748d1840e166a463c37509d6104a460c0f9005122f61938352917313dc5fd84f0916b0cdc2ed88128b2317842c848b180223f02456c0470052044405148a984361eba452c549113f175c1c98572912f0e4c251489588d2494a448c5e12259023e0478562911b11a4230901a911318b42f0859290ff21fc5ee8bd090ff21fc12382451b6921fe6ce82491bad21f602a805700b62e6a43bc64d033121a6013801f00320044186908e807f00fc9194857809e128a424c5d70af5211607b80fb09e5000622a80009087031c036483f83420354348483b8bda11a432e483788b20eca33cce87062a19e2411cdbf1c2e090c6f3481da4a219723f9c53501d214da3e5c01300e51f1e10f89c08f8b1f1406146bb8d76208c41687c7061e193c41b82910f960d1413888348f971aec3f988230f8e0714187864f0a6e022c410881d0a7610d43ea882d08b6013c1ab87cb07060e3c07585d9056a02e4149828d226a15642e848378ae2088a418c2471a191f1e35d88230f8e20dc148482d905a42ba3e3c831104607143f985370a761aec3e383dd10751f1e137845b009e1f1c3e5830b022a008c8f9882d17c120ee35d81c50a76208c418826f01d620ec099813520be2f9241dc83b20be2e4241dc13f1a9920c641186bb106a20c441bc7f3009e3ff241ac835027e04cc68e4835906a2e4a418c271052320c409f8290906b04d45f94831979a04d45c6482d827e04cc695482b97720b4a414c0210735209e07c8114904707143f98f830a6d208618781989023083413047f38d760714408813b0a6e1fcc659481da0ce11842778d5a903306ec17f900e902f11846ad48118d760714408853702661fcc09f8caa9023071429b87f3170e201e09a8b728fe70704252849b024d1fc60e285368fb7083477b47d78c5e16ba3e8c39b004a04523e5c34b0f8f193c21a8fe687a70f4c1d647c38c42187c4f347bd815602fc24447b987de13c23c2c1c50a751bc600786f08e730b141794719837a058a389c1c102551c2e048899a8de300941cd436b804e00941b546bb838a1a1201bc03701251a16759853a852b1c2c3424207840e0a5411c445f825604a4055800f00e50dbe22f836f0769108621082788d470efc7ec41eb8ba607aa345c05700b20b7a329c40509ed16f628984f28b6b0a7411f45118a22446c278459788c2102a2a3ce8b0945087610e8f608a6726342ee898e8a5f1614720452b861a0c140438d390baa3c02292c0550d15148e104823c896b11242598f5a863f038429d42d7889e0d841d142838686193a0f5c54b0b99019e03386fa80a707ac02988a105ce0b5c26a805f00ba49346f7881480a70b5c02981eb000e218443882830a0a197402f805d0016006476191ff0a46225c3f88227043642f2148c1331a050a0e28286590bb6148468791ff0b42225c3f888990a7e2b5c66941eb80a60b5c031805f03d60afc14188711a1e3b0c282865d0a460c7c291887105ae14ac292811f062621c4313806300c2017c02e8d3f173e343459982dd1a8e12d436f8fc505221dfc2d08d1d0b06091c3ff4523816e02a4861428385ae07ac264811f00be0b9c69541ed86261e120f5c1eb0a0a21c405b80bb0a3a001c16b880d105e132474887930e96125c78c828283d707ac291805303da471440341ed85ae132428380b70152017c02e8017001607b465981150a56074c418833b10a914ae031805f0a65148e16b84c90b2e014c05b80a900c6017c02e85230a5607b48e1852f10be074c299ccf709723622297c61f0a5d14ae02f805d0cba20bc1a3861f238614ba291c2c1000e343c40687df23fe168441090cd104507ae02982d7016e02a402f84c903d6301c6a581331b1e07b41a3865c863f12c4257852319e507ae031805f1a5a39342598e3e80a718a4029831f00a6228426482d680a7014c299854703d621c42da882f05ae))) (q (q (ReplayFast.packedGroup 6 0x406a414c00d105107b63a386fb03a63c4c0f6852ca007152c30c5001821a24027fbc38d0d2d3fb6231840a8eef051c3bb4fe7972204ec4034fe3828e476c37241a7834e069469946af8fe6079429b433986721bec37e86d30f1a1aba7eec12d20f53f66160821b218d3f3616090c69f9715e41ea85748de31bc42544fc5921a074c48e484d909a13c27e0c3310cc13c066e58f0098a715446294e9d81d23a727ddcea501693ec60db9000802b156c00a4e3b817a38ea227c44f217d016620b8058911315444444843805a210a6dac18d1b6906c60c181b08373174c7f64169837205a213bc32d04ed056618681589cb3190c90444258a02109271dc32923ed2ede0988bb682bf146c0af428f86ce0a3a651c0db2039304e2778ca28df3013437c4c0f822a013c8134c0d809a00a411483890a8d302614c85c90e4d0f1e1e38c0f07860efc1dd8c0c878f0f1c60483c9078a304a604ce59079630221e3c3c71cb5362e6c58e3a85370a6c11f4913839a074c4894d0589fe34127d2c3151ee93e862d1838d11a2184c78c4f9d8ce63a227c6c14505f113b630b860f238a13b470e473986164702247c78b0dce1ce2067c48f019d3e0e366827887d70fb47dd83ea9ef3051427b46418b4219027bac2c50f010406469853a81eb03d408084a49edf0c3c81e885c9ecf18cc3c887950ce61c047448b8108d61e12670cce10c653d76084922e9eb715242f54e9d88ba0a7a732c4cf1d390f1e1e38e649e9f125c8aa8fb69e87144c8964f3d8fe6122429a4f27843e4322778c55f1ea23bc278bc51b09ea13c40dd860f0cc13c3e27a84f1201e183c30991c50cc2410c2e84f0b9d2e030c28d881c9d2f14647f94cfb8122140c74b827898a7178470485d098a333ec6298c509e0b047c34d421184be084277ac3270bc21a72778c2c105a53bb689b90389dcf35bc684813317a93b962b585a89dc70ab470b4ed7821a3ac269bcd370cb93afe33991989d4b175469c4e85864e34dc8e24e7189fe11c46ae46978ba61a5a45ec21b24350dfe18588bc852b00e41bf82950125395e10f87530da64862726c4cf10c12dbe099813516dd182e29f86230c15392e1608fca9873152c61d85d70d2e0fcc10080491871163e2c785b49c7f18b428a85e90cb138b61c688489a6f0d541a988950cb5302e606841b181534463e78d3699f7022c6298cfb04e234421b9c3731db538ae06d80a09c5318b432e4e259d6a0f9c22bc4570815387e143824504f9114622890509bf7066402381969be7095c3024deb8efa17fc2ae4dd781ee05926e9c047223106c607b81b102c936d606d8d9f808e027234dc10d02861a6c6574d9d8436457a6b6c0c105260a346114d658baa438a6b1cd631aca2eb41228d6c9acb09241218baa9ac735945d482471ac501d602180749b1f11c42f84d7d864e482a6bdc1cb021a10aa6bbc25105e1354e30f861d15cd344e0128013022933be044846120c5333623f8444994706f49034c6b837a1b8a5bfcccd16fe328c09e8b9496ff04dc0988b7e989738b42e6485d861e21721e3cc0f078e3052624c30f0616058a623c5510a9616925d7c82d175d311615f925898873e9c1674c418bba17c2166c6070a7a0e4c2f582cd095130fe2ed81ea8dab1b548ce4c3d8052156412f8c3b880a3fda61cc09b015a037c7788262986f037c04d4c35889606bc343429f853e41a2619c30f06ad1a0e26f8682986303548014c2f81ba417a1ffc3ff185b175480d483f80660f1c41f4b59808a07ba1d7c3db075e004c03a43e387c606a2463c44907723ec234bc54b0af119b61b38cee837f03ac0df433f867e193a292c0af1db500ae0158c2d0cda415c5ac402b805604aa25ac1230d2e0b5a1ecc3d91f9107062c6836e837f0a4c7ae41a981ca01da015c02b186206a461e81bf0a4a30b20d4c02b1862149461681c10352311a015c02b09691c562a885c90b2512d625a8b588cdb00ac6188525826a31120d4c0ab017a12d45ac81ef002206a411c8c348353311425a8b59005630c409a8c2d037230bc0558287189204fc5ac8ebf187e01dc1ed83e31882310c06a81a8896b311482b813f036630c2147c371095109f60688524847713ac61188c6824b039c7ce4059888e0d7c1fd402b989209f46208059189608ec015812484fb0f6c718423b9876389461c423781fe45ea119c05d01c6030a06bc3e1249500ae11b8c3504fa038402d8ebf188a30fc1ae8c3b1f363b1403b8c3300560f8c0f982431886112406b84b50cda1c546178f3b04660b6461e826b068e410c61b423780b2312c14e858f0476004476240598bb6016461682371a2630e211bd013187e11546358c451eb61c5479d8ee5186608dc1478d76846f30d4144858503e608dc61d82d906a23f8c61e4d1381c201dc1f18d1280b3038402c8c4307c601da02ccc4b01c206cc6a98c391d8a003402c80c11aef3af41a88c3a80b301747c68f91186a016461b4d538bde312a689c5ef188531ae6358125824a30b2635c4b3188920fe068806c874b1184463407f861a067202ccc491a260f6c6209013187e038c03f828900b2161422a835d024a30c470f8c3d00ee0edc1f183a5107e310a44dc89b08a51a566358695209933be1ea83ae99333d9c82091a8981f326460783c11cbd32661dc83bd183d293e3218a4e975f) (ReplayFast.packedGroup 6 0x1c5e00390828d7b42d4003801b086e017c02e857f0b421fa4406886d0562047c10d8b8c8d43006c4308faf21611a66687801a8d2b3b0c00d4693a11a314225ac543161100061448000874f006402f805d16fe0d44659436382122e0a15cc2e7044d09a61c78696844f0c3c35e422593be2e646c7401b8036014a0a4c11f0291079610b806100ba32d45bb8247196d069665e8b7d048a32da00dc2e70035052602f805d044a2e7a00dc0190016017c02e8b7f002e006c5d741238032018402f80170016047c68690b50036018402f805d023e389c5c7401b83c2045200cc0190036052402e8123179a1f9484b8bf28247048c0a48247212e213a091c01b029202e40308d1f1b323af43f28dd48037052405c82b900323af400d884f048e09245de401b81720ae40a480191d7a018402f805d00362e4c05bcb8f04862e3200dc0b9057202dc00c82271d7a02a40f2818d00c2017400d8bd316c209c45de401b81720ae40a480b70032089c75e80a903ca06340c1816b003620b41b1806300ba1d6c1218bed174a12cc091822f05d2168444c412381e6069402e806317da052400381230d2a12d4349869905da2f243508717029e0e9c26c8bf704d22d7a3adc0b90572052400c8ebd0eb601741568bc0844f052405c805f00ba42d41588ebd044e090c85d42b1827a04dc1228c9a844f017c02e8d708033006400d800b044e20b415883628573006c416836300be017400c885910623f9c15c4859a12e0524030805f00ba21566b18835027e04d41488243171d20c678482b18b460baa112c06100be20c468e401b82921d6c05c80a900be017415882a7106a006c5d68ced026e35e200dc22502921d6c15380a901720ac405b805d0032079400d876d176606344278b5f04c621462e9864e909f0524030884f026e36c41228dd4909f018402f8cfd10970914683422582921d6c15380a901720ac4003805f00ba002c00c822510da08645e08cfd026e36c200dc0b70152079405c82b100be01740058019086e006c1868f8b04c220be5af8c77026e314200dc43706c602a405c82b10176017c02e801b00160064175857f0c9e175c2e9809f081a098c2f6887319522d7a416c01900160524030805d015202e4158822110fd1e5e3cb863a902b35ac5dd82451ae5200e2ee91d08f5b13642054081810201f467241498f5a001c0a487ff102a200c3f4c5a10fd11eb6687881510050ae602f805d17222e2c0988b74829339140a487fb0a7e02e405482b90eb6018c02f805d17ea20b441a8f930df611ac3a987ad07cd052640a800702921fa42d1880282933914031805d029120b63ad805f00ba0aac41a8b80902b336c1b1419591a606523f2c06100ba09241218bd88f3f18743cf47b18ea61b4c5c38cd28f3f1774670452b8bb647421e8c64507a112be26380ce88ab14fc91e855e86c70d8c3ad80b70152017c02e8baf16fe0794084818d238e017c02e8b7f021220b485b8815099e321c7bd827122090d8e76188a1105e02dc054805f00ba2ebc0f28b7f030606340c781091d861ec43f283b70eb602e403180610036002c00c82bf195e189c08f86d1165a34945ca8d091a56315436e84ad095e031c01687810cd634b41898287062a0c6c1b185831f62115442583e71a5234c42958305071e11243cf816d044e387c6dc47e58fca017c02e8bae8fcb3b0c87080070eb607144068e4d1d1a1e54380910d067a084c15087e4901721446db47e580c20174845475b909e1d6c05c80a900c2017400580191016217c04685a30fca0ae41138bc29017215442d875b017202a4030805d0fca0ae48958bc30f16084c36991251015215642a875b017202a4030805d0fca0ae48b94855817202a400580190b3e1f9415c82270eb6018402e8bc290a316146e0475b8fca0bac428884f0eb621c48ff88591f5e216c05c80a905722f3c28988550c8a124c29f8cd30ea244e44054bcf909e47fc030805d0016006411390d71b662f3c1238d9a8eb7213c66d885f0c521f943ad909b10b11d6e872885b0a7e141466d885f225a176c66987510eb62b5c40550e5909e336c7d7885ea1c715442f09032a1bb09245ec50c784be0c1a861c04f23ad3a1618583271b963a1285fc62d188e17844048fd10b3542de30f8621102942be30e862112c942ae2e585cf05322042852c47308e228c2851d1ed066d234611682de8d8f175c1c986c6871b0e34468509b8b4618ea79cc76f0be53ae679c82de8a9f153c0ff85748a4b051c81d4085810a3ae21b3c36707ae1492382c41f00720ee41ae88c70e0a0e027a6c61909d713ac23091be866b0cd470b4683882e1a0a6a1d09b1c29115602d84551e9934466948d111a31316e24f8c5a9a2317bc6984c5b893a00a23e7c7cf1a22316c20f8d42a13738442598d18a0f70aac4c050798a7606dc29a4e9d8cba14dc74e8534a0eb02fc2054bef89fe45620b6c46302d9021e0438bee9e9701f47a5410383760bf40814001818e000264bcc970c6141a6193906786160c02460c05d00822302831ce550a5e379a2d5c5ab1c9d225632d88950cb9415e8d684c9157941561938c329edb3db41275051a35a2aac2698af2a09b086c8bf909aa083086c7254c2d880a30b281ec3730b35407624d8114a02f225c30985eaa02711c42fb500f923a13f45564f138bc2)) (q (ReplayFast.packedGroup 6 0x190c5548abb046e132459e42fb8c520522145c037092e048c054828b0a2636540af86ae8517001c14580372112125c05484a3009e0da476c82fb061a057419d81a122050bee118812303d22cf47e28f691666072c6b3428b806e125c05482fb051313dc0b08c0e84eb001c7d5423792262aea0d0c0071dbe0c1c32a820c8293001c28987f91d3a04862898658806f0e9c322812314ca00dc3228148806f00dc3228121155a048c53282890d3a0c4c19b86ff0ce617dc7ef8643156606842a585510b51068601b864502420a2489680a90c862acc2ea869d065e172c545851c806f0a243228121155a048c53286431566219443185f9156a08dc319878b0f221e5436486730e020e9c62382ab1d122e0419b84711fbe11b423a81a1039e0a2c2ea86890b9a1a041288e7b006e09d21d3c6450246299415582b3169904863228121024629943148ab50bf23d9a16ec46b0e021e1419e41218c8a190c55980a905b6048428a8ff285b70cb416cc5e70cb5048609082898c8a190c55985e11562176c322812314ca27a44c385ff055a3ce456b4121800e191416c8ab510ce44b434e85170186031432289e906262a840918a65029219140918a6510ca218c32186030bf20cdc37e86ff0dc219cc16e82db0be617dc0908289089a1a444c386f7045e177a16cc645024629942fc86330f2a1c0411b85db0cb60c4c0a48336846f17e4322812314ca33840a4c2ad130d048e00380a90c8617e4322830b064e2f7c09181490a26145c28a8ab3046e2ad416c865b0bb6179c0618ce103c6350216cc1230292144c11b864501521844316906913d22ac412089870b5a08bc5a341498c8a052411b8ab50c862acc55681230a0a02a432485f905b2184430686511c3a2a8460984c70b963bbc2ea8fde85b319140a48237156a048c0548327061617e432d85db08d233841508ec706ad08de3228643156602a419385ff1dea1a7455885db130e16244f44149824602a4193830b09da146c0a482371dea18a434e852302560e9c18284ef1fa616a41118b55166a2d0c5a382d9042e25621d3c5c10c9d0ac6003832717be3a141bf91e10c22419412e9068846f02a4193814904622d5c11b85d30b4a3adc6004237a06a02a2118d05720a107961288c3e8293048c28d86431576190c55484c90c862aa44f7812b023e2cca091c0a9064e197c1858d570c86191481a85c1156602ee75084e88153191c3228a35015228dc28987f1017502a605d8647015228a43218a3d02461d3c18781cd1201048e3238643147a28c48528123046228fc0f28149098e28ca0f2c65f0a0a0792118c6471cd61a7428285db1466132411889de8247191c51984c90c8e271c0918505146628c4300874513bd07963238a330c9217e451f84c71ddd05262ed85e114763c846568d8e8247191c852851f090e191c0548a29138e0cac05d8645146a07344809029024e2cc408f8a328177191c0548a290c8628f43228a35017628fc0918e6b0656052451b81ed090e42940f28347169d08c63bc8d8e83db10142ea884709ea3ab424f816283cb191c24390a5167505260038647015228a409189c71066191451a8643147a02ec51f86291d2e207473581e314663e1c08f8b2a8247191c3228a351466144c51b85050c921804264852d0e921cc477c89c68177191c05d86030bf240045c140bb8c8e02a45148643147a0c3c05d8851147102ee32385f90bfe3e7c4b540b988da09f2054c0a90176191c51b80b9147e18a432481ed099228ca05dc6450c8e28d430186d322b60b4205cc6450c8e28d430185f9015228dc26a915b212902a60038647015228fc3228a350a26190c51e88330c92180c2fc849709d228cc42383ef080e133c7488a31200a42543c587010212400438e84a906f6108c23588410a72179c0e287250cbd02a600386450c8e28d428988330c523a747a1409d8bc22022031d0ad033901860d08ce123d20a2c22680d50d49017e2eb844480bb16a468740538c8a3aa200dc2ff02cd006611b8126802f15442e88e092215002e6058b66800f0064029806100be017400b800b013a04540f080bb21b602a405d80530032002c00b801b013a045434c81e1000e1a8438b85a30172018c02e8135026e12cc5da40b9903610dc02f805d052233a2054c0530032002c00b801b013a045434c81e1000e10dc05c80a900be01742bf85a10fd208c4406886d0436048c08f82b519fa0a441238ba881770064029800b002e006c34a809d022a078434c8007086e017c02e8d1f0d4202ec2d087e9101a429c79440bb8032006c00380530016005c04e811503c2347c3508b5d0a0a14ec34c805f0e2e168c1ee84a3092202ec3ef87ff211a1fec15f86270a7e12fc599873281771a64029801b0032002c00b8695013a04540f08d1f0e2e168c21b805d214e206c5e6409d800e006c05d88610d423ebc85a809c81771a64003801b03ca0e9c04e85a10fd20524406409d80321a5402f805d19660d3432784ab0d323b9400c869500be0174659834700a6006c1a681e10d32193c1d38639086e02ec05c80a9001640bc04e865b0bda170463b41e580a612ac00d86950d3218e400c8437017202a402f800b216a1af438b85a3205e0f7429d8351069a07841a3864f013a196c41d85c10d2642d421b805f00ba0ac40f2881b2171) (q (ReplayFast.packedGroup 6 0xe94760843e83e3197432c8079068e20c42f485aa80e301840658127022210b4187864f00e207c43168eb71ed208c42518f351cda10d46a682090caa45d2104d0ed154639da0f8c0610196049c0898fb7023601c4410830f1aa20444216864f0462128c1c3842f0052082410680c7037a1b8c28c8edb22ea195c0f88555206507c62d28c951b9a09bc70540c78c7a1972038c11b00c2032c0938111085a044c20a830f0c9e05ac80880710cc218b475b80791ed208c42518f351a9a35846138e6d192a0e1c217887d00fa03cc063802d005239bc04981f10ccd1fee05888308cc30184065812702263edc808811b022210b4187864f0baa08c4251842f09ee198476380c108d2196c1a38fe11b751986330865d06523f8463b411b80c2032c0938111085a0c3c0418f37012e315c3fd860f0c2608c4435811b0cb63fa41ab411b80c23e1c418865708ca046c42e486b8462196440e8f690bd221762d28d9117d2309a3fdc30f0c9e10ec251442d861e193c2ea81e1052a208421690210dc61fec28b8e28885b144c593842d09d11fee81086e3017a02fc34cc5170bda197a341d0210dc6145c32e42958faa025c21c8cdd0a2a20c40e8c2e710b9049e252830f0c9e125c24d8063087612aa031c0630335032e03081d1061e193c2ec886f090e05ac11887fb0c1e185c24b8499093e128409386830b4a0ec47398e6d1cc639bc64a841706ba032c14a468389ea314c85f41278462044c0888061061e193c2ec8487031236d404f80ab015e049c1b9851d013a1a642d28e731a9a39b47378d610d0639da3fdc1d100c221bc1188113090e128c45887fb1ed22cb475b8e731a9a39bc4358db518ae36440998c2690df0c3c78a84a50956126c24c839b1562012c031486b992a106c54a811f13c91c964109021020a1972377c65d14fe196a34ac2e706b518f6274902083a30184187864f0202183c0e88111022605240f0869519ba145c32a86e30dde208406e863c8d2b1ef4469850d8dc620820e8c30f246212a483880ad015602bc4564101861e193c2ec81e103a2044408986950a1a145c371810110411a5628981210b7e13a2286c1e119ba19744699021104107463ea830f0c9e493c286851503a1143632c86950bca21020e8c517115907268b3900880c343040308a6920ba29aa030c52d00c202d40e48319046200dc0e88a39157a2ad40e984f924590c66202900883a328a456041c9846200dc0e4905d153e28ec55e41c9806e2adc51d8a9a80c30bb401b8b330e4a1a94752886b10de2b045528aaf169a2afc155861f1d223dec3ca8701066e01841558e910f2a1c0419b87890e5e1b743c586d30c3e3dec0e881c909260afc886811f233a0c6487b8215097e0b7c28687a28e4b2ccc5a38b35169a41743928a9e969b2b042678aa4968f2ccc5a3905d153e2ad4392c3d11dfa1c925a3c03715822a945578a9b0c3e498259dc37b1b1a43e259acab5099e2a82599c4971b292cb625284a302260dac1cd452da18214b2584c8351af12b5e1bd8be290cb18a4432912c95770c540e98f111ee92ac6861839a8b8710142e14a3b83a619fa51cc6371cae1e2a514cab70c6e074c91346619d4608ac3304a1f85960dca296c5af0a5a0bac111821f1b7d244e3098617207922b665284a503b248a40cb48a19c2e322c1388dbe908321040ec8f97018514b651c8ac114d22a9474887950e0214b418a89ec8a5b14b419b4899864e472c8e248958c2241a22e3ce1902ca0b242e3488996ba1af428b87848177144c05d408781ba0282003c007010d0216003808490e7001c92a4871800e316a436c0071d0921960038e9c8df3001c37c4863800e2252430c0071edd217e0038f0a90b7001c69b4859800e3032427c00719dd210600388408aab001c2aa41bf800e06fa14fc007053d1bae00386ea903b001c40e483b800e22b22a3c0070a8d20ce003908e8f8b001c3e24831800e4942416c00724bd05660038158904b001c75d481b800e44d20c5c007031520660039092901b001c76c47ff800e3b7a3fdc00722051fe60038ba28fe3001c7c847e9800e41923f2c0072091076600381d88fbf001c7974785800e3e62061c00701851de60038e928053001c014475b800e3a2a3a4c21f225e2e023a2c2ad20251cc60e5833c8153144c0544725a24e27c2067c507019d1c5e5c08e89038a2db237bc513108d1af60038f1e8d4b3a9400a459b9d9e166a350c53f0c46209234ccd3b1cbe398472d8d8715451a5600380bf0f7a2102349c8a9131114465b685f08293144c0a48f3d0c1e1442344c0070c5a38fc40e46018aa2490a2efc5d5143d17164c492211575170e2ea8f128b130c4c6a7457f8c3e2a92296c2ad1315148e156899089eb16444448eb518a513b60a3809102fd127e30791bf09d63fca23ac5510bc21742226c62d180110de003830d02ba40242048ede8847028c0fc804709510e9e05181f900921a5a19dc77123a10a2e2028c3b103213d2144c5130c26183427885c5024108de2e0865e8153371469c85c31b5900de01b80a91e29068610f891e8247001c1cd865302c230f2054c007006e125c05484a3009e048c186815d067640248818369058e0682091c037092e128c02780a905160bec3148123046e0a240038497094642241b484051db2400c8b3423783d2) (ReplayFast.packedGroup 6 0x40bc78d81091bde27b47064a3d942a140447d4a3b91d2140c4cc4a3993f2140c47d4a33a4760d5a514c4fd1d6128762678a0293eb03dc60749ef88fa121441886890a2e498c3bc49ed8a0213f4580498b8c3e18845014973809a12aa4a3c6210c3a28722dbc5430b6d2486323864312e522b630e88ac923f184c5a886ea923b4434480480d861a20348a649019202140428189f692332fbc4cb850111c1245e2678a48921b004c04d490191e613fc47c48f1925a251a476c99d0a0623b21f6cc1907d923464758503133522b630f862114092136306884c91330b9c43648958de23c52081c513020619722e3c30b0c5a0c9c39c80bb238a196c0de85c69123140c27e89f4911324fc27d892a910713f4569487d9e063d54918487984ae33fa43ac1e1016921be05e91c8909b184c289884d024121ae28a80c290c7352c7eb865890c307ac7e985e508152176024804d03391ee628287b890af46142bb484586aa039c15a480f815a030424547c18482312a3dbc6150f6d15ee03a924b0af51ede8e7857487db07e401f83ec8f0b0e0c40d4777804e3d623a8c00f013d16ae32385aa8e4b0be423086f082af075c18781570deb37ec04f88208de3125c45c46ed83ba065a359c4970c31165626784d714650f3e2ca859308ca0f3a22cc85709490dce22c83728d5f070c06140cf89f2033a349c4fd1fc51a3e08880288b57190c52d422781ba089a0d7c1af0b56246a330c2e71c9d18f636e90fe82f705ec35d817e8b8b078461945a583c21f544308b5c8b3734cc60281331b0115fe2cd901a8ac3051c6e141a189fa095c0d04555874a2612132ce8f02ca375c378420987de3de20d0c3f50926051c37684e682fb14047b940cf898e033a0afc17d09cd02ce2a08560800f09940d084fd0a02001c0af82090aaa02cc0e48aad057e087c8648ab90b8617120d0c00702be082413285550166072448e84f91236068489384970f6e1b5c365875711be48846699111124214f41288c3a874b07342648f0484cb082413280371dad0996003891f006e22f446f40b38166057c1048ec3000e0bec02e8e3f055e0bbc43287130a2e18a431d83a50afe1694189869d24c6178406181e30a761e141f180df04ca088c41745e998a204dc5af45a5858a164436f8781130a1ddc55045918da63682157c32717be0aba2bfca3312d60afc6d092210da228f436e85e123d61e021d2ce3f0c520bec3e0891911be0afc313811f04360abc48090411ec248841bd86d11242128c36e85e111a2244a157c8650a2e18a4185832704ee030c0f185910a7508260af8007055e0e9417d8208855f0abc059800711e200dc4f581cd021a192c359817b028a15fc4e390a11c3915fe086803720ed0abe059815f000e0bec02e89e912b227b4478880f13ce086c432810d092614146ce82d50a821b444f78f071dea13940a389c682bf15fc0af80070b4a17a42bf80070166057c31e85a50a0613f41578ab5153e02ec24b86f7147e087c5628541021a3bc2157c4fd055e188459a8c448c7b15fc0598007074a11b4104459186160d5c07587850fe2225413b457f82be00dc2bf864b0db60434891457f800e00dc49187210f163a4448c452d8ea21d7c912415f8166001c48f815f0a0213f455b8aaf08db02ec190415f88da2b02059c0070a5a02cc0af8a69006e22f44bb415f921a140427e8a6702be29922aac91f0a0213f455b82fb155d11b601b857f1ee502ce86080070a5a16442368555016617a62808693157902ce11880b288db07a47e2866108d91646003852d02be16442f4863c8b23001c4918591123d057e0af85130d5d17a627e8b35156a17a431b46678eb612922aacac1156e13542aa46619246135448e446d8b5e3642190c4971e2a16f428990f0855f3c542898845181d06be27e8503152d02ce17680371cce1df43ce872110f221d455e8efd0e961bec0e580b31e4a3164157833d08da06bc13f868f0dea368419045e98f2a1c042f4463d806e1c8437d85e983962e022d5c4fb122d169649185919152237a2aac0371582247c55b84db8a02399a25fc49309b612fa1d2c8f10a0227aa065c5e10195082647884fd13d107260e485030a022a620e4c91d09fe245a065c5571db61642038ca3f14d60c544f840618622193a003c06100e20c9c5ef800720aa032c34e805d05263bd444480b481970184038800705ce4782003c1e1000e3eec0e44007864e07840ee81d70196060c8898e1d177e1844003865a81971294307889880e30184187864f00e2032c7fa805d1d8601e411183a5085a1f347b48209042e0a441a484a183ba075c1a3920b24c6030a216cf15094a126c03143a5844610ec62b84ab1ed23cdc1048387842e0a441a4cd491ad204dc674420d9fde0d52104c98b12d6263c08dc2c12439031e08280c682030d2443140cb80e218a403080cb0222082459684970202046c410410180c201c4314810101962cb424b805d061e0824089864f057630cc195820d0a3a02bc04f420d91221762104c0710c5201840f081d71d862cb41a384972469049e09381f183e2106c20b8c8083e338cc20f8c828017002c4418417083e2daa093cc851c86107471a411b820a408473540cb90de0182038c061061e193c06585d5024e0444216811b00e2183c24b84a104621c9430781dd03e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c920429985320982520ca4121962f341238db09483375486e8d98943b22b481841e7815a02f40f34a11899a26aa503c0eb201926fe6c589bf21d22ff24f6c4d3099a2bca4f1c487078d0f066018e49078239024eccf870e2619724bfc97f1c6d274e08f8a1a937f37e41dc8bf8933b0a4c2f6497f97fe0ef471e491f910a0e4c48f4925958e13f44924907920e12ea063c49b018d24f627f84fb0a0624f2483c3930bae31f45818049013602bc06f84131de5240e481850309f6241a481ca4109fa240a499ca430a0624220d9c49703660da427b492989fa13ec49445878c3e161a479c417083e3242448c89111e613ec47b490d91f213f450548819dd64682409c4711d111d4e319878b0f1a1d4c6f5480d84262f4231ec63d0f111fb6821865e8fcf1934508477fa1122202345cb0109fa2512338c62f0b5919ae2499138820718b4081861888bf243421f436d86de0f9a0f9c5d70fda21220d9c49723760be2059c1b3016607cc2678a0685cb40bc78d8f19071611fc24c85350a763cdc70141f38366135c26780b30c4218bc55480f50c661e2c36982e5195e042409884ab16fe0f8469740b383e606cc059836d09ae133c32188f513ce22ac1c78109204e27fc27e8fda86db07cc0d984cf0166276c26b84cf11ea279c0e5836d0a0613f44f98f1b13fd0db650e86431ee60db4456831323de176c72c41f3836602cc26784d709aa07cc500864313ce22dc1c788ab13e6409c08489ff09f63f6a0f9c1b30166133c26b84d51402190c50e89e7116e27cc0f984fb13fe3c54813810906f6306a0f9c9d322623f6a059c1b30166188431987950e021e2c3698caf02762e020f4c93309fa2b8a059c0b30366135c267862114c622ac0848bda816706cc26b84cf0c8607a40598aa483d306cc0f984cf03d2117a0f9c1f30365117e31086330f161b4c55f8e9b06f627620f4c8b70c4218cc3c586d30f1a0afc65781e902122b2c78a83d115c907ce26a84cf0c4218cc3c586d30ea62bb46578109153507a6319878b0c86150474d877f06f607ca0d9c1b303d2259c22f89e283d31884318878b0da619ac0d99125042619c4657810909761e54380878d0c5e0ba478a81e9133a0f444d946718c4218c43c586d3036641748ce89be8cd71884318878b0da606cc8ce897e869f086c89241b383660d3c335845f8c6e1e5438087910d86117a335c6370f2a1c043c886730556474440183370bb61a2c4b2445f854e3ddc10b824f0272460a1a7c34f12ae085c31b91830f22042436188ab247e275a1a7c34f0c6e1e2c3c887950da61b0c380845f042e0a9c26dcf7705aa04e4127445fa0ba258a1a7c95713c2150410d834e867b084c08484ba83d30ab46578f77021204b409c88ab0566346422f8be6836718bc17481b305660aac70a41b38366188431887890f161b4c3c8875d233a18843f38caf021222ac4bb8979096a29a20d9caa10366136c31086310f2a1c043c886730eba1e2c36981e9055a483c39885f31546176c31688130ce107a66d088e8836707a45698aa10c4218c43ca87010f161b4c3c6862f05d20cf445b85af036634bc08f89a505663b8a19ec66b101a0ab48fa833d066e11ac0e28315164e290c1e88a4c901b25c4162831521d63f74372466b8c5e0ba4186866b057e32bc7bb8109038a3d9409c819d032e1bcc07e8b948cd726641e88b33135d136e31782e90cd629da0f9c491094507a631782e903e607a4310864309b620346bf85af13da3dca26dc6210c621e2c3a9864309b620e243cc07718ae1f3490845278a4e3dda0f9c1f315a61884867887883e72b4c55086210c621ff44d28ac103e52b4e31086310f161b4c3a98ad28dd7044c08886ea95b312ec2f581130222221437548798c4218c43ca8701016a21e44b88e5114a5136e38684db17712b4e569919d12f92b4e41c82191a3510662398c40866b081420c8c40836704ac7c381b3017a02ac7178d7f056e0cd2560ce8d0f2219cc4014abf9b4224d2534ca6922192ae614783b083e71e2c3698789224a07cc6574153825204ac07f815294d307cc6f7492794d2249a551caa11295203655181cb21fa2a221b8c37109451fee680880c8ddb0c3c37646a3864e1fea11dc4610475035606a86a282071844081401b8376006a55bc49920dd229e321903e84ef02f413b483b8c86229a1bac6211889068e0d18c3084770dd411d44e389f6138a041c08310751a8e22486a29563191c64f4aaf8ba64472419cdcb106512d631184b48d170c4c8f741f380761b7415f868b0c8607ca551c91103a62512550c6370f161b4c3a986430a822cec3df4a9ba30e1efa489c60f12251c96378840d017e40dc39241038c2e040c2de4a99831614e254ac4f90a0224fa2a2c545162929fe47d84fd141922d63ca87010f2219cc15588b523a124b64578a1491e324b4478850315b1299e1908a4e93a71df47b9874d0bf6187c310855d140520860f0923101ee208235cc2e70b4919ae07a8e648ccb191c32189d283e7042c0f9463589aa18d22a2c50112991256484850114a507ce36e811f0f020b7c0f98287046a1ae43328545092a19aa0abc0ab02ad222608f84c081eb03d409448839112140c4414a5b864e38a24f6c9ed22ad238652d8a6711c129a627c892894cf13ec4724a5b8a0613f44ca49ed947a) (ReplayFast.packedGroup 6 0x193c1868ead182e0f741c288710d7914462a58c00866300042e98ead0c4218c43c88673092e193c28981878b7a0cc40c385db0a2118161ee853485ef1a5c1c782f685730c3c15c8513176117ce0008341816618bc35c42b983c22c9c50382b883e3174c75641218f2219cc3c5871d1815021e71f85e10c5a3c4c0908d5a80030004043838f0d2e07c419a9027205624044568f7283e317a4043838f066a1a5c00090af0c661e2c1a0838f0d2e07c21a0c95b11b631344b343358b3e46c20f8c6d30c4224646578f730212191432181f0839319cc80941bb9f061b5a043c001066a0d04150808709a200dc0e481bb13ca35720ddc4d1039200dc45740878002121c0dd8341010e17a44fb88f913d6085c237809118d917a63108ca0866b06ec00083348b8f18cc3c586d3233a46a448085878c063dca1a0c1bb0c5e0aa410b82e71b4d0cd631b878b0da6085c8ce89011f9d07c646289b28377000448c862f05ce06ec5698037115e25620ddc4871232399c6068b15169d0006000838f11561a5c2518857204e042430986170936167c2bc8115115a19340088b8714ce18cc3c586d3184e3dca000c62f05ce1c545f6800120e63e245038f3d0a7641e40f187e90fe232c45d985ac8003000438a8bed0c5e0b9c3f382f703762fb41bf862d01ea0b642f441bb8c5e0b9c2d688a0800300041c788ab0d2e128c3f68857204e183c30986170936167c2bc8115115a193400880410c6206ec13387910ce631dc1508f890bee480c3fb40018c5e156c17383351f12021c50382a1184218dc3c886730be6000417b87151c9e18bc17386370f2219cc15085f30bb630847c487890dba021c08185c723de18142078313068215ac0f88e67120622447ba8924800316b465c8c8b1bce0ecc720852f0e0a38e49258c031a460f0400043358c6e1e2c17b862f05ce1c543f383350e2a18b408185c705b2276430286d30c5e0b9c7338c27021220f47158b08866b18dc3c886730f161d8431785ad16a636fc70b8c030492287447688d1066a161c4c147e7a49601dc3e680e10fce0d6a17bc62f0e2a30942e985ad206a0bda302c6450bf2180c32192591281161e2ee86050b0e17cc4f9826b2219303601b81c91ccd1c560598c0d184a2a8438a4c01858e3002613ccaf112130662fc8d34981b02cc5c5cc250d2e18bc5c54c0b8eaa363c602c3ef1809109e2818426980b176c4434c01984a2a841084bff9c0e0d141804bfd8122313a5fcc2a920f5206640c8444952b010454a426184c2099a5fbca950f990db61b6901e97eb17840f54bef982e2f3a5f6ce2b183214ea342c0451d8a1a125f4c45d08b6197a5ebc8ef0122267a5e9cb6917ae090c5f6457f8aa215fa38ac54b0ba618b42f087150afd14b62968838837745b40dd8e8e979f179c2f280c285ef18b42e985e11e261c547678600858b0b1417b4bbf997230ca52bca5714a91cce3138732844b1d1c3b8822497631f540f08cdd13de121423e8a330d46171432f85e70569295e5d88a56977b18b42f0809d0cb60eac7de4b6f96de48da5dac5150c1a19542e28c2f0576004c6114bb38652498a426c3ef1fa5040e24b884d02052cee59d894309f624ba59dc50309fa2b5248bc4d5122d1c560f588870b3e081c38a43ab8bc215441d54a698b3e29a21d5c3ab08c2314c81943a987522cea5d8d06b2276483a5d6c7790a751cce39991d4920f241c50486231449241e312862715f922ee45d89069753174c11e8aa10a9d2e2e1c785ac96df13e427f8994952b3a0c5b781ee870b0e144308297852e2e2a34cc2a919c10cc619881ea817b02f405f832b0d311a2e2678af087d72a54345428b9c763ba2031c063051647620efc1df07d52e964a8850315bd0de61bc8028888311042e74ba390c20da47e947ed9b6a374c29d46f78c8e190c53042d99d4608ac32d426184c23bdc16c45c18b821bda198c7ed09e50a5e77b82970662009c83a4b998a3646da5cbcf171e1d298e6cf8dd3015e0f9a1bbcb03008e30dc04d843d015e0dda2cac6330f161b9c26b84cf0b2a279c7438a62972b19442cb85ca9717102c40b8b5490e3179c443437990e20de2359d0890d652d9e6208f2b18c91f6e1b6843c8def1f6c32d428b80962d9a144c51305121bdc145913c8b2718b42c94237846e0c025c3d16d0376375a359c2750d6506ee05e826303752df6027804716ad2d7e5af813f026a2e5a5afcbb1026e33c22c9c551208e38242c941bb860206ec1834b0998a204bc5af4abf957e42f41388b0896f324d41d0894a96df121429d4b6d87ba14ea15bd1fd056d2dae07e871305f12d9e031809f01561b8a5b0c15d093a102427b437988120de2552ce7915492d5e23f85d508892b462808ad096ab179432f43e7876a0f9a5a8c6450c8e2942526c6450c8e29325a6c74d242d2d1e6018d7f026634ba59dc3ab0aa2308a4f6c4cf09aa2b224f2c9ed13c92cd629d853701d6116c2444b2d96ee090c5bc4b1588e611bc4cb4ad389ae134c4dd4ac19a8e413c5cf4abf98be2dbc6344aa988ce1962552ca9f08e22af2519c8311465110e2ea844295473b3c83088869543081c2c781ea93db11c44f5423193da08c254dc4a3110a1d6a508c4d7142127b68d689ec92ff378c09b8d08823304644bf43b99be237b41dc8df494d33b3c2c688869487)) (q (ReplayFast.packedGroup 6 0x191428391bc89c7150c27147878c621e443398b668e33101438c43599e920d62024c0490f0d1fde24b87f68c3b187c30e8aee90270e4c0f947f7a2aa467a3e0c565070907fe0ff87c0845308a45c491508fe33e3c1a947e98bc218023e8cd13051d1ee66898ab68f0b3174208435b8c9a0d6a3bac113218612a23b7cb1b09fe2b7a1bcc8c50226044413a8378872b096c40d8395022612aa047c46f011d106620c876f0969089e49e8226863b46543ba87830eae0c723bacac306fa2b7a15cc50109f2131c49842278572089c56843e7815e12041f3476781ca11123b0c7850a8d1d4e78c901d205d10de36986e7086d1c961c58ccc8807100c014415b8baa125c18c84050ece194c423815b04ea359432890aa8e2f120479146e3886a3ab2344cf8506b1155e28b812088cf1194233865e84bf155c823825f005118163ea81e1061e337459c868908f628ca229c313030d10de3728f5d08a505663028158830f057421b8113218623120a4c149030e1b8a376c223010d18de20288948a3b191428e460584be20ca2c9c5e10b25082610490248bf3243428084f911ed177e2ed8251208d142e2ea903488eb00940b2442580024174212892b13f2142c565442580024174043847522ae10942fc861f0c661e443398f730c8a181437685df1601181640989448bf3000482e808708ea455c21289350bf22bb40e78f77134910964888a771512187c2638e5d0c6219143c5879315021c743a589df092e1ee421245df839e177a108c2c7042111d6302810d08e91816000905d0c0a18dc44186ed892e372423a4637a0ba000447d898b20ba000445786330bf219143c8893f0ce61c5a286c6130a191816000808720ba29dc488850b13c111d682e8001238e28e423a45f98df61bf460c87208bbf131c31b45598ab244c423a45c189b23ad22acc7530bf617e483f452f892e200228ec53f0cd5101e28c8407172d145610f8b288a17133c1ba44e98122317a23acfdb0bf2180c5c142f3894a11643e884a28423156410842b9927a249a157c393153508ee2a885de844f13e449441d98c2608ea0afcd7d055d040e27e815e8163118c27440878002040c0ab80010206021c31785e50bc2179c0588313064e1a8c11382e703b1089e857850b0c662e0c3c581090dce1bb40a28e5705e625c2058c62f0bce0c3c2f882b503ba45d2043c0010206055c0438001020618bc15c8329064e02c4173822709ea2ef42d74227800218bc2d381d916a62dbc8578f7283b30a6c2d386051e62208a058c32701620cac090847519ba1454173822703b111d606f88d30292003c81042b98be2196c32f8f851f1214742d98bb50241021e0008103010e055e2ec8eac810f00040818157061e18bc15c808706520c9c05882e71f0e14bc32a851910be07741ad823301ba06640828c1308ea169c5a344759e26170423a46058b4e1812297c0871f0e18bc173800102060ae404e86590b4e0a6c3078dbf1bce39546978e5309e22ee41b78e410a5e12e456691e3134d021e317800102060ae42f8865b0cbe18b42d38cb905ce1c4c5a98dbf14e22ee410b895d010e397238ac21b17a1171e316889882074174081450b857e0b044aa41038002040c28585f90c4227e44b188fb042e0aa467d450b8b8e26dc474850b12c5040e00087250c5e1dd42d5871502061d842d587ed0fd1040e08188828fdb085c55847e992661f9e45789d08e2b00044a3871514763dca3bac30b064e02ec39c87751f0a0594011800f004a381c419477585ce0dfa392c00105621c944b88a3b0c8e1d867b9861f13491d4615487748e4b0004158862f00f21c545d98e3f013a11340818517105a13d45d685ae8e2b000431785a7128e18cc3c586d30e2a46344994715842e2d0c7b942b1864e0c2c317864f05ce0dfc4368f890c220ac411b46378c6e1e4c3a58d048d17135434545fd8bfa1dc436991a88deb0aa480946eb9ea23e52332c2a904f1181614d8d228be736848a045f1861e0b9c1a941d9829220940ec45cb859631722cac7bd20f1144620384e882c305840d9450d893e172a1c2c6130dd612a2198c8951e2a409c1b48724852f129422c90f483b340840c3c751024105260f0830f0de904860f088210a19021e4b084ff12b500060a480870002048405a8665030e22047338fdb021222ac73f41878292021c0008121030e0e3c8134187892e02d43328e7f094618dc73381b30f1605143738187139213fc4e74187830e13fc59b89fa830f2cdc50c4121810e17ca063c60f018d021e00081490d2e021c0c3838f06f604840ec8e7f0c6d0766323878b0da61c84372915b110104864e789c70242134431b4121939204844e741878d2e305c2888330810f1a5c1c48c170ba6000475680871a7222b431987910ce6061c5d18297110e176c2f385e50be2076466841878ba6193c7568513092e061a17bc6450c8e27320a4c1490bd2000417b83850c4202d45278b6f1ee50e16310915b17b50cc61cc838910350526000834102920cc400086210ba6309434b8ead0c9e0e145d1830d04a216520a4c00102920d0225fc62f05cd052661286970292144c30243318c4218c43c586d300020cc405981e1061e18bc65781092462065c01f80fd05ce20f21eec2c5023e12fa198c0010c5e174c61286970662021c2d683858ba6) (ReplayFast.packedGroup 6 0x19141898187161d014e04f8a9100be297c155854b063217ac5878213120500ee054817b161e01841898afd0926191404f8a9100be297c186816b119e0bd446a8a25120e0c6c15f805306060c04200814501e20974769803b021214145aa884081e3017c52f8b230376453c56f40538152027c5488a2506360c4c483817b161e2bf4249805f02d6233c17a86110cba1414030803b857e19143d5864b0f363b4c02983650db63c1c16784e503ee00ec078417b8626017c52f84bd0c2e3652054c09f152201840bd8b0f1a9e017c52f864301522c8a0bfc09f1522087c1558fc7144905ee0308645013e353c548406180be297c033806115bd019e02f8a5f061a1d3c0dd406189f62ccc587405f813e2a4402f8b1f043e0aac8038a2480bf27dc04f8a910556017c56f876f09f62c3c289849709e60514033809f15220c54512405f813e0bb42eb8061013e2a44155839311aa0e142f582131ec21b5c366867304f23a24045846b00bd040e24b8718813f027c4a88a2502062b7c04881a11385040e081809f12a22c6c512817b0c8e190c52f850b164505ee2808ed6820705ec5918103163e289457e817f161e082405d8a5e82ff189c249883a82f7289404f817b0b7a2c3a0bdc09f12a228940bd8adf01222e94114856114bd05ee1148a5f02062c7c10f8a25057e027c4a8817f161e051c164917102f50b26086895082ff027c2de8a2482f713f416986d10db23c1c35884e702fe05ec1f7808b088508a618582290e9e2b7a114c09f12a2043404f8951144a0afc0818b1f043e024428184150616235416986d70db21b343588d3d02fe06041288145038a0c1c1828617058e0c8c192842304522eb428a831c8207040c81a86af161e027c4a884fd144a297c0a382c922f22b7a164c6af161e027c4a882c916462bf427e89fa85931abc5878a25013e25441788a5f028e0b1451986e88343467410b86d70d9a1992081c6af161e2bf42498a25057e027c4a8864d0ba6175c5918adf07ea024405e81a114be0b2439c81c5028a040a164d1e10e720c9c0b2835700460b245ff46af813e289435785bd92a2125c14485bd15be2e940a291788d5f027c4a88a2516461abc52f82570e762bf445d86f11b420fbc36b86d10eca1b742dd8f750bb60c4c7b8473b813e254456f8091174a28942898f8d1b851abe59182f18c86027c512830b1f5a2e9451c409f9432027c35786d11ea63fd450c8b2303760bc452f46af8d5e2c7c8938a24813f027c57e8b1f144a0afc50c91270da21b743c0831303a1027e56f8a25057e28640f0830f03e22c8c50f86e90e760bc452f8a6702120b4436886dd15fa289415f87810626027c0a2815d1475299e0cb8f1515fa051451dd085161d287e5198a249433286456f8a25143e28ec52f8a67163e449c1878efd07a22c3c193818694cf07c450f4a3b94321dbc4fb4a398efa28ce77e919d1385287e50c876f061e289459180b50c863ac408480629433286450f8a25138e2c7c10f912715621b6c52f864b063219145874a1f94322c8c51286430efa3bf44e39127163d286658d88d509f22c3c0ad8b1b09f22c3c5128b23016a297c10489c7163d082612b82bf092e150410f91610dd21d8c10482c4940f141c27c879d0f921cfc0e2910693ef27dc55849fb8726254434b8c3904262c3c7b0814709261b447a08f07109b094442684e693f3085c88849f7842e270a357c30f0e9e2c8c8d28a5f05820bc43748efd2352270a178c2c104ae2cdc17881450626027a0ddd1a5002a2c7a04fc5c503c20c3c0cb8109033203740458dfb0542027c7d68b1f043e06ec16a4243848629022cbc217133d13be277859688b7116c35749e7823e009469f88491d923da460a8d8902723352012c3b707663cd41d88837004a04a456041df9e3a11fc0ef4531839a140429840d180223fea066c0cd01a233d24f2c2230a16021a3e3c2170f8d278642e822093bf3e147ab49c9842e27024e3c30f1f590e5e1cb86972285261632591491ee525f678686e492e3084c0f949458ba602d23a6c9e70e9a2a9c49e89849283084c7d68000927b0aa41178a6f233916e612b85b90dc924ce15389288d33395c19d45fd8d3217f48f24927855224a23a6c9e70e9a1e2c369919d13091d364938aab20d6279a303c21b22221b2c77e874d2352181c6694929842e38047d3918c924f123400343c385560aa44be4311978236ac1e18db0831f11fc29d82e5205e1d3c0c783108fa7144c24b8f15064244543e98c0e923323fc8a389fc9223036c890490d842e346a031cf15094a12ac24d80629207191474c4901961e284c11789b48bbf1d442ef8e98843308644b448ed943e3b6a468c213156122862f580008f33111c20b8798909304a4095800f015607ba121c849114223441218bd309662e3a468cbc709662e32450cb690492091c86c41b5836a06dc735484b827a154c09b8c9c900f32cc5c88807176e2e9a403cb91100e2dd2424c849096633f44258b928b372d7c2cd485590aa290244cce6b0d3a145c5e74895a3e21292438ccc517ca04bc68b485f85520aac4bc457f8bc215fa18fc07707c60c7a42bc961023e268a424cbd31b551f2e14d85b50d390ece1d983b1015e1f2a416c001104b0e4c424482389760002346c4690d1920861d08091191d1fc63f883549037))) (q (q (ReplayFast.packedGroup 6 0x62408a40a7845e000a052c9c7117617ac049c04d104d01ee2a485d317ea18044468e0910223ba47e5891280ab3e2402a406f842e1d440f28e9880db40e43ac86db059e180c90d403f87aa3cd201ec03d20ba01b201ec2b3078601bc03d85a70b5e15f401f822305d635d401e8be7026e04f468c8f7f198d00f61db83e107c60f6c01e403f80de0f0c15982eb027604fc09a8cc717ce1ea468c403d9b4e383c7098e11007a1c14463835d18f21c3c7df803e80f70f0c15982eb1c2d01be1e182b305d63852036c2b304462fe43e382eb1b4d016e4dd8a8d163a24cc52c40598b4e1f8a02ac2b510623a9a022c23f0c5a355201ccd4b0596480a01ac64d041a0d6a016cdf71cea1614734400588d2030a001c0051ade000c01a8bd4800700146b780031d0632fa00dc11501f6128a001c0031bc23acc077400380061bcc00180051ade00b479b8cbe800700e400d8ddb00062d62016c02d17a9006e00d803997aa00146b78035805a32fc7bf897e805b04f46f1401b98e6379c001807707b6378c3838ddc800b000c00d8bd5000a34240968e81197d00160028cbf0276378a002c01b17aa01bc001cde3000a35bc00186150c2202ac09a80191a11001605580e117aa000c30a8611003225fa001c00317aa378c055897f027a03c2001c0e91bc2000c6ee80e31ba217bc6f483af1bcd000e06c8c7300f603846b780e31ba2378c00280e91bc2031401c8ddb0006105420d8ddf06d2205c27784d91ab205bc0cf802d029e03b40798f811a1100b6224805b0a523d1c34f80a50d6a0a940ea400381d2378422480e11ade03646398de3000a08a405580d50e5a1cac388871f0d0200d465f802d00060e8c25981ba805b036463980e11ade00d465f80c50156024c016816b02de13646eb8d58807303846b780d918e608a40748de1083e00e406a872d0e124312019c37f1dd100b606280ab006a024c2278190800b03a46f08de5000a14846f1400581d237846f2844b045200146ee805518e601146b780e101ce2f546e8802d0066377c20d818705461e82019c0e117aa00b40738dd1006603a46f0844b045201643d08bc304da07da02cc0e71ba203a46f080a704da373a022c03300f6016c0748de1089608a4062805903461ca4036847717aa105420d841f01c6377c6ed8dd1008a379c1f0820880b300cc0748de1089608a40368bd501c6374413f827b1bb2373c02c872d0e561c4438f80c91bbe0d8420d82d708a20fe425c8d5909b2342417f8168819302b42e482710e4e364a053c415083e05b41b48dda80b308a40748de1018a11dc20a841b1bce01646ef406d80ca07140bf40339bd200cc07485ef1bc101660b686630b16317202ac0db1ade03645ea801b827e378a002cde5000a006c6ef806d0067374407380e30271006e0748de1089602ac02a872d0e5619f4384871f0d02006c6e880dd01ce038c6398d6f083600d40bd401b845203a46f0827f050209ec6ec8de91b9e00cc639801b1bb619b402c836717a9006e0648ba109b2137c0b5801b1ab101668a58842806703645ea8de71bd208a40748de10cda376c0198417107e0d7c02c8381049214b202ac22901d2378406284770836105c6398ddb01ba3744140825c800b03a46f08de5000a31cc06c80dd01b62f546e880550bde01b46f48de71bbe19b43cc8dda80ab2f5402a80e91bc2112c06287291e960a24773406d81d237842f78de90382379a002c0e91bc237942258229018a01ec0028d0900ae06b434386910e521d0c23b84150836377c75a84d90a1e12c46f1400581d237846f2844b018a02bc05680a7000a35bc070812517aa374402a806d1e960a2607e8d5884bb37a43368de680db00b411480e91bc2031433d872900da11dc2f7914b083e37a43368dda830f2f5401680551ba201ec0748de1089608a406280ad083611dc3d0826d0e522f0c6e78f4b186a3ba46ac82ff1bb1001603d80e91bc2379422580ad030e1c0c0d18055000a2f540718dd104ba377c20d83fb04e209b42d88d930e4e373a12ec05517aa3b3c1ed8de6830f08a40748de1018a1ca423b841f0836376c6ef8ecf1bc60f5c0c3422981d2378405783b71bc60f141df8ddb1f8637720c8ccbf0322377a104c36902da0e6c6e7856f04d6364a0c8c16b02de356407b819083ef30246e741bb8f4a342209cc0ab17aa04e46b74187827e2f52074c0e517aa03a46b7817f815604e609c817b9dce03c63d28cbe8153153c8da405f842e1e2c3ca86d300bd027e7008c630d95019e18c80b480bf0b5415387010d8a017a030c217054e1dc43b9877b0da61b0438084da80bf093c09c8f7680a702cc5498a27062a298201dc03b12a2027c5488053174a140427e8b1b161e2bf414482e5144a2b0c0e584cd1e09014e4e1803b12a2027c54882a70e621bec36991a90c061c8201dc05f14be00ec05a8061161e014c58f830d08a605fa030c03b1636019c56f847100be297c05a8061013e2a4415586451ab9014e02f8a5f007602d404f803b1636017c52f830d1522174c2a582ab00c2014c7e981eb07de176c0548adf08e217d43b8877b0da61c743808755066e0dec18985790602084c8d740a980be469452f406180762c6c02f8a5f0ede13e418c8b0e80a7094404f8a9100be297c155803b16360c340298adf08e23e7437f8783066e) (ReplayFast.packedGroup 6 0x24d427d816d12490cc628184fd158e05b457242b983d20584265861f057210940d78883042622ac0848fa30c650ae60b682e5000d07a63e9816187b607a426884c7057205843a641e987b60cc411381e90c3e132c807902f021218cc3c586d305aa084c164821f07d50cc61ed862f04620586813837b092e3c548448f1b07060e3c19888f1084a05848ab86f90c363a6a1edc3db1e2a409c084837b235a1a2c1c78c1b0c690f6e317823109aa133c57184fb13da40bc08480b5054e417416086351706405430e435f8dca0a9a18dc7b906ed0bfe187819701fa12ac7818eb3100d09f6323867e81e746440fb84e1063502de0d2884b01e604c405b42499a3a04bc5f941a5834a2cb412482471969067e71188f31c35002e3e78137001503ce4258d70811b16347e8912c80fb168c0464057833e01f402b8d47173e3514223827c80af067c03e8057026603cc60f8c1d06be3cfa0acd1ff142a156c40f8d2107b6417450d89611f5e285c66087590db646348d482d5054e0af4084810d061640bc47c80b5094a12ac307849923e233241c880d723b218fc0ac880705fe31821edc55b1a4243043d78a1a82db0e4c45d816d202d0db6172838b0e9e12ac23f8a9506d90f5e10f84548787188469a43bf9dfa445a1a7c53f069e086c8434331892e3c6419843af803612aa047c37d011d0e8e77e878d0f4e0b3a00bc0170bb10e6e0278d13022a45942b280f885c31f4c1cd88e10fde0b821cdc7d311c213ec3fa82e19d86343c0df82e083bf168c84e8e2d1f36077a1c2c10d11b5019e186815d00ce47621aed1ff0329032e1ae80ca83bf3ebc0ef40a98b1e02a21c0c50308510dae3e9868281ff03fc0944367915a241a1aec5e307fd0c6e322873285fb01045fb42fba472206211bc64d046d057e3068b94817702ec0af42f58a6e14ec7ea87bd182a36240958c28837f2d7478187130b4a0784187863907c6201c088864f037e125c17a8c6b01b10bd678181e1249e402c84841bf861e193c08981110b4a18e478181e109461b8c5b6856b1dca2cd406c81bf0ff20bf4619419585d606544bb810513120d9c4b5874d06b618a40038ead138e121c4ac89d90ba6260c238811f131e0b6418d4195820a26241b3896b0e9a2aec4ac410586ce25ac01b81050dca1b6c325800706b60bac17d898709f6260c4e390c0820b0bd4003835b06ce0bac3f58109094a12ac432853b020a49241c9819485eb0d6c17582fb000e261c1b3896b038a07844bb82f5170210ac37d810920fa13ec1ae84aa86d3174c69c436786b60c343a682eb12b20d9c32783611306001c17d848d0ba6261c4c685330b6e263a1b3c35b000e251469c4361861a3eb4003435d8726260a1adc8df06ba0d6c4c4435d800e237c1758959091a36844c686d105d60bec4c3872f0dba189415f80370e9a124c08f878122720b7c18985831cd61414261435b8aaa2562175c2eb13220d6c1098001000d0d6e4c88037130a0bac4c184ff09f6261c3e9898885d70bac4c8800706b626241ae89c711bd0d7601b85011cba1d321adc2eb000e175c81a896b138e11b446f898709fa2ac41c9897085d726444bb82eb05ea0acc70b85ad0c5a22d4748874c864b148c5354301861a0c02191d05914350c862a188be863b3e14095431b84ae34520bbc6330f161e44364867302eb39ec0f291d080f717843168cc300f505ce2a585d300260e6443086971dd21104060840a82e305cc10f82ab04f205d416a817102ee48b20bac6db0da6192c37d8175170105ce10f86cb0d9e1b3477e86ff05aa0b3c5c0860302e6192a183c84f18a61a3217ac2ab12ed0b7662b807724961d9a169c2a9042e3db48d442a792de0a9c16e8a52854f0a9c16991ff14b10b7615382dd14b23ebc15242f1843620aa16ec715139d0b5e6ce85ff11790b4e169896e8593405c00042a7854e296416e82f1139e1884318878b0da60b2416b8a5485930b24153c2f112de0a9c2468a5485bb0b7451b42c9859225ba178ca53146e087c72b86bf247e25ba16ec4cd14910b5e2a4911711410b4e31782c914aa273c2a482cb901a2282164ca5920ba294c52c89cf0afa295c4068b8a854f273c117857d054e29641738a571752000a153c57d23fe28dc52a89cf14920e8426689e6854b25bc52a910121990a8e78190451d590a2624b84f7085e06ca140c13f16b509ee4fa8f1484db2a744938a3084bb292c08f89d4848b030c4f7853a816314640584229843626d210cc6d30df63ddc4da420d87fa0602104c9d315e507de8c791d483ab04344a44191871e06420e0c465155106fe1b5916483773b0c1a38e6a835b0c845ae8f030a2e234c0904155861e0c9c05a88750e7230cc6e58f0302aa06fc34e86b880c70c3c255806310fa02d20d1c4ab1692006a0c8c59f0371061e32582dd1ab905fe1f98497118a0314329417b9766030c432853b0a2e062a0b7c38f115605b6026801a82d324d44828fcd12710146028857482a731c463a824516e1053e7998f7d191904f601d89ab0742264209cc217043e258a092c7c71b7d03ee5e48d9681e3086451040c383c6076c5d98e3f018503be7b491f1095103b67b491f102a503a605a85d32069036e44f8393110a0e1206cc1991bf6411203dc5e117660274316807a81ab3fdc00040c996fa40ba062c04701ee)) (q (ReplayFast.packedGroup 6 0x22642ec40818446340c7818d4708e22ee202bc223009600c402b80811e06045c07580df01ca2afa02bc02f0096047c4ad81170062215c02b8c33019a038c09c90bc819b00c4025811f005e256c42b805708e2033459e867e819b04cc0668c1f17d2122a066cb5901733a042554081823e045c09c90bd1ad23a04096809480af13fc314832712aa41f411240319d8600bc025835103ba078476481c5044600c46818d1d04e2317c0c69071095500c6111811f10ae256c09c8b410cfd00be1878ec300963fd407689c70c9e00c41a3835103c221d4017811f12c6259c08d8954805f088c6818d331a3a2ee413f827118be1bcc0c68185087210ec2198b9f012a339c5608d47010200bc0d380b88063271c111830f0c9e012c0768ff51aa203ec04a815502d2067408f8d031a2e07d467b8ec304d609bc68e8c5f068a3fc421c80c5087610cc2cd8b9f1582339c69d8285019a00c402b419d8446259c4aa813904ae368a0b4c22b240230ca0aacfbb027706fc68740fb8212470c379819c812b088c6558cbb023e04e2025c04b12ba0afc04a8faf23fe269c79389a4812b012c04a830f12ba0afc07d8ff513523eb490e89a481f7012c0ca80951d5a03ec4d2848d0ba6269c03189a90bba150c08485b902aa25b207dc04b132625741be80a38dd6449a04ac0a3012a038644b83930bae184c0d1409580962574471810d195e1b5c3ab86db0db21d2c04a89a313260b843e980bb012226842b0896c8147012c471810d134a2f8c025895d021a0dec81389a10c8a28a204ac501012a1d347d791ff134e2694879837b0c96409c32289a0812b134c23985308097012c315863b0b421d3403580a3012a012c315863b0b421674111821b082e2f345bb88952171028e025862b0c7616843a6859d07fa280a04ac04b0c5618ec2d0874d0b3a01ac04a831f140502560848ad7012a012c315863b0b3a1e3c2d087cd1a261d3410b806b179a2f141dd83c5178e3f245e5404b8276088c7618241140a012c0848095126e32bc36c86b10dae1d5c09d8af50436028c5668503113a034411e8d1301c205a42b1855f06f614f481382f1052238941a4818106a2107407d42f19d02230405780e50c720f92120c13b07f506c67a28d0e8097025402580a302760904178893503622b2a178c267069e23d2133c53f021a3672120c937159a06c60868091005505a67c387131cd504ee8ff80e0814703847d080a301c202543c7902e8147038404a80a3205e02de020875281473b0c070809501460d2c1a8909d063a40bc1c590271e321d3c0688617170e0dac05b81cd042e0d2205bc70d02d1028e025824101463da4764813a81473b0c07080950096090452080b701462154417838b204e3c641a3834d03621d3c30b830304cd02de01180d1025202da120c241047a324c11f8cb90022008c056812903de20ba025c0e1012a0bc4025823d047e0044056809a85e3168c31d860d071a0fb2025c6f3012a012c3c78ca702520bc4488880685e340bc070404b81c20254025902f008e1d4a051c2f1100d012e04a804b0252003c051404b8de602541d98ca30096304442a43b39d861bcc070809507660ee4178c35105e10ee640383b39a26298a123c13719f2091c67e42498b6a090461141a58ade16a209dc1a51ac504c62b685a881c31d34200809500d60ffc20d822f0492492c03b83b3109206a405680e1047e0ee409d813119d509260848423048208f46498cb9004604a4214824910e209ac5e64429821204c45bd8d7104d62e32211cbd9027604c45d58ec9171d106e08688f487ff1d3403583fe882f492c3e684aa834b290409d81a485e302dc520424d83c2427204acd0f012a09342d185a115ea22745028e57057e0aa43b8921d15f63fd45669013037e2bba04acd0f0e9a0c3c04a8ff510f20bc475685d7044601ac1b584d3042e2f321b5ca0115e2488457642f1861e193c04a81e11e062d743ea830f0bae03642d481bd1766062a04acec30c720c3c17881e11e063bfc3278b3501b2025461980f7064e0daa178c24d08021674243874d061e21e4076806b082e2bb4564837d08de307c5ce813105e2280220bc4d308e6307a200c74d140a0ff6035831f857e0b4a126c3fd0afa0c3c200860f23e218ec2d48fad049a078418f864f166a0a6c2b68854849b100418783fd0afa183c31d85a91f5a1d340358217082e08bc126919c882f27cc50082a905a613fc301905a880312941fe874d00d604241ffc21705aa1b5c361924485370a6c5df4095861e3c0c32792310912025482243fd9a1e168c1fdc93d1406181c8668251057a0b0483489ca87f3372c17740fd861e0784781819707c603f440343f3823e0e8426680251a7e3da466a43db8b3247921a0c1391dd90bc615f82f086630a6c65c835285731f4476d416186620ae4321834102c2262c7b943318572190c0b083f285730d04198816105720f6c32283f38592084c4c243e182aa06b21a0c1610ab10cc63178331204e0e3c1a087d30c690d068138f15068206cc07b837b02120f843df87590db61f4c607815d0dca245a1f0c7d30d150f6e2678af6868318bc78d83318fa608c20f4c4d7099e1d320b0c161068207a215cc4cf15d107a626781e902c20ae428184fd158e135c172874c85730ae445488e2857307a415c83311262) (ReplayFast.packedGroup 6 0x17403b8083009a0254327823f047a030410585d91e2a0922026c05d00990256761804b0012018c1a880770446090a041c02700261ddc11e8ec5048501de02e828f00af3ebc02b405d83c23b0c1a8804b00c63ebc00482fd1a2603443c7823d048621fc01583d90a69015e01583b508fa14d2026c685095500960dd8806801b3b0c012800d213a0d343a782e4801b0174012804d1d86012c03180090106003406080af1dfe01dc1a88243040e08e4008809b105d003604a80250352020c02e8057016e128c1d7860f001a18ec0bd85a8816f012c761802500c601340048435206a3fe4177824302f61f2a04ac083004a0134761804b00c6002429d9079068e0d440f18e3104861f1414e869c810701740128ecf010614d429d84651fa2078c7e1845e81070174012847b057101760128057049a07845ae8f03061e017431587d51d5a03640de924f0315018e76487130a6d015e0129017009b088c71085d71d5a3b0c3b5812903be01d40318fac805711947eb85a11d95009602b802b01a20094157804d202d009602b802b01a23da4012841704b600243c783870012012c761835103ce3b7411c8edb0485018e1a688068057129425583930446012c8f88025082e0024031802b042e32ec681812f1799015e02b804b061e03b47d68025082e0024031cfa9000d015e1878fad004a105c004804b0056088c10b8bcd00d6001a015c4cd099227aa012c009009647fc7d7902f1e3204241118025061e3fd47dd8031042e00ac02b84c902b1015e86886d70da21d5c36e805700c620e42648b1880c713245894057857e189c117811f05bd00c63798e831ed648a40cc402b9d863da46818009179a04cc6b48351031a29046d88c6f040e488a012d1ff1e32183c8178f6902120e2c7d7825b0ea602dc068800d07ce08f4012804b01a208f42648223001201545204025a3fe088c0258bb902b2434436c86750522047c0a1800900963b0c148811f19d205041a882468013012c0128009099213340ca91ff1f5e015c0158f1b0ea600bc0318960805f0324172402b8096002426681951f5e015c8ff84c9004a00bc018806301ea088c2f98bed11c21b4401588e911d61474472402b8db21ac4368811f021a00ac048899b01062662015c02b03020bf414040838a7e01a410f8bfd132901a6322866a80c70afc47389ad137226dc0868caf0c8a124c29f8fb4806300bc02580090992009424b90271e2a0dec0848c0f01ee32bc27b86d707de1c8c3e988e7084e265a017c04b001213340ca8faf23fe00944b283850682258a004c009009600bc44a8031021a025424691ff12ca065455c8efa8063012c004802f112a047c0868caa805f3b0c02580091ed200940688d130eda00bc018811f1a0604240418195019a1f345cf80690afa189c0318cf7039a087c5dc87fd057e32bc10a80d31d71018e1a88f3700c5034e76181950012012c67b8eff038e3b6c69f839f0f46034c1438d1d068a34ca041cf6901a21db4689802f01a21db408f8d03074a1a6c5dc821f038a42744cc8bed09d1018e62f82711a3900c602580091ed200940688d130eda00bc0848963027200c47d78eed12c900c67618109004a012c0048f6901a2344c3b6802f02720b5436b875712c61f3485e834d1e6e31bc048895b10721d3c4b3402f821212348ff9017032a0ec4041802f12b620844b2402f823e0fcc3858c5e8013009402588db023e00240848f6901a21db4681870d091a47fc47583f303290026761802511b60afc0258f1511ca00bc087810b0012239c07a84a509561e5c30b849b06f61a144038347069a076c32781650ad60c0c47488dd0e1a392a004c11f0c4e1ed43d991d501e607dc39a83650cee1e0416f828703fa002479d82350afa14fc2c188e913ce0d72017c8db023e03d46554025809600942668195099247fc7d78057005e129478a84ab09220dec66480fd136e25844dc89ad0a7e157415f90b2805f012c01284c9061e042401786f31d063fc417e819906ae0514189889b21220a9a017c109005e012c18780ed004a13340ca8faf099200c44b289b9057e09340f082e101ca3b4a018cec300960c3c75681130212009426681951f5e015c8ff84c900620d1c0eb81dd03c2060c1fc89b70ec214fc01387ff054a1b9436884b70922124c25189ad05122f3c34e4031806200bc025830f01da044c01284cd032a3ebc02b91ff099235443b0802700c6039406f8491092612b44d680e306de3f5c27840df81be26da072cb2b027e2c9206fc2bf0a7e037c4008b4481c733cc09f8b9a81bf0afc248821f0d41018e1878d51027500c6025802509921f8409d8960805f012c01284cd032a132408f8137026a215c3f081e11e06121417f81bf1d022eea012c30f009600bc018848d23fe03b443c81951d5a174c0318109004a047c4b28967074210644b081e105e900965cf80251a7e0ef406f856b1a75037e6a68f6919bd015e311862712c900c607a802f0062015c4cc8223043e340a066c3f3043e26f2018c0f5006102067ba84370dbd00c602b8ec3019a0d1468e82230102340c01880df17e100c602b8081019a0c3c0188d51005e038c407848b08b6117489640e380ae3b0c1118d0300620d1468e8b5d1dfe070c3f2826b1a2d033602b803118660c3c6a88081005e3e2483680eb1d5a)))) (q (q (q (ReplayFast.packedGroup 6 0xa3483389d48137029c08f88ef0d36284479681048133020c7d683530c5a0d540ed81e101ce0cc4043905f1f36003c073862d0c1a0ad47c48f33052635b420783b50cbe05843a08d5e812b2c4c4db822f1429020e04183530a0a197c1498844811b00ec48083230a0e0222041c629012a026c4b4835506a618b4198861b038a020c0468003120202dc89389c10926039c7d6809917ae02844778c890d52051c763865108c205144ba88870e7102de3148969057e124c322860d0da21b6c89c860b0a8627044e285d31485026e31686290662000c1aa81c50c36020c046822f042e026c1118dbd1d8e1944233880a813718a404a835506a618b4198861b038a020c00189010926039c7d689fd013223fc050809119121aa4763865108c205140a388870e72275204ccead03ae174c7c4899d213d02561aa81c50c5a0cc430d862901060234001905d012a08bc04c80cf095e28347d6888081330d540e2862d0662186c3148083011a0254001822f20ba282c50a8645042e3eb44408984812b417430d862d0c520d540e28083012a25841aa862d0c360714314808320ba02544db89ad0c8a18347d688a116de084c4664095819e12bc4d78fad16dd0236314862d0076025404689b9019e26c204aca17019e283a046c62d0c5200ec30d8ca081070cc4041808d012700ec4d385e9140902363228003011202344d184f91ee50236322822f1402085c27c89848113282405389aa81072b9c4ff80a7134100763e98b16801f059c0b2800f003901de0f0830f0c1e185c927878507c200446fd826320d2031a033c4710d2e0dec1298c052101018e15e830080af301c91540558aa230ea027c2a90bbd013603d8b8a8097175417240438c5e00f2020c067118900a62ea843d088a0264014403f81d207848f0403186fe2752015c04f22ca048c20288b8803b20cc23a8304802f007c00e80168053022420140258b9a3fb42e740178052473408a40138c963b4c36d82c105aa085c4ba400d85ce216a005c1d7186500160db80048013004c01f90271d8600241a3801703ae48d2004c00b007e128c307863b0932004c00680091f5e121c20b80248013005c01f84ab02260c3c6a88547094600ac0768009053601041088031070d010600b8013016a00ac00b803f094612ac089830f1aa201042a3400b802e00fc2558113094600ac0098ec3091a1a5c05a82ef0a8e002c020c29b02d23d8a005c013005600fc34b8017094602d48ff800d1d86105c24c8041001209b425582a9090e409c208830f01da0d446da800b033d00fe00b8d0f007e15ac756403f807e010c7d787ca808700fc00688b100ad00fe7618017001a00fc2468faf1052128400b8d0f01ae00ac18780ed070e002201fcec31a1e035c015801700960c3c0768009007e090c1a883868057005c18782230056128c2b8864e8057088c00b860f0c7615b47564025800e02341e340178056005c03a804323fe1e3c1d784a501ae332200bc02b002e3d7c0158cc91ffe129200bcccb00563b0c31c804d0ace024c00b84a723e20092026c02b0f1e12aa020c48d0762278a015c0170012012c7618d0f0c5239ac89691c513b20d142c7802b0486035c76180171cd60d14025862913b20024687912d0b1e47140158243007312ac02083ae805707042c68038802f3b0c0098017092e3b848738013002e125c437860f0c7612640158cd90472013406884aa8057004c00b84970c1e18ec770849909360154025802b0e26002402680b9048500ae0158fd080af1f2c5d98238809b012c389800d0012035c02682430f9612347d78bb3116208e202ac2230ed615bc255404d87aa3f4200bcec3002e012c389800d0012128c22c84a51a260454068804d036613dc2308e2100aa015c20b82f31f86090c2468ba880af3ebc015823d0362090a02ac4f7068a3fe42df869c809b11642528115003a0344251804b0e26004c00680090c523b8431d8b5921de0e6c7d783d5047a015412140179c320a5a009c04d002e09ec00980571c3201766eb84a480270134761801704f6004c0068009009614d43f98537170a0d440ed806304c9005e0268ec30026012c006800900ba14d417c87f30a6e2e141a38351069a018c179860f0c2e126431d83730606115c2d4848908ba005a031c41701ea123441b8489018208fc03b405d809a3b0c0098417009603d4004805d06a20d343278063091a3f543e58077848638843b581310f2d018e00680131d86017402682f30c1e18ec1a3834d07f2030c2d4405d8a76004c77f800d091202b402580f5082e013415c8b3500120174246823f048638843b58797034a12aa02ec0131dfe0034761804b01ea105c02682b9166a002417982230c1e125c8df82430c761f2c2c780bb18a61a742ec833e80af004c0068594809b013408981e10026003459a90550359013643e84aa802747fc111807700ae01340258ec300c63ebc00480130c722db4041824306960d141fc805c81070254255401380ee004c026853b090a3ebc00680090c761f8c30784a50722025404182a31b3d025614d80d10479020e40a86bb02a501de026853b05fa0f8c3cb40138706004c026853b090a07bc02b802107d212ac0df8d1280bb013429d848500a9015e026853b00ae0f4c1b8404da3fe3b0c1a683510096018c7d7800d0012) (ReplayFast.packedGroup 6 0x262c087822d02c2042c53f863d0c61042e0b08a4d131640c207dc08320ba042c1938a4d07d603ec003410f8b2613d2085c0070c5a417404183eb0cb6178490980fa81d3442407486e71316135c08688fb127e253449a83dd1ccd03ee73384d1125903a64e88da1121102562e58412810703ec041810f0dda41744c580950c6e058204ac6310f161b4c04a81391b421c3204acf61221a2742041c30f0c5e020c04a81dd0d2902560419089012a146431788310be1020e187908901d23f94041810081d318bc04a830f2112146c28c871305ce042c1948233175d0256087809501d2046c05581ed01f61bb208dc5110fb220c440e865f0c1e2e645e740e981f6025408780e90cba0cac0f68f4f084903a604a80fb0c1e211c074409581f602540ab80951d5a125c278842f204d0256087905d01f616ac3e9849709e6051408d8095176622b40b0863120621e2c51e8545092a1b9c162411ba0ba03ec3e9810f0b56197c404898b02c20c4c50e8631147a123c24a4095892e0254087832b09e640dc78a40959c5219742f6860f0129045e1c5843e821f0c9c680830b0c5e0b9c085c08310b5041655085ad0c5a15fa07ec62f0cc103ee16491551e2a409c2b88ead1ff9034e0b08e668127124c069406181f62bd40498a7920ba018401d40fb81f6269c8ff84008127002404940fb807603d450240f7905a1f0445040f5857e18845e8821300020d8c25d40f38c8a3faa067ccd31ea2033a06fc2e301bd03ae0288f7c81d3088c21240e58bae37fa043c5fd0746176c365808681c705948a2800e810f021c0f540e183d616ba06fc0890075034e27e8f531e0e051c426902c819f22f410d916880ff01fc57c82ab00de26aa03fc64b0e022e040e287830d9a0aac0b8821f12762ac40c9827914960424045807e813f13fc3be83bf00cd01861558e570d321bec851405f8012430201fc327019d00be030802f007e017c4598ab5150e027c07080e323a6034c06f901523de0c4c197832d1a9e1de435e8b3a81c7038c2cf80de81c70e3c0dc40e1950e176c19d86d32372449450940df813200ea06ccc431cf5034e8e98b05016a015c4a1409f80c200f202fc02f00c2017c175821717a227a202fc03d23ce017c0008f33248e000410986330f161b24139825110c202ca02fd01500be084c10b80d501a5017e80a8bd11aa6017c4ee408784a227e202fc1770c66017c069403f80c200fc01e8087013e035405940d393661e7c4d8409f810e294454382ab2372027c1348b10810f084c0438a51150e3d8415586d7013e1b3433981751621021e1098087145a02cc0bb861f148d021e1098086807f018455a800714ca28d4155803f0426027c559924702ed00fe0308ab5000e0aac05c8d7b123500be030802f156a001c01f8a3501a6021c10980010bd6175c1c984bb0f72152c1bb40878582021a069c2c1000e271c0008213010f0b3c36d8795248e18ca01fc00700c22ad401b8327061627a41e1877d0c9e175c2e98001035e033c05a402f805e032401f80d9010e40544e380d30426085c06a89ad11ca42bc490817c81a7034c5e886db0bf2037a043c0870426034c5e886db1102037e17b864a81b3491c319878b0da6034c109800101aa0b92069cf6117a2273201fc0c9064e0c2c01f92471f5a18cc043878b04261b4c0678bd1059e22442c340cf861607c42e281e1236621a44f0403f8192033c173803e819f0c2c067821717a217e450591ab1f9d033e4af894117a103264da82a9013200ec03d8b111252171c528402f805e26d458582a90c0e094472b86bf049608b4509890124422c442f083a921c500be82e89af042e2f44506401b871640bc017801a80c30324030800914c90186064806106b6032401b800700c2038454b81af0f0619cc1568745030e2ab2030c0c9000e033c54b91a5146a0b040ca8c9906260184295869c819f03241558333006e219c738819505662ab410b8865030e145c20b812b106a3ddc7c986fb0d921082064c00923ce0322066c10d209503260048faf23fe088c15980c9019a2a0c4868a811dda36c472b81090d7e092c2a9824e819b47fc7d78009019218a491e80cd160e085c34c8fb90c0e158c66985db161a09441bd853d0cb217440ec84a2819b48f48ff8faf00120324660893d141903264d789b107ae25ea05dc1d31f2502e60008397123e228202bc1cf00ad02de6248082816323fc49e88ee8133284c49e89b4812b14645ee865e810718a4173809501061f4c316833106aa0d4c07386290c1a183c32782b51f12175c149880f03ce026404385710945026601d80991e6615b41da90628133174c2eb80b1081a2f8404c40b181620e242bb40b18ad6128a04cc03b0ba6175c00183b5081a202c83185970ad6049a04ac0950c5a0cc41aa86290b4e3b24538409581061f4c31686290c36184404a84bd0132417431a89d10272325a04cc03b144225a482689d4812b020c316833100060d4c1aa8629012a28844b4821b0b4e088c6df40958fa6039c0e2862d20ba02545018a3d095e141432f82f901620a4c04240838c5a0cc41aa86290106078476480990b4e29c405b905d140629fc47d84cf114502de01d8a2112d2099c47f409986a6020c316835503c20cc400180e7038a18a4308860f013200ec4808089013623fc08682b517d6)) (q (ReplayFast.packedGroup 6 0x26e2d680da80fb01f44918083810613f4280808d956a1f4c55e4083806e020c4f8406791a2019a03ec07d000d02168938efd01e501f60468a3f010a2af401b809b158a27c415f809f153e0c6455a84f901e63b4c77e807c8137023451f80850b6202d2046c085032a2af443d89270fda2b1427c84ff156a056c54f4085810a07c40034085958a16cc51f89270329020e36a82ea80fb0cf489240698016010a02ec5d30a9618bc5c585ad01d5014616390c6809f1cbc36e82bf00d2047c16f85830981013600580b2800b00148484045800a4782019c04f12d100161938bdf061600cc3e981e103c601148e2865b04ee0012022c03303c2288c30786111c3a1f4c02e4033805a02d45118327061600c43f8402d805a18b45d98551013a178432d8327068e013405780330c820114476910a808b314c2758044809b18b42f0865b068e0d0c1938cd7013a15445d9830710e500ce016862d0bc2196c1a38343064e335c080809d17661f7c061800b006607748ae804d00a22b3a026c1c51d9201f4688804d13a501f652580cd127500ce31685e10cb60c9c66b809d001621cc1d5803280ef28248c08af8809b1324026827d13a90136264804d0cfd01464fe8adb074a24ba026c11f08e22cc2019c487154a08c4723402d805a00240188033001600fe11181248067002401685a680630024173402d801200c401984870a96174c005803b154a16b4612857303fe3cd401685e50a96174c0288c25029e088475680d11e2900ce01f80ad01ce01340f5807705ce00cc13440778d3a0d1c03e404d807e077405780ab0a96174c02683270cae09a47998e210882102c0b182f8809b152c2e9804d0b4639ac31487b71e9a2aba026c1c5006200fc0ee800b22ba00ec5d482e70112000c19180b1021a0e943568918807f00c460b81c5001600fc2f285e717de20c40428005036a075c511865d007645745d482e70c1e0224001832309e613245a8808d0f9100fe01885d3007e3ab420386a30cbe214428d90a8807f221c0f58e3b109e3a8414582688063152c2e981c500161f4c75681db03c62fbc2868ba9007e0edc8ff802f00760b9c044809b11fe04345218beb006100fe0ed81e317de305c3e985d30506196c32f889902be04142a6400f88c60252005c083001600fc4e3800f009a175c450882307260c6a026c00f001600fc4e380499c421dac45d400f8562002c026800b0092152c01f800f0022271c1c988270955012601f800b182e01241c989730eb50126005854b001e408c30c403f801e002c0418001007e01242e9854b0882127c2e58ed104c22182024c03f00f202dc0058001001e020c069830f03c2193c42e80771da20122069c1610016020c01f8a4f0002084c4c2910d112102f60b9814e816f020c01f800b00020a2c7998861149e02dc11380d2816f020c0058001007e0a2c79988611d5a15b40b080fc80933ab43ad85710ad212a407c87ba807f003c25f886c801f02dc074800b00920004007862d01060c3c0f8803f10ba02f444988d30576337432a85c4816f002c02480011e66002c0248001001e18b4308860f010618bc0b791530216038c43080bd0b5a059c09581610c1e00040b782130c1a460c0848107095215c42bd80b681c7002c024800101063ba48ef820105320ca42e980e282173df483440e980160124000800f03c203a42b8860f1ffe12a207dcd1318f903a600781db0256002c024800103c2078c316860d1c423ecc0b780b78c5e0b9c2d680511a5e300c08a812f199d0126005800f0c5a18344e380b70726175c31785730af2012466685ac816f003c0058fad16ca175c4e3862d0c1a18bc05b80e90ae615e42d68ccd05ce0d62074c393001502de194832b0caa2a62007c00b0c5a003c0418b8b1e6602dc14588610c1e225a05bc00b001e18b4308830b064e38745c58e2113be02da007c1610c36003c0749030801f0584306800b001e2284084918881d318b404186450c8640ac586893d1365003e307800b0106208c25483930ae23ab4113400b8dda417400580e90106484c007810901f5003e005800f061e03a475680b5095610ec21640fb82c2399c6f7916a81d3003c187874f0dd9038e0af865e8017003c3ea80830dda002c0718329064e062c0908cdd012e21aa071c62f03a2003a005c32b1f0a002a007c0e301d201e400786ed048a0db2071c0e301d2003c0418bbd20ba020c1f5800f076e00bc32289471ee5038e0748083001e417407d82e51106262c07140fb82c2020c00783b7005e191482e898b07d640c2074c00f0106279439c86ed01d2375c81740e993ca1ce4193830b13bd038e5268f72801f038c82e8947000e020c31987910f1a1d7407d800f129624fc49a84b507a22534285892a801f03a407d80e320ba251c319878b064e0c2c36480830dda142c90980bd0e721c8400784fd04a227e44d740fb8106417407189470c661e3452680fb0f121cbc3c5800709ae164449f893516f2124c44440fb94fe1df2074d05d21f61f5c07e40e381f62ecc041810b0bc203a4185832714b63c0428b80e281d3020c82e810b0bc2484c2ed80fb000e03a408d810f0fcd046e457811c821f095c45385fb02c240c2074c08320ba484c53f862102c218c43c587890da61cbc074410ba0ba18b43eb80831012196c1898327079e) (ReplayFast.packedGroup 6 0x2f2010c0110d2e30942d18979000e035c03582b310be426200fc01f002218a461285a3000e25e434b816b0736035c086806b042e2dda00fc01f0d7e0044246816b14da0e9c04880110c52084c4bc8f330566217c431824f18fe31ec2d1856f2032001a00fc6d30ba600844878d39003d00860108a75002e30ac53640218e3a1b4c53685d309fe11c483e87211456180c16782131a721a5c487837b0701007e515918d12f100460088a7c803700245364011a0ba29dc00080b30c5e174c06a897905d2276c12c801100c1005e322800f8fa600ba004c00f00123c643079052801f003c0348017001f175c007838b094640bc1d786131691005e00b800f00b23c6c8b7802f0c8a006c0ea810d010a23fa00dc1931d6203c200bc04b205e1c940238753001f006c007847f1e06063a007c38b09560e2c00785d51d5a0ba438b8017003e044c088827501a6009c07782b7004200f480a8ba9076a2fe46a180de8043006c0848f1b005e417401286350041009600b801f0212405407b83670c66084c7d14021931618c43c5878d0da603cc1af400f802e009c1c580ef1e36003c2eb89c716060b8c379818d175d003e78d801b002e009c1c5804d0946183c010800f031a062404b810901de00bc014802505ce00d2012c64505d200940198ce31a4e137489f403384ba082427c904a80533ab401e400f88660254766800f1d5a030405f8fc08043183c013801f00363c6c1c58b030042045c766800f0cb10086326860f00363c6c240847900921d04377829f0cb1005e1c5801724720e5200bc113003619341ca802100f2005a00dc01b1f76006c186838b116e40bc23f8b57022200a406280508037006c019804d0baa0e2c251860f0c2e0b6c01b844305f60cbc32d865d0b92386418440378716128c24d8613205e175491c8047186e19bc12f85e10fb500ce01b803907163c6c8b7802f0c8a016480a86970a962ea4173803b0426000c04480b106460e940194039806e05b402c40378036015c1c580390ab600da02bcf1b22de156c01786450716015c2ea8f1307de1e74251873f092219a401e40578716156c251902f0c2e034402b405994422c5c57c83a5129d015e01e90691766098a024c64f119210e40638876806f096c1c58058804b2c8458b8a8f0c860aac02b81d3129e10ac7dd8a5c8023324c0534001800201d4034801101f60004012839912e500960348001006e01342a585d3009201740128c170402199a02ec0111ffe0002024c0370022000410981e9123a00041098fce806f004400080690c5e01241c981b90b5a0e4c0dc8a69011d0046034804d03e201a40268037000218bc00382e90022121c02e81b909561f3404f89be80bb121c1748007071215bc02e820100ea2abc0f583c108c63b6a02ec39904410046034804d006e000400883890732088403480010ba6152c10080258fa60092008c069009a174c2a58037000218bc0dc805d0022008c0138201040616b407080250b161aca02ec069009a06e404f85d30a96305c01b83790152183c24c802500ba1cdc327830d053102a60009153044100de034862f013601a402680db14d201a401b90e2813f29a4551400180d200047ad86711049023e00382e7023100de2e980a9006d00be0478009005d026609080dd0291020e10d8082811f4304017c099005e023c0594099805e027c04c80f512bd0266017808f013217a44ee4099813e026401780b904260e8c365877302e9027e01e808f801600be0648b0b0452030c56a80c9161600bc1be8b7301922c2c0618ad5013245dc04f802f06fa087c237808f232e0a8454381e12121027e04f802e8193038c52880c90199038e06180e3008b0b9c02240e3942600bc04c830d15d603b4174811f099a34aa069c47917f5030e0618a510132034c4e380cd950e033450940d394a20b0401783b716163c9c90e803b162216bc2c940cd85560c54633867923160cdc588825116161bfc75f81ea8187026435291a5161502de2378006815f0e4c44b90170956126c0688858813300bc02f80b701862c2c0578099150e072c0868748818702bc02f8099016e2a1c0e5810d0186084c10c82d48187026402f80b7015e2a1c0e5810d01862cec6858ad481870edc40940b7815e043492384d720ba02dc0e5910506723dec318837524b6496413f878b0f260b0c3558675028609c40d581790d4e054205bd24701322a048828213084a3d6c45083930bae2a0c2a58787150902be04c88f700be250c07a80428157086c3d8409f94a20b0404f89b4813300bc005800901322c2c50982bf2302449c90e803b0dae1b44588862d0eae3d4c2f08f950cb60df4189832715aa29446bb823a813300240058a13057e250c4da8099034200ec0488ad5202a001c04fc06b05a502761598bf905c631e2046c5ad113d00de1038b2e800f001c01b90c081070ab43d888bd0df61dc429385f680c73ffc36340378012001e003804d006d001e031800680fb47940f2911080c700dc03e806280e301c4450407d8a9622843e18071842605da031c03700c6152c16540638016275a01bc07d064a0274041892300fa29ac01b80710c962ac46a78e990db628fc189825100c60b3a038c071153e13fc27d808c813b085c17540718106248c0388361147d01c603e8a6b05da0b040ca80711931))) (q (q (ReplayFast.packedGroup 6 0xbc028868f234d00be025806b005d0326029893d00b1031e03482ad0085024600c8001007614fc046c8d9000101ce0488074806322f4000402d88c2023200cc031005a01cc29c8019090611ec06386a30d11006601680730a7200643de80c7805a01cc29c8109003200c409581a9107901ce08484ab03b6078c0848019006201cc0958b7e818b043402e402d806200640848713082e2dfa00cc02d02121294309860f09560e4406281e303b600640f78b7e818b129424d84ab0a6e14ec1ef8f81107900b608484a5093612ac01685370a763e041ef8806805b002408488ab069a193c01685d881870424060c00b094902a627c84fb00cd025e2e587ac800f0f3400340958742001a046c4d9081d00be27b802e80d71024017405582ba00ba025c49d005d01263228a06806f18b43f4402b8bc218b46614023842e0162006c097001a008c010802b0092018c0008fd900c100ae0468094804700dc0068023005e13f42ea806300020024054804b0e9e0b74015834d00d5008e0818c2d00aa008c14c402b8012175416e87b9006e052c173806b09fa00bc24b817f16d60e4c015883c80d70024003806100c601ac2d78c028153087c34c85db165e094473d80d9169a1b2a006c095001a023627e800e801b00dc0468063001a00f201bc09700c6000401d80950c921f4c01784fd006e124c10f86a1057e00d204bc0950fa602a2031c097072600240f985ad00c5025e2eb8009114a025c0828020812f16c40b64095812a025c24b80c1112e0002060c0c30076025c10f80c12071030e04a8097018a030c00040c58c5a1fdc7ad40c3812a025c2e180210a82087c2af80c18eb21b6c8ad82d4817f0b0415f804c817b48847b0804c802f095c02340018002005a04ec001013901de000807680ff000403f40b1800202c2009c0010025016e000805a8173000409e403b800200ea059c0010f8d02be00085968153000459d40a780022a9204fc0010ded02660008bf8812f00048b7409580024572047c001111d023600087dc8113000446140878002292a040c001145d01e60008a8c80eb00044fe407180022b3a034c00114e5019e0008ada80cb00044454061800223ba02ec001125d016600089ba80af000440240538002286a027c0011489013600089d48097000448a40498002242a023c00112e9010e000899e808300044d5403f8002260201cc00112d100de000893a806b000447f4033800200548d2801680430004513802112a600cc58e83a515fd00ce0008a2700021f4c017802112a613f48e98ed68043000401b8035152600840008032806b000401b8b1d00722b8427f8033806a00cc5304039800200dc58e803514c2271c00b821f1ec22ac436b84f90eae00bc2978562806f000401b803f1526271c3e98035007217145ae8517013100e6000803515fe00fc549830f007229841898081144d00fe00080370fa600bc01a8a6106660aac5138053200e23f419b821309f61bec57086d321aa12ea01cc001006a29840e281e115262e0437e8a270dc23e9457f4037800200d400b821f0fa600dc5498ead0bb2181414a8556806f000401a8a610556401c5134035800200dc8e9802f061a00d47d68ae1144e13ec36a89c4806f1f4c05a40358002005c69c86a50bb100ce3f689c48043000458e84ff15c2002490a80068017125c017400180020134317800b007a2e2c10980870041009e004808c8003009c000862f0dda00f2013c0090002013431785af019500060008191009900968a9919e8043002c01080b30086174c0008259115a152c0384021808603d44ab401d918a00ba00dc1cb021a083200bc03d00362be40108009000e009400e802f0926005c52e814705820434266889b0d260b4418985050da21974714861b0076013c51040258042005c52e86470a021e74004873f000e11cc57c81fb098a00bc73e84970a0a211c17c8b21028a3812010c0210037006c4a7402195ba024451081a11381006e0128b1705ce006c52e8021001216bc01f4025861e078451082bf13820b9c8ce83550da20c4c36e878115f1008656e84ff13922ac200fc1092095006e00d80b4802f232c5108017001b0c2c193862d0019006e00d8a8f003e00bc3e98b611442008437d86d3195e04240204021855605741868b81066e07141898dfb0ff5007e7528add09f6191400d8a8f0b12006c5478af91d4a2b7427d8645061a1e6c3908f070df62e040e2864f003e14145b1814511ae065a00fc65d0c2208da00dca21003618b400b401b94420c9c32d85e1002f00ec49e89c08023004453b801712f2086c05586bf10be088c159824f00ca001c6d883cb07920c446d783ad1b51005e00d802114ea005c27d800e802f004453b802114ea005c00f402189fe004453b80210bfe033c4bc4021802229dc00fc8bd12f100460108a6d003e29ec008885323fe001c237802514ea123403085dd0fa6219401785050642138c3b184910c123bf486984a4804b004432184ff2102177424680608043007c53d8979004222ec00885d707260e7403085dd021225e410b83da8043175c53d8d39124e28aa00fc021003e214c05740218ba634e4010821712f100865158f610dae1b34339807d12f1007e008801f0042243c53685d31a7228ac323802514ea13fc03340258ba6152c2208a8b0fa6) (ReplayFast.packedGroup 5 0x487c7b0401380024104021400f8ba629a401b400380060014176801300b6003c0108019000a003c17684fb005d006600282570c8e360c83e903b041e192c36687650df60c4c36d80191d3e16ec032806907ee0c5c3b48b81043a1ada009c00300420014009892700b100662ed85dd00a2196a009c021000a095c00c800f05da1b944be86d706261d946f9803b23de176c74f802e8007000c0098067003601fc000401b8006004c03d80c90075004e00280190dca1b4436c86b1002600ec04881f1001e001400d805d012601c200dc00d0032003c27680b08027006400782ed0c5a178471f844d0aa20c4c4be8251012e1742001c00300f20aac0118005200e014a001c00f000a000c03484fb0fda00fa001c03d000a191c0098ab1015e000c8ee40138556003c00284fb015e401c03a40058026006c0578043000a17fc30186432352008436b87570d9a19cc669807d0001001600d80af000a00ac69c8029008a0acc1718da70ada385a015c01b0086003436a807480370114002801b0072012c1868021001e00ac27d86430efa085c3ce8efd059e3a6439f8609057a3a52015c4fb07ea190c01f80410f363abc2498eab0ebe0c4c28282051c5200ea00dc2b3000a00341718b4b0f3a1ac4015803f00360182015c2b305c62d2c006864b0db61e0c339803d005600b404e8217224a00d2016c66f014207e489480ad066a08fc5e140058542001404c4013809e011c154821700aa004c01d8031042e0aa4036800100de00b43a840318c8a180c00782cf054e072436b401380aa011c10b82a90026178401881eb00f6094404080d90c063a62018c055008e085c0008223117a0b9c59f401380aa011c04f8031008e015404f82a90f0619cc0158013021222aa02ac4fb09fe003c153404b807202d201ac073006900b62ee80208007176c001801900aa00ec8f7807b0626008412b897c8007003c20a85db05da000c01083f50bba00ec316880905b200b4159809904ae37f2001c415001e13ec2ed82c105da191c44385d303d6012c2e08e09092600dc1b3803b05d2160400140558bb6177401081eb04a2003c0f880b109f61492028c62d007500e61b48028805f010c493804e805702dc2fb402980523eec0008029005e00e401580b500aa015c0284055861a068416b80850116042402a819a807300e403580ab0ee100be01480530002087c892802900ce022405a8efd07a200ba03fc05300b2068405582a90ee2028c20f85f680d701d437a803880a30214017402b816a02a43bf802e80530c340148033240a00f40158090809701fc00840338baa00ca017c30d00aa002c3ba830d00aa)) (q (ReplayFast.packedGroup 4 0x5c0008013002a1ce452d800d1daa386440040178c5a15240524013800e18b4008800305b200840048223016616bc6d2801700220084059800110721d6436d80bc8023000c0048007019601ec2d74007800e000c2eb802700120e4c309860d004a437a003c5a7000600240598223000e00ec000853f0166088c05c808d1b8e042455c40078076000429f8003001236740848ab70762371c04a8076800b00cc69c4003800a191c001800700e213fc3be8efd231a0102003c0070022000c26480130212206c0604013800a001c006904a8023003400280c52095001e00c800300220c3c2648007002601240604013800a000c28f8109209602a400584a306f60e3c0094007800a0064001851f011e13243238487014e007400580c10186116425181110dca0dec36b871b000e00ec31687f901fe351c08f80748033006400184ff00220c3c26480050c8e412c084801b06f613fc2388d050862095200cc7470046000a008c01f0006006427f800520fa1bec00884c9103500460a68010803f000c00c84ff000a007c0604023800a191c2844019818e006200ec51f01521cf200cc0030032147c05380bb00d1001e04a80068033001403480030c8e006400080830085006e024801c8033000c002801900420014176802e803301a413480c70426) (q (ReplayFast.packedGroup 3 0x40058007000601a400680db000a0024007809a801b002c00080070006018c0344003882a000a005c003001a001c0058896801b000c008800d0ce6001c1c9801504263d6c34b803b10060082006c005001a3612008c0070022003427d8013009e2b6410980150dae02fc16740158556001c366867304f23a24045846b01c9004e006800700062b641098f610dae1b343398007055605d470080208023000c00886450582001c769833d156100463228007010e000c249864b0f361c846a786db1e0e1dc4189801107de45f4282865d1c52183c026803b059a44e2008c00707e23bca003c03d0003001c00180110042) (ReplayFast.packedGroup 0 0xbe0004005800300d200340028081000e0084493803e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29687 : (runProg 6 (evenMask 217) (s29687,get4 s29687 0) p29687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h52 h56 h64 h76 h84 h86 h90 h91 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29687 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4171 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5474 u91 91) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z6845 u28 28),Z1902,Z1902⟩,⟨(R u57 Z2943 57),(R Z7646 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4524,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5626,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R Z6993 u28 28),Z2069,Z2069⟩,Z3373⟩,⟨⟨(R u65 Z428 65),Z4967,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u125 125),Z5817,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2364 62),Z7208,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3619⟩,⟨⟨(R Z678 u30 30),(R Z5125 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1735,Z6740,Z1735,Z1735⟩,⟨Z2626,(R Z7457 u108 108),Z2626,Z2626⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4346 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5497 u91 91),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1939,Z6875,Z1939,Z1939⟩,⟨(R u57 Z3022 57),(R Z7719 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4614 u107 107),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1182,(R Z5672 u107 107),Z1182,Z1182⟩,⟨(R u106 Z2171 106),Z7042,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3443⟩,⟨⟨Z512,Z4998,Z512,Z512⟩,⟨(R Z1579 u63 63),Z5858,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,Z7247,Z2459,Z2459⟩,Z3672⟩,⟨⟨(R u7 Z713 7),(R (R Z5157 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z6761,Z1773,Z1773⟩,⟨Z2700,Z7506,Z2700,Z2700⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4396,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),Z5534,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u110 110),Z6894,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7752 u28 28) u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5696,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,Z7102,Z2213,Z2213⟩,Z3510⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z5032,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1634,(R Z6387 u108 108),Z1634,Z1634⟩,⟨(R u57 Z2512 57),(R Z7276 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R Z5181 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z6795,Z1825,Z1825⟩,⟨Z2749,(R Z7530 u28 28),Z2749,Z2749⟩,Z4076⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u86 86),Z5582,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u71 Z2018 71),Z6918,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7812 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4910 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5748,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2313,(R Z7169 u108 108),Z2313,Z2313⟩,Z3575⟩,⟨⟨Z644,(R (R Z5095 u84 84) u91 91),Z644,Z644⟩,⟨(R u1 Z1672 1),Z6718,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7393 u52 52) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z800,(R Z5437 u91 91),Z800,Z800⟩,⟨Z1860,(R Z6819 u28 28),Z1860,Z1860⟩,⟨(R u127 Z2862 127),(R Z7592 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4132 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5479 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6856,Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z7669 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4538,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5632,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z6998 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3384⟩,⟨⟨Z440,Z4973,Z440,Z440⟩,⟨(R Z1499 u125 125),Z5824,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,(R Z7217 u28 28),Z2406,Z2406⟩,Z3635⟩,⟨⟨Z683,(R Z5131 u84 84),Z683,Z683⟩,⟨(R u106 Z1746 106),Z6745,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2635 u52 52),(R Z7470 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5509,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1950 u54 54),(R Z6880 u108 108),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7734 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4630,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R Z5676 u107 107),(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7047,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3451⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5005,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1588 127),Z6047,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2472,(R Z7252 u28 28),Z2472,Z2472⟩,Z3689⟩,⟨⟨(R u7 Z720 7),(R (R Z5161 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,Z6779,Z1794,Z1794⟩,⟨(R (R Z2715 u84 84) u120 120),Z7514,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4406,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5552 u107 107),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z6899 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3182 62),(R (R Z7761 u28 28) u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4686,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5718 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),Z7121,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3528⟩,⟨⟨Z615,Z5040,Z615,Z615⟩,⟨Z1640,(R Z6455 u28 28),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z7284,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u12 Z764 12),(R Z5420 u91 91),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1833,Z6800,Z1833,Z1833⟩,⟨Z2761,(R Z7557 u108 108),Z2761,Z2761⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4486,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1075,Z5592,Z1075,Z1075⟩,⟨(R u71 Z2023 71),(R Z6942 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z7825 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z369 71),(R Z4915 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5792 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2321,Z7188,Z2321,Z2321⟩,Z3593⟩,⟨⟨Z651,(R (R Z5100 u84 84) u91 91),Z651,Z651⟩,⟨(R u65 Z1692 65),Z6724,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2593,(R Z7407 u108 108),Z2593,Z2593⟩,Z3809⟩,⟨⟨(R Z807 u76 76),(R Z5446 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1868 u108 108),Z6830,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2868 127),(R Z7596 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4326 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5484 u91 91),Z859,Z859⟩,⟨Z1922,Z6860,Z1922,Z1922⟩,⟨(R u121 Z2957 121),(R Z7690 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4590 u107 107),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1163 71),Z5645,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z7023 u108 108),Z2083,Z2083⟩,Z3390⟩,⟨⟨(R u106 Z473 106),Z4985,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5833,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2429,Z7227,Z2429,Z2429⟩,Z3645⟩,⟨⟨Z692,(R Z5136 u84 84),Z692,Z692⟩,⟨(R u106 Z1753 106),Z6752,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2660,(R (R Z7484 u52 52) u108 108),Z2660,Z2660⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4370,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5521,Z935,Z935⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7741 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5682,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2196,(R Z7072 u28 28),Z2196,Z2196⟩,Z3456⟩,⟨⟨(R u12 Z550 12),(R Z5021 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1600 u91 91),Z6215,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2480 u64 64),(R Z7256 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3719⟩,⟨⟨(R u71 Z733 71),(R Z5167 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),Z6784,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,(R Z7518 u108 108),Z2719,Z2719⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6905,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3254 127),(R (R Z7765 u28 28) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4702,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5725,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,Z7147,Z2259,Z2259⟩,Z3563⟩,⟨⟨Z625,Z5049,Z625,Z625⟩,⟨Z1649,(R (R Z6555 u28 28) u108 108),Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z7308,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩,⟨⟨(R u12 Z775 12),(R Z5425 u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1844 u52 52),(R Z6804 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2771 u125 125),(R Z7578 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4102⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4494,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1088 22),Z5601,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u56 Z2044 56),(R Z6957 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3333,(R Z7843 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R Z4954 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5798 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7193,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3609⟩,⟨⟨Z663,(R Z5109 u84 84),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6729 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,(R Z7419 u108 108),Z2605,Z2605⟩,Z3827⟩,⟨⟨Z811,(R Z5452 u91 91),Z811,Z811⟩,⟨Z1873,Z6834,Z1873,Z1873⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7614 u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4338 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z877 22),(R Z5490 u91 91),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1926,(R Z6867 u52 52),Z1926,Z1926⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7705,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z291,(R Z4602 u107 107),Z291,Z291⟩,⟨(R u71 Z1171 71),Z5656,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7038,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3430⟩,⟨⟨(R u12 Z496 12),(R Z4993 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1558,Z5843,Z1558,Z1558⟩,⟨(R u127 Z2441 127),(R Z7238 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3653⟩,⟨⟨(R Z702 u110 110),(R Z5142 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1758 106),Z6756,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2664,(R Z7497 u108 108),Z2664,Z2664⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4388 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5526,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1966,Z6890,Z1966,Z1966⟩,⟨Z3106,(R (R Z7746 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5688,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2207,Z7090,Z2207,Z2207⟩,Z3500⟩,⟨⟨(R u12 Z557 12),(R Z5025 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6255 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7267,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3735⟩,⟨⟨(R u71 Z742 71),(R Z5173 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z6790,Z1819,Z1819⟩,⟨(R Z2741 u54 54),(R Z7525 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5570,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6910,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7798,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4716,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5734,Z1358,Z1358⟩,⟨Z2295,(R Z7163 u108 108),Z2295,Z2295⟩,Z3569⟩,⟨⟨Z631,(R (R Z5090 u84 84) u91 91),Z631,Z631⟩,⟨(R Z1657 u128 128),Z6713,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨Z788,(R Z5432 u91 91),Z788,Z788⟩,⟨Z1850,(R Z6814 u108 108),Z1850,Z1850⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z7588 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,Z4108⟩⟩,⟨⟨⟨Z194,Z4507,Z194,Z194⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R Z5620 u107 107),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨Z2057,(R Z6982 u28 28),Z2057,Z2057⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z4959 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,(R Z5805 u107 107),Z1476,Z1476⟩,⟨(R u62 Z2351 62),Z7202,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3614⟩,⟨⟨(R Z673 u30 30),(R (R Z5118 u84 84) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,⟨(R Z2611 u122 122),(R Z7440 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3831⟩,⟨⟨(R u1 Z823 1),(R Z5458 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z6840 u28 28),Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z7627 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4182 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5475 u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R (R Z6846 u28 28) u52 52),Z1903,Z1903⟩,⟨(R u57 Z2944 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4526,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5627,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z6995 u28 28),Z2071,Z2071⟩,Z3375⟩,⟨⟨(R u65 Z430 65),Z4968,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u125 125),Z5819,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2368 62),(R Z7211 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3620⟩,⟨⟨Z679,(R Z5127 u84 84),Z679,Z679⟩,⟨(R u106 Z1740 106),Z6741,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2629,Z7461,Z2629,Z2629⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4350 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5499 u91 91),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1945 u54 54),(R Z6876 u52 52),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z3032 57),(R Z7723 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z298 u86 86),Z4624,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1183 22),(R Z5673 u107 107),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7043 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z519,Z5000,Z519,Z519⟩,⟨Z1581,Z5864,Z1581,Z1581⟩,⟨Z2461,(R Z7248 u28 28),Z2461,Z2461⟩,Z3675⟩,⟨⟨(R u7 Z714 7),(R (R Z5158 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z6762 u52 52),Z1787,Z1787⟩,⟨Z2706,(R Z7508 u108 108),Z2706,Z2706⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4398,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5536,Z971,Z971⟩,⟨(R Z1975 u110 110),Z6896,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4668,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5700,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2215,(R Z7103 u108 108),Z2215,Z2215⟩,Z3512⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5034,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1635,(R Z6395 u52 52),Z1635,Z1635⟩,⟨(R u57 Z2518 57),Z7278,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),(R Z5185 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z6796 u28 28),Z1827,Z1827⟩,⟨Z2755,Z7547,Z2755,Z2755⟩,Z4078⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4481,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u86 86),(R Z5589 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2019 71),Z6919,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R (R Z7813 u52 52) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4912 u84 84) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5789 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2316,(R Z7178 u28 28),Z2316,Z2316⟩,Z3579⟩,⟨⟨Z646,(R (R Z5096 u84 84) u91 91),Z646,Z646⟩,⟨(R u1 Z1675 1),Z6719,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7398,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z804,(R Z5439 u91 91),Z804,Z804⟩,⟨Z1863,Z6824,Z1863,Z1863⟩,⟨Z2863,(R (R Z7593 u28 28) u108 108),Z2863,Z2863⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4318 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5481 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z6857,Z1919,Z1919⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7683 u52 52) u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z247,Z4545,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5634,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R (R Z6999 u28 28) u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3385⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4977,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u126 Z1530 126),Z5826,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2408,Z7220,Z2408,Z2408⟩,Z3641⟩,⟨⟨Z684,(R Z5132 u84 84),Z684,Z684⟩,⟨(R u106 Z1749 106),Z6749,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2644,(R Z7472 u52 52),Z2644,Z2644⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z4355 u91 91),Z35,Z35⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5512 u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1951,Z6882,Z1951,Z1951⟩,⟨(R u121 Z3046 121),(R Z7736 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4631,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z5678 u107 107),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7049 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3452⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5006,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1589 127),Z6175,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2475 u64 64),(R (R Z7253 u28 28) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6780,Z1797,Z1797⟩,⟨(R Z2716 u84 84),Z7515,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4414,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5557 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z6900,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7762 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4688,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5719 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2250,(R Z7124 u108 108),Z2250,Z2250⟩,Z3530⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨Z1643,(R Z6495 u28 28),Z1643,Z1643⟩,⟨(R u121 Z2538 121),(R Z7287 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762⟩,⟨⟨(R u12 Z770 12),(R (R Z5422 u91 91) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1836,Z6801,Z1836,Z1836⟩,⟨(R Z2766 u125 125),(R Z7561 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4090⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4489,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u22 Z1077 22),Z5596,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2030,(R Z6949 u28 28),Z2030,Z2030⟩,⟨Z3325,(R Z7827 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z370 71),(R Z4916 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5794 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z7189,Z2332,Z2332⟩,Z3594⟩,⟨⟨Z652,(R Z5103 u84 84),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,(R Z7409 u52 52),Z2598,Z2598⟩,Z3823⟩,⟨⟨Z808,(R Z5447 u91 91),Z808,Z808⟩,⟨(R Z1869 u108 108),Z6831,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2869 127),(R Z7603 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4328 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5486 u91 91),Z864,Z864⟩,⟨Z1923,Z6864,Z1923,Z1923⟩,⟨(R u121 Z2961 121),(R Z7692 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,(R Z4592 u107 107),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5648,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z7027 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u106 Z484 106),Z4987,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,Z5838,Z1553,Z1553⟩,⟨(R u127 Z2430 127),Z7231,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3647⟩,⟨⟨Z695,(R (R Z5139 u84 84) u107 107),Z695,Z695⟩,⟨(R u106 Z1755 106),Z6753,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,(R Z7491 u28 28),Z2661,Z2661⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5523 u107 107),Z938,Z938⟩,⟨Z1960,Z6887,Z1960,Z1960⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7742 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5683,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2198,(R Z7078 u108 108),Z2198,Z2198⟩,Z3458⟩,⟨⟨(R u12 Z551 12),(R Z5022 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1606,(R Z6219 u108 108),Z1606,Z1606⟩,⟨Z2489,(R Z7261 u108 108),Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u71 Z736 71),(R Z5168 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),Z6785,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z7519,Z2735,Z2735⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4436 u107 107),Z88,Z88⟩,⟨(R u22 Z1025 22),Z5566,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u7 Z1995 7),Z6906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3255 127),(R (R Z7766 u28 28) u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4703,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5726,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2260 12),Z7153,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3564⟩,⟨⟨Z626,Z5052,Z626,Z626⟩,⟨(R Z1654 u128 128),(R (R Z6563 u28 28) u52 52),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2547 121),Z7309,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R u12 Z777 12),(R Z5427 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1845,Z6807,Z1845,Z1845⟩,⟨(R u126 Z2803 126),Z7581,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4103⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4498,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5606,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u56 Z2047 56),(R Z6961 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3335,(R (R Z7844 u52 52) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R Z4955 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5800 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7195,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3610⟩,⟨⟨Z665,(R Z5111 u84 84),Z665,Z665⟩,⟨(R u65 Z1701 65),Z6731,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),(R Z7421 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R (R Z5455 u91 91) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z6835 u108 108),Z1876,Z1876⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7619 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4340 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z879 26),(R Z5492 u91 91),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1928,Z6869,Z1928,Z1928⟩,⟨Z3018,(R Z7708 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u86 86),(R Z4603 u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1172 71),Z5657,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7039,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3433⟩,⟨⟨(R u12 Z499 12),Z4994,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1559,Z5845,Z1559,Z1559⟩,⟨(R u127 Z2443 127),Z7241,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3656⟩,⟨⟨(R Z703 u110 110),(R Z5143 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1761,Z6757,Z1761,Z1761⟩,⟨Z2665,Z7498,Z2665,Z2665⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4390,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z5527,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z6891 u28 28),Z1969,Z1969⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7749 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4655,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z5689,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2209,(R Z7091 u108 108),Z2209,Z2209⟩,Z3501⟩,⟨⟨(R u12 Z559 12),(R Z5027 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6331,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7268 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3737⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z6791 u52 52),Z1820,Z1820⟩,⟨(R Z2743 u54 54),(R (R Z7527 u28 28) u108 108),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4450,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z5573,Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z6911,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7799 u108 108),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4906 u84 84) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5736,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,(R Z7165 u52 52),Z2299,Z2299⟩,Z3570⟩,⟨⟨Z632,(R (R Z5091 u84 84) u91 91),Z632,Z632⟩,⟨(R Z1658 u128 128),Z6714,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2560,(R Z7333 u28 28),Z2560,Z2560⟩,Z3784⟩,⟨⟨Z794,(R (R Z5434 u91 91) u107 107),Z794,Z794⟩,⟨Z1854,Z6815,Z1854,Z1854⟩,⟨Z2825,(R Z7589 u28 28),Z2825,Z2825⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4508,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5621 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6985,Z2058,Z2058⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z4960 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,(R Z5807 u107 107),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z7203,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3615⟩,⟨⟨(R Z675 u30 30),(R Z5119 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨(R Z2612 u122 122),(R Z7446 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3832⟩,⟨⟨(R u1 Z825 1),(R Z5460 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,(R Z6841 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7632 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4184 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R Z5476 u91 91) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z6852 u108 108),Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R (R Z7650 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4528,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5628,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R Z6996 u28 28),Z2074,Z2074⟩,Z3380⟩,⟨⟨(R u65 Z431 65),(R Z4970 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u125 125),Z5821,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,(R Z7213 u52 52),Z2401,Z2401⟩,Z3632⟩,⟨⟨Z680,(R (R Z5129 u84 84) u107 107),Z680,Z680⟩,⟨Z1741,Z6743,Z1741,Z1741⟩,⟨Z2632,(R Z7464 u108 108),Z2632,Z2632⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4351 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5501 u91 91),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1948 u54 54),(R Z6878 u108 108),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z3033 57),Z7724,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4626,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R Z5674 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7044,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3446⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5003 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1582,Z5963,Z1582,Z1582⟩,⟨Z2463,(R Z7250 u28 28),Z2463,Z2463⟩,Z3677⟩,⟨⟨(R u7 Z716 7),(R (R Z5159 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z6768,Z1788,Z1788⟩,⟨(R Z2713 u120 120),(R Z7510 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4402,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5540,Z973,Z973⟩,⟨(R Z1976 u110 110),(R Z6897 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7755 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z334,Z4675,Z334,Z334⟩,⟨(R u57 Z1248 57),Z5703,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z7114 u108 108),Z2247,Z2247⟩,Z3515⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨Z1637,Z6407,Z1637,Z1637⟩,⟨(R u57 Z2524 57),(R Z7279 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3758⟩,⟨⟨Z758,(R Z5188 u84 84),Z758,Z758⟩,⟨Z1829,Z6798,Z1829,Z1829⟩,⟨Z2757,(R Z7548 u108 108),Z2757,Z2757⟩,Z4080⟩⟩,⟨⟨⟨Z141,Z4483,Z141,Z141⟩,⟨(R Z1073 u86 86),Z5590,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u71 Z2021 71),(R Z6922 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7823 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),(R Z4913 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5790 u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2318,Z7182,Z2318,Z2318⟩,Z3589⟩,⟨⟨Z647,(R (R Z5097 u84 84) u91 91),Z647,Z647⟩,⟨(R u1 Z1678 1),Z6720,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2589,Z7400,Z2589,Z2589⟩,Z3806⟩,⟨⟨(R Z805 u76 76),(R Z5443 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1865 u108 108),(R Z6825 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2865 127),(R Z7594 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5482 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z6858,Z1920,Z1920⟩,⟨(R u121 Z2955 121),(R Z7688 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u22 Z263 22),Z4546,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u71 Z1158 71),Z5636,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z7012 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3386⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4979,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u126 Z1536 126),Z5828,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,(R Z7223 u108 108),Z2412,Z2412⟩,Z3642⟩,⟨⟨Z689,(R Z5133 u84 84),Z689,Z689⟩,⟨Z1750,Z6750,Z1750,Z1750⟩,⟨Z2645,(R Z7479 u108 108),Z2645,Z2645⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5513,Z917,Z917⟩,⟨Z1953,Z6884,Z1953,Z1953⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7737 u28 28) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4634,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),Z5680,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2191,Z7052,Z2191,Z2191⟩,Z3454⟩,⟨⟨(R u12 Z547 12),Z5008,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u127 Z1594 127),(R Z6195 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2477 u64 64),(R Z7254 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R Z5165 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),Z6782,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7516,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5560,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z6901,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4695,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5720 u107 107),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u12 Z2251 12),(R (R Z7133 u28 28) u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3531⟩,⟨⟨Z620,Z5043,Z620,Z620⟩,⟨Z1644,(R Z6527 u52 52),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R (R Z7288 u52 52) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u12 Z771 12),(R Z5423 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1839 u52 52),(R Z6802 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2767 u125 125),(R (R Z7562 u52 52) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4092⟩⟩,⟨⟨⟨Z164,Z4490,Z164,Z164⟩,⟨(R u22 Z1079 22),(R Z5599 u107 107),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u56 Z2038 56),Z6954,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3326,(R (R Z7828 u52 52) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z4917 u84 84),Z387,Z387⟩,⟨Z1447,(R Z5796 u107 107),Z1447,Z1447⟩,⟨Z2334,Z7191,Z2334,Z2334⟩,Z3595⟩,⟨⟨Z653,(R (R Z5106 u84 84) u107 107),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6726,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z7412,Z2599,Z2599⟩,Z3825⟩,⟨⟨(R Z809 u76 76),(R Z5448 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1870 u108 108),Z6832,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2874 u120 120),(R Z7608 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4334 u91 91) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u22 Z869 22) 26),(R Z5488 u91 91),(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1924,(R Z6865 u108 108),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,(R Z4594 u107 107),Z284,Z284⟩,⟨(R u71 Z1167 71),(R Z5654 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R Z7032 u52 52) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3425⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4989,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,Z5839,Z1554,Z1554⟩,⟨(R u127 Z2435 127),Z7233,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩,⟨⟨(R Z700 u110 110),(R Z5140 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 Z1756 106),(R Z6754 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2662,Z7494,Z2662,Z2662⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z5524,Z940,Z940⟩,⟨Z1962,Z6888,Z1962,Z1962⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7743 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5685,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2200,Z7082,Z2200,Z2200⟩,Z3469⟩,⟨⟨(R u12 Z553 12),(R Z5023 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1614,(R Z6227 u52 52),Z1614,Z1614⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7265,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3724⟩,⟨⟨(R u71 Z739 71),(R Z5170 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),Z6786,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z7520 u52 52),Z2738,Z2738⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4438,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1028 22),Z5567,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R u7 Z1996 7),(R Z6907 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3256 127),(R (R Z7768 u28 28) u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4704,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5730,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),(R Z7154 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3566⟩,⟨⟨Z628,(R (R Z5088 u84 84) u91 91),Z628,Z628⟩,⟨(R Z1655 u128 128),(R Z6595 u52 52),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2548 121),(R Z7310 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨Z782,(R Z5429 u91 91),Z782,Z782⟩,⟨Z1847,(R Z6808 u28 28),Z1847,Z1847⟩,⟨(R u126 Z2806 126),(R Z7584 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4505,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z5618 u107 107),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u56 Z2050 56),(R Z6969 u52 52),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3337,(R Z7848 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4957 u91 91) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R Z5802 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7197,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3611⟩,⟨⟨Z667,(R Z5113 u84 84),Z667,Z667⟩,⟨(R u65 Z1703 65),Z6733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R Z7434 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R Z5456 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z6837 u52 52),Z1879,Z1879⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7623 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4342 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 (R u22 Z881 22) 26),(R Z5494 u91 91),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1931,(R Z6870 u108 108),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R Z4604 u107 107),Z295,Z295⟩,⟨(R u71 Z1174 71),Z5659,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z7040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3437⟩,⟨⟨(R u12 Z500 12),Z4995,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1576 u63 63),Z5848,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2449 u107 107),(R Z7244 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3661⟩,⟨⟨(R Z704 u110 110),(R Z5144 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1768,Z6759,Z1768,Z1768⟩,⟨Z2694,(R Z7499 u52 52),Z2694,Z2694⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5528,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1971 u110 110),Z6892,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7750 u28 28) u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4658,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5691,Z1235,Z1235⟩,⟨Z2210,Z7096,Z2210,Z2210⟩,Z3505⟩,⟨⟨(R u12 Z561 12),Z5029,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6335 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7273,Z2507,Z2507⟩,Z3738⟩,⟨⟨(R u71 Z746 71),(R Z5178 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6793,Z1822,Z1822⟩,⟨(R Z2744 u54 54),(R Z7528 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4066⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4451,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,Z5575,Z1064,Z1064⟩,⟨(R u71 Z2013 71),Z6912,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7800,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4907 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5741,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,(R Z7167 u108 108),Z2304,Z2304⟩,Z3572⟩,⟨⟨Z635,(R (R (R Z5093 u84 84) u91 91) u107 107),Z635,Z635⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7337,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z798,(R Z5435 u91 91),Z798,Z798⟩,⟨Z1856,(R Z6816 u52 52),Z1856,Z1856⟩,⟨(R u56 Z2826 56),(R Z7590 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5623 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z6988 u108 108),Z2061,Z2061⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z4962 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5809 u107 107),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z7204,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3616⟩,⟨⟨(R Z676 u30 30),(R Z5121 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1724,Z6737,Z1724,Z1724⟩,⟨Z2613,(R (R Z7449 u28 28) u108 108),Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u1 Z827 1),(R Z5462 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1899,(R Z6843 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z7637,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4314 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5477 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6853,Z1911,Z1911⟩,⟨(R u57 Z2946 57),(R Z7663 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4535,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5630,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R (R Z6997 u28 28) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3382⟩,⟨⟨Z436,Z4971,Z436,Z436⟩,⟨(R Z1498 u125 125),Z5823,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2402,Z7216,Z2402,Z2402⟩,Z3633⟩,⟨⟨Z681,(R Z5130 u84 84),Z681,Z681⟩,⟨(R u106 Z1743 106),(R Z6744 u108 108),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2634 u52 52),Z7465,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4353 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5504 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1949 u54 54),(R (R Z6879 u52 52) u108 108),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z3034 57),(R Z7727 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4628,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u22 Z1193 22),(R Z5675 u107 107),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7046,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3447⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5004,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u127 Z1583 127),(R Z6015 u108 108),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2469,(R Z7251 u28 28),Z2469,Z2469⟩,Z3679⟩,⟨⟨(R u7 Z719 7),(R (R Z5160 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R Z6775 u108 108),Z1790,Z1790⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z5551 u107 107),Z976,Z976⟩,⟨(R u7 Z1981 7),Z6898,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7759 u28 28) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4678,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5717 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z7118 u28 28),Z2248,Z2248⟩,Z3522⟩,⟨⟨Z609,Z5038,Z609,Z609⟩,⟨Z1638,(R Z6443 u52 52),Z1638,Z1638⟩,⟨Z2530,(R Z7283 u108 108),Z2530,Z2530⟩,Z3759⟩,⟨⟨(R u12 Z759 12),(R Z5419 u91 91),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1831,Z6799,Z1831,Z1831⟩,⟨Z2758,(R Z7550 u52 52),Z2758,Z2758⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4484,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1074 u86 86),Z5591,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2022 71),Z6923,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7824,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),(R Z4914 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5791 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2320,(R Z7184 u108 108),Z2320,Z2320⟩,Z3591⟩,⟨⟨Z649,(R (R Z5098 u84 84) u91 91),Z649,Z649⟩,⟨(R u65 Z1689 65),Z6723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R Z7401 u28 28),Z2590,Z2590⟩,Z3808⟩,⟨⟨(R Z806 u76 76),(R (R Z5445 u91 91) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1866 u108 108),(R Z6829 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2866 127),(R (R Z7595 u28 28) u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4324 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5483 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,(R Z6859 u108 108),Z1921,Z1921⟩,⟨(R u121 Z2956 121),(R Z7689 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u22 Z266 22),Z4548,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u71 Z1161 71),Z5641,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z7018 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3388⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4982 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u126 Z1542 126),Z5830,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2423,Z7224,Z2423,Z2423⟩,Z3644⟩,⟨⟨Z690,(R Z5134 u84 84),Z690,Z690⟩,⟨(R u106 Z1752 106),Z6751,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2646,(R Z7483 u108 108),Z2646,Z2646⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4362 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5519,Z926,Z926⟩,⟨Z1956,Z6885,Z1956,Z1956⟩,⟨Z3071,(R (R Z7739 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4636,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),Z5681,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,Z7055,Z2194,Z2194⟩,Z3455⟩,⟨⟨(R u12 Z548 12),Z5010,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u127 Z1595 127),Z6199,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2479 u64 64),(R (R Z7255 u28 28) u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨(R u7 Z725 7),(R Z5166 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z6783 u28 28),Z1814,Z1814⟩,⟨(R (R Z2718 u84 84) u120 120),Z7517,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5562,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6903,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4701,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5723 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2252 12),(R (R Z7135 u28 28) u52 52),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3534⟩,⟨⟨Z621,Z5045,Z621,Z621⟩,⟨Z1646,(R Z6551 u28 28),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z7289 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3767⟩,⟨⟨Z774,(R Z5424 u91 91),Z774,Z774⟩,⟨(R Z1843 u52 52),Z6803,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2770 u125 125),(R Z7568 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4491,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1082 22),Z5600,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u56 Z2042 56),(R Z6955 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,(R (R Z7838 u52 52) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4919 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5797 u107 107),Z1461,Z1461⟩,⟨Z2336,(R Z7192 u28 28),Z2336,Z2336⟩,Z3596⟩,⟨⟨Z654,(R Z5108 u84 84),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z6727 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z7413 u28 28),Z2602,Z2602⟩,Z3826⟩,⟨⟨(R Z810 u76 76),(R Z5450 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z6833,Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z7613,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4336 u91 91) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u22 Z875 22) 26),(R Z5489 u91 91),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1925,Z6866,Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4598 u107 107),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5655,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7037,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3427⟩,⟨⟨Z493,Z4991,Z493,Z493⟩,⟨Z1555,Z5841,Z1555,Z1555⟩,⟨(R u127 Z2437 127),(R Z7234 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩,⟨⟨(R Z701 u110 110),(R Z5141 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1757,Z6755,Z1757,Z1757⟩,⟨Z2663,Z7495,Z2663,Z2663⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4386 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5525,Z943,Z943⟩,⟨Z1963,Z6889,Z1963,Z1963⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7744 u28 28) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4652,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z5687,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2204,Z7084,Z2204,Z2204⟩,Z3498⟩,⟨⟨(R u12 Z555 12),(R Z5024 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6231,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7266,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3733⟩,⟨⟨(R u71 Z740 71),(R Z5172 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z6789 u108 108),Z1818,Z1818⟩,⟨(R Z2740 u54 54),(R Z7524 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4442,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1032 22),Z5568,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u71 Z2007 71),Z6909,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z3257 127),(R Z7778 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4714,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,Z5732,Z1353,Z1353⟩,⟨(R u12 Z2262 12),(R Z7159 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3568⟩,⟨⟨Z629,(R (R Z5089 u84 84) u91 91),Z629,Z629⟩,⟨(R Z1656 u128 128),(R (R Z6695 u52 52) u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2550 121),(R Z7318 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩,⟨⟨Z787,(R Z5431 u91 91),Z787,Z787⟩,⟨Z1848,Z6811,Z1848,Z1848⟩,⟨(R u126 Z2815 126),(R Z7586 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4106⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4506,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5619 u107 107),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨Z2052,(R Z6978 u108 108),Z2052,Z2052⟩,⟨Z3339,(R (R Z7849 u52 52) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R Z4958 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5803 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7198 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z670,(R Z5115 u84 84),Z670,Z670⟩,⟨(R u65 Z1704 65),Z6734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u122 122),Z7437,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3830⟩,⟨⟨(R u1 Z821 1),(R Z5457 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1885,Z6838,Z1885,Z1885⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7625 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4344 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 (R u22 Z882 22) 26),(R Z5495 u91 91),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1937,(R Z6874 u108 108),Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z7714 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4606 u107 107),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1175 71),Z5661,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z7041,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨(R u12 Z503 12),Z4996,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1577 u63 63),Z5855,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2454,Z7245,Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R Z5146 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z6760 u108 108),Z1770,Z1770⟩,⟨Z2695,(R Z7502 u28 28),Z2695,Z2695⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4394,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5530,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1972 u110 110),Z6893,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7751 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4660,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5694,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,(R Z7097 u28 28),Z2212,Z2212⟩,Z3509⟩,⟨⟨(R u12 Z564 12),Z5030,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1633,(R Z6363 u28 28),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z7274 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u71 Z748 71),(R Z5179 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6794,Z1823,Z1823⟩,⟨Z2748,(R (R Z7529 u28 28) u52 52),Z2748,Z2748⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4462,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,Z5579,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R Z6913 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7808 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4909 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5745,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R (R Z7168 u52 52) u108 108),Z2310,Z2310⟩,Z3574⟩,⟨⟨Z641,(R (R Z5094 u84 84) u91 91),Z641,Z641⟩,⟨(R u1 Z1666 1),Z6717,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7358 u28 28) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z799,(R Z5436 u91 91),Z799,Z799⟩,⟨Z1857,Z6818,Z1857,Z1857⟩,⟨(R Z2851 u63 63),(R Z7591 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4522,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5625,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z6990 u52 52),Z2067,Z2067⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R Z4964 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z5812 u107 107),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R Z7205 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3617⟩,⟨⟨(R Z677 u30 30),(R Z5123 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1734 u42 42),(R Z6738 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2625,(R (R Z7451 u28 28) u52 52),Z2625,Z2625⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R (R Z5473 u91 91) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,(R (R Z6844 u28 28) u108 108),Z1900,Z1900⟩,⟨(R u57 Z2942 57),(R Z7639 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29687 ok29687)
