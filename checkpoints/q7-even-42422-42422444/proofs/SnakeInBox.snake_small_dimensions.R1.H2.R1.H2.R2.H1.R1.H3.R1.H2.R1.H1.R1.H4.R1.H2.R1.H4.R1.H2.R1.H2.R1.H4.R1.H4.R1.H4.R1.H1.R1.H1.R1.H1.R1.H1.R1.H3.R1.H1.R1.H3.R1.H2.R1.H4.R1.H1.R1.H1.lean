import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s41330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 6125012668180596998164) (lf 57349)) (node (lf 12013838499) (lf 125353654517846) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 15435907174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 1130493675819008012) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9740205138888510980100) (lf 3260783) (lf 7969786163542802956324) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 100061329932312) (lf 103915728511141) (lf 103915728511141)) (node (lf 5033730061) (lf 8486367065097252634678) (lf 5033730061) (lf 5033730061)) (node (lf 974931) (lf 1130534359360454692) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 819740903416971292) (lf 7674737355146901635140) (lf 1450129)) (node (lf 65425170161687) (lf 774704901707366428) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 126450951569466) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 134703328591940) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 94567328989228) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144030826654) (lf 126455380754476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451359) (lf 1117009263874195540) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277077) (lf 7969885227341442498568) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335429) (lf 3375437) (lf 7453367392674450538516) (lf 1335429)) (node (lf 125905692565637) (lf 136348770959450) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 94565114003500) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801099) (lf 1130494775867523092) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 3539321) (lf 7305766428382346068006) (lf 1663115)) (node (lf 3154468903) (lf 105558888153112) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 954863183674900534) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 138001058709546) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1144000075715018763) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 135801968320663) (lf 954848888547131420) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 9371900858127027437632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 134704133898320) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873654468620) (lf 116553870163979) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575601) (lf 13422362682) (lf 12953575601) (lf 12953575601)) (node (lf 1810641) (lf 139646433181782) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 855785094336987158) (lf 2483101701)) (node (lf 1035927981061849222) (lf 819740897712504856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 8412670155297269645356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941733) (lf 138001058545686) (lf 1941733) (lf 1941733))) (node (node (lf 647199) (lf 116557292929035) (lf 101166881767472) (lf 647199)) (node (lf 8781505959783715651750) (lf 116555346771992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513254010252492816) (lf 9372062982216054931510) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 138000521297968) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 13422362631) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 900805694495195164) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 954873077937373256) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 7674512142180183867400) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 139647037456442) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1144039658134257764) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 7969669056758351577100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 972859989864153110) (lf 13221798021)) (node (lf 1417261) (lf 704536) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9371981911925203976236) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1130511268944838682) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695919) (lf 116553869885451) (lf 972885284000301124) (lf 1695919)) (node (lf 483379) (lf 1117019159478976536) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 116554004594746) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 134706147819630) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86871553228934) (lf 16644104312) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956063) (lf 85769021243420) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584816600607743361050) (lf 1117002666804461640) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 1302685) (lf 109960491778120) (lf 1302685) (lf 1302685)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 65427989127207) (lf 1103490769484300296) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 7231862348601457147924) (lf 548869)) (node (lf 15235080355) (lf 7114244107) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 17046683754) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 134702523580428) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 900799099506311300) (lf 3482023) (lf 1071957877390688292) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1116992771199516696) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802479684) (lf 7822320307239519846454) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1007667) (lf 138001058676774) (lf 1007667) (lf 1007667))) (node (node (lf 1543675923) (lf 864776899690758172) (lf 7674755369545411149892) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8412490002516081475612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406084) (lf 7822320312737077985344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 1130517868967493702) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 100064618299446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371810785588483047582) (lf 12214288438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357382309134366) (lf 116555346821204) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277079) (lf 7674755336560062316552) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3178833) (lf 7969885233938512265236) (lf 1335431)) (node (lf 125355399856260) (lf 139647305891930) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 8412580083304722071596) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 138001058529300) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293082253) (lf 3391869) (lf 891803992664358950) (lf 95118293082253)) (node (lf 7449468967) (lf 1144019866924613656) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1035927976699150390) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 1130514568553513002) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 11543085067) (lf 999907975907491910) (lf 1220629)) (node (lf 9076626847213796245654) (lf 85769020981276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1144019866924793920) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 134704670769240) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537361549) (lf 6040272907) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 15301640250) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 126450951569494) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7010429357724455305228) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 972878684648833046) (lf 2483200005)) (node (lf 58827831877675) (lf 85767678558232) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013063) (lf 94564040491052) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826438324327) (lf 1130514567211335702) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 85763786211339) (lf 891809490222497840) (lf 1187975)) (node (lf 1369129474381430828) (lf 125351037157400) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712329) (lf 1026926274868150330) (lf 1712329) (lf 1712329)) (node (lf 7986798679) (lf 134703329247300) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702747780) (lf 14227767307) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 8412670146501176623132) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52233044189259) (lf 954873079279550536) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293443) (lf 828744803935240200) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 105562445135936) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 13422510152) (lf 15235375299) (lf 15235375299)) (node (lf 13134568224772871192612) (lf 1130484879457419272) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522861) (lf 7453178237092054122508) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3457383) (lf 7453223280784909303834) (lf 188423)) (node (lf 24741897609229) (lf 868376) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 900819985864540214) (lf 58829979639883) (lf 58829979639883)) (node (lf 1144045712428351662) (lf 1130525562596212762) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 6039994379) (lf 999907981276201030) (lf 3288473613)) (node (lf 12282388643) (lf 100066027552796) (lf 12282388643) (lf 12282388643)) (node (lf 51132995625029) (lf 116555346772026) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708437720) (lf 1130514569895690302) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13745439023113) (lf 17046790270) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 9150611967044938924060) (lf 69823216672815) (lf 69823216672815)) (node (lf 761947) (lf 9150611991234194735176) (lf 761947) (lf 761947)) (node (lf 3195149) (lf 936849886690279432) (lf 3195149) (lf 3195149))) (node (node (lf 1581213) (lf 116557292945492) (lf 1581213) (lf 1581213)) (node (lf 954873085387358340) (lf 868438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 65428391780391) (lf 1130517864806744072) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359035) (lf 7453367388276404027404) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 882806691967041556) (lf 548875)) (node (lf 1351717) (lf 139646433148939) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 819749695953223724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 1130514566540247052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 3539315) (lf 828755801064947750) (lf 1138699)) (node (lf 8707709976289488486540) (lf 116553870163992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8486403093894271664182) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 1130514568285077542) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3422773267) (lf 954848892238331932) (lf 8191291225207982391364) (lf 3422773267)) (node (lf 105015777091751) (lf 7084369465202851627036) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 8486403099391829803072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 138001997692998) (lf 1941725) (lf 1941725))) (node (node (lf 86871888846986) (lf 100064886997046) (lf 86871888846986) (lf 86871888846986)) (node (lf 175926223028272) (lf 12214517814) (lf 175926223028272) (lf 175926223028272)) (node (lf 139652943691934) (lf 9371972926716181774420) (lf 139652943691934) (lf 139652943691934)) (node (lf 3490073) (lf 8191291192222633558024) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3375445) (lf 936830093333495828) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1117019160754192486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 900814489246040108) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176132714901618730) (lf 1130517865612050452) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 774698310208405636) (lf 3506557) (lf 101166479114282) (lf 774698310208405636)) (node (lf 12819243183) (lf 1026930672914726936) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1026920777310224438) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 138000118644778) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893637) (lf 12214951990) (lf 972891875701358672) (lf 1677893637)) (node (lf 12886417590) (lf 864776896133988380) (lf 12886417590) (lf 12886417590)) (node (lf 66526426882121) (lf 1116998268757950528) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443678942) (lf 138004682096744) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 103914386186381) (lf 126452897726522) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570601027) (lf 17046683706) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1035953265466703962) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 7674512144379207122956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 855766399552307222) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1116978477548142616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 1026915279752085548) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 1130534358420930582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 94560952975371) (lf 909831590682116158) (lf 1302667)) (node (lf 12953460911) (lf 139646433148952) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 954873077803057210) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 134704134553680) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836387863) (lf 1138778) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 9371900838335818137628) (lf 12684992669) (lf 12684992669)) (node (lf 51133398212635) (lf 1026930672914841672) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 675614717875765256) (lf 3416479) (lf 3416479))) (node (node (lf 1826975) (lf 105562445267008) (lf 1826975) (lf 1826975)) (node (lf 6778593349) (lf 136352864600136) (lf 6778593349) (lf 6778593349)) (node (lf 1099004218327990436) (lf 1130494775062216712) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260721) (lf 7969732107153134878732) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3359083) (lf 7969885237237047148570) (lf 1237127)) (node (lf 11068532857727317475340) (lf 954857684640038936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13826089098) (lf 1035927976698921014) (lf 13826089098) (lf 13826089098)) (node (lf 15906513073) (lf 1130496975964553252) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219409) (lf 126452897726488) (lf 972891881070067792) (lf 5436219409)) (node (lf 169328146415636) (lf 116558702215196) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972254741) (lf 139646433148986) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 138001460822078) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262868) (lf 864785690750451723) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 96114251522628260181950494) (lf 100067101294636) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761885) (lf 9371981927318366765128) (lf 761885) (lf 761885)) (node (lf 3326221) (lf 7305766411889671651336) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 1026937269984591883) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404100) (lf 15435874394) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563847118798886) (lf 134699302060040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 999900282278887444) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 126453166162010) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 900814488306401324) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004680) (lf 1130534357749841932) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 614411) (lf 3424633) (lf 909828290939273254) (lf 614411)) (node (lf 3288719403) (lf 7114014744) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 954863182332723254) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 137999850209318) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 85771235835932) (lf 999906876395864132) (lf 12013707411)) (node (lf 135802102669463) (lf 8412535038512355262492) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470535) (lf 954868679890862144) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 1130525565817438282) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 1144014369970962486) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 12214681654) (lf 106115691421873) (lf 106115691421873)) (node (lf 1827033) (lf 1144030862041235540) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 999873891047030792) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 136348770959466) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 900814490588217388) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 1130494776001740822) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 3408255) (lf 891806191687614506) (lf 385041)) (node (lf 16040452267) (lf 116554004594712) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 9371972910223507357750) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130512369932877872) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 12885426183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 7822320292945868685340) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 9150620994035402981440) (lf 48933972287513) (lf 48933972287513)) (node (lf 9408965512754617893054) (lf 5534689829625983565832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684861581) (lf 9329000506) (lf 12684861581) (lf 12684861581)) (node (lf 13356277955) (lf 12885639232) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1144040757645852762) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 891795196571336726) (lf 11074117765)) (node (lf 783720904639398026) (lf 475160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7969930299079227113608) (lf 1026915280154820652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110621361574202983892762670) (lf 1130500273828397082) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 9328607256) (lf 104465953521726) (lf 1433735)) (node (lf 12953460881) (lf 139646433181720) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 1035937872303685690) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 134705074077790) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 15435874315) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 85769021210652) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 1144024264971305032) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 693629116385280008) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 109960491614280) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 125358553464916) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273482279) (lf 138001058430984) (lf 57731273482279) (lf 57731273482279)) (node (lf 3391797) (lf 7969786150348663422988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852209157) (lf 3506539) (lf 828753601907441700) (lf 40133852209157)) (node (lf 97318390292621) (lf 100059450884120) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241787979) (lf 7379562420672666271798) (lf 6241787979) (lf 6241787979)) (node (lf 15973613744) (lf 1130507971080994852) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940557) (lf 136348770959384) (lf 7453367415764194721854) (lf 14026940557)) (node (lf 34638307680279) (lf 126454307012636) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544182333624451366932) (lf 136347495645242) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007675) (lf 1130514570298343492) (lf 1007675) (lf 1007675))) (node (node (lf 50029725442067) (lf 94564040146955) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117039) (lf 116559775957036) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 116554273046612) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7969876220142187741192) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 1144030862645379156) (lf 3422904355) (lf 3422904355)) (node (lf 56630687883331) (lf 126459138850916) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 666609718919331852) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277119) (lf 5682272796012252938260) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 6272631656766815633428) (lf 90117)) (node (lf 15235063971) (lf 126452897726550) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 136354877866086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1130494775330652172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9740205143286557491204) (lf 3285391) (lf 855785095276511268) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 100061598367768) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241787973) (lf 864791191127326774) (lf 6241787973) (lf 6241787973)) (node (lf 974899) (lf 1130496976098770982) (lf 974899) (lf 974899))) (node (node (lf 1712273) (lf 85765799510027) (lf 7969885260326791331908) (lf 1712273)) (node (lf 65424633159703) (lf 7379472334386467536924) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 1144040757645852730) (lf 121510599237829) (lf 121510599237829)) (node (lf 208915397443676) (lf 1130534361507938372) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287656622) (lf 11543593004) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364418639) (lf 1144030862041071700) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 8191246156226359771144) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3391821) (lf 7674728321559367811092) (lf 1597573)) (node (lf 94569074278532) (lf 139646433181703) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 1144008871808286764) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801067) (lf 1130496974890811412) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155085) (lf 3187075) (lf 855775195645329446) (lf 1155085)) (node (lf 4228243499) (lf 105559156588568) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 9150539923744552026166) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1144000076588236828) (lf 936857581124190278) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 85767678803996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 1026926274868330560) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529118) (lf 138002668781648) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164980977407000588) (lf 5771837451) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 14227767354) (lf 106115557171377) (lf 106115557171377)) (node (lf 1777873) (lf 1035953265466703958) (lf 1777873) (lf 1777873)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 891813891356016662) (lf 4630585349)) (node (lf 1035927981531652230) (lf 864776894657298456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 8486457131592242069548) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941677) (lf 1130507970141470742) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 9060401163) (lf 1071957878195994672) (lf 647215)) (node (lf 1450033) (lf 1117009263874179096) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 900825483422728250) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 1130534360165761072) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558702747794) (lf 13422878792) (lf 116558702747794) (lf 116558702747794)) (node (lf 32439015923739) (lf 9150485866255372320796) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 954873078205808712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 7969660047360073564168) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 139647305891898) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 139650862661696) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206660) (lf 9372063008604333998182) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440941) (lf 6051225687487578062860) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 8781623039076013375510) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 737304) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107553867) (lf 1116987273641803820) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 1130512368456482842) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574581133446) (lf 116557561364504) (lf 909835988728627270) (lf 7600842271574581133446)) (node (lf 417827) (lf 139646433312792) (lf 417827) (lf 417827)) (node (lf 116562394103954) (lf 116554273030202) (lf 116562394103954) (lf 116562394103954)) (node (lf 206716307161176) (lf 138004682702958) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100065692762246) (lf 16643981323) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576148527) (lf 1116978477548650524) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825607806998102042) (lf 1144024264971337800) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 7305703361494888349704) (lf 3293449) (lf 3293449))) (node (node (lf 1581215) (lf 1117002667811340360) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 737366) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 1130512367248523272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 972878683977744396) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286727) (lf 3162439) (lf 7969732111551181389844) (lf 286727)) (node (lf 12013887651) (lf 136348502523990) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 139654620758136) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 138001058463756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900799099506311300) (lf 3359091) (lf 855774096133701668) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 1144014369366392856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285802479628) (lf 900819986804178998) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 900805696709787676) (lf 7969903274725300846660) (lf 1812111379)) (node (lf 105015777091763) (lf 774704904928591900) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 900825484362317888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 1103500669249847366) (lf 2007277) (lf 2007277))) (node (node (lf 87421711769747) (lf 100064886734902) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019320927797406) (lf 105565330604086) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658223678075989245982) (lf 1117009263874228308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 7969903241739952013320) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3244369) (lf 8191246162823429537812) (lf 1597575)) (node (lf 1026915284114751620) (lf 125351439925259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 8486367059599694495788) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 1130507970007253012) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293049477) (lf 3416479) (lf 7969786166841337839658) (lf 95118293049477)) (node (lf 7449600047) (lf 954873077803057176) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 100062672371766) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1130517867088445482) (lf 1859795) (lf 1859795))) (node (node (lf 1946329107) (lf 11543863340) (lf 1071965570348154950) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 1116978477548388380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1026926274868363328) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 1130534362850115672) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861595) (lf 9328869434) (lf 12684861595) (lf 12684861595)) (node (lf 869299194305118384) (lf 15435874362) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181475939) (lf 1117019159478976598) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7231790286609372577804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 999900282413105174) (lf 4630683653)) (node (lf 58827831894059) (lf 1026906483658555416) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 1026915279752052780) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833871) (lf 1130517865746268182) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302673) (lf 85771235328024) (lf 972874283515314224) (lf 1302673)) (node (lf 1369121227842879504) (lf 126450683002904) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027399313) (lf 105560230330426) (lf 14027399313) (lf 14027399313)) (node (lf 7986798647) (lf 134703463465030) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 14228217940) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 8486457122796149047324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189211) (lf 9150539933640156676168) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 1302683) (lf 1026926274868150283) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 125357748158536) (lf 1613893) (lf 1613893)) (node (lf 13134568226422339960868) (lf 1130485978969063432) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3178801) (lf 6272631652368769122316) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3228009) (lf 972878684917268506) (lf 319495)) (node (lf 26941055082509) (lf 16643981336) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 100061329965110) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040960209) (lf 137999044902938) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957261) (lf 9328869400) (lf 108864000032838) (lf 5435957261)) (node (lf 12282388627) (lf 10469457948) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 6040502330) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905708437688) (lf 1130517868430622782) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945346069) (lf 94561892663303) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 9371972895929856196636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869853) (lf 9371972920119112007752) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301))) (node (node (lf 1581201) (lf 116554004594699) (lf 1581201) (lf 1581201)) (node (lf 1026930679425286276) (lf 16643981398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 1103500665089097736) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 7969876222341210996748) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 891813891221798932) (lf 286739)) (node (lf 3020202019) (lf 125351037190155) (lf 3020202019) (lf 3020202019)) (node (lf 1035941177416278150) (lf 819749696221659180) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 1130517865075179532) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 3252619) (lf 7453250308979743342630) (lf 106507)) (node (lf 8707709974640019669132) (lf 5771837464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 900819988146356278) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 1130517866820010022) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 85767678558219) (lf 936856481612562500) (lf 5570256915)) (node (lf 105015777091735) (lf 7379517370382741323804) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 900825485704495168) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 1130534361642156102) (lf 1941693) (lf 1941693))) (node (node (lf 85772310036618) (lf 1026920777309929483) (lf 85772310036618) (lf 85772310036618)) (node (lf 21475369022) (lf 12214550582) (lf 21475369022) (lf 21475369022)) (node (lf 14967087313) (lf 1035944469642133588) (lf 14967087313) (lf 14967087313)) (node (lf 3195163) (lf 936823496263729160) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3391829) (lf 972858890352525332) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1144040758250029158) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 900814489514475564) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1130525562193559572) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523466) (lf 3539325) (lf 7453340383171314171946) (lf 774704907479523466)) (node (lf 16040468655) (lf 109958276907032) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1035927976699183158) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1130534359763107882) (lf 2040053) (lf 2040053))) (node (node (lf 5704458261) (lf 475143) (lf 999913473465630800) (lf 5704458261)) (node (lf 136352328261814) (lf 8412580074508629049372) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 1144019866924826688) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555360443678910) (lf 5460866824533992112136) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10537312397) (lf 126453166161978) (lf 10537312397) (lf 10537312397)) (node (lf 5033746499) (lf 109964048269376) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 125351439925338) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 7969660049559096819724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 7969876227838769135638) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 1144000075715018776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 1035922479141044268) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 1130493676758532122) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 94567328481304) (lf 936853188446388286) (lf 1433739)) (node (lf 106114751766673) (lf 125351037190168) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 109956934729786) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 138002669437008) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 15301640203) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565801250972) (lf 85767947468828) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909905995) (lf 1035937872303800392) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 7231817306008113594376) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 954873081225707592) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 139651399532616) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1130496974085505032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3391851) (lf 936833391868379162) (lf 1368199)) (node (lf 11068532859376786243596) (lf 94563771711512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13624688778) (lf 100062672142390) (lf 13624688778) (lf 13624688778)) (node (lf 15973843152) (lf 1130500274499485732) (lf 15973843152) (lf 15973843152))) (node (node (lf 9731940489) (lf 7113736203) (lf 114361558171728) (lf 9731940489)) (node (lf 20669825044) (lf 10469687324) (lf 20669825044) (lf 20669825044)) (node (lf 51132995510293) (lf 125351037190202) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040507) (lf 1130534361105285182) (lf 1040507) (lf 1040507))) (node (node (lf 1261056275853246472) (lf 864785695783780396) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691372719) (lf 11543199788) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 1117002666804592712) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 7305793433487435923464) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 1035944471588290644) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 868442) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 137997836943368) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522875) (lf 909804097522712588) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 101165002719252) (lf 1106053)) (node (lf 6778298373) (lf 7114276875) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964805) (lf 94564040261676) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084363) (lf 675621316220600340) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155211) (lf 3449251) (lf 972878685722574886) (lf 1155211)) (node (lf 3288719399) (lf 139646432919576) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 954863182601158710) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130534359494672422) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1026906483658555403) (lf 7969903275824812474438) (lf 14161191059)) (node (lf 105015642841255) (lf 8486322014807327686684) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 8412670166292385923136) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975227999) (lf 138002266128458) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 51129237069837) (lf 105562444922938) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575613) (lf 136351656640566) (lf 12953575613) (lf 12953575613)) (node (lf 1827025) (lf 125351037190230) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 5534689831825006821388) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7010510428015306260502) (lf 1089541)) (node (lf 127005875364007) (lf 1144050653854679160) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 9150485875051465343020) (lf 48933703852041) (lf 48933703852041)) (node (lf 893029) (lf 1130496975025029142) (lf 893029) (lf 893029))) (node (node (lf 647185) (lf 3506559) (lf 972870984980430890) (lf 647185)) (node (lf 12819226791) (lf 116554273030168) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1035927976967716918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1130514568956166192) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670547) (lf 12886007872) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 900805693153017884) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865689) (lf 1116998268758081600) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 828743704423596040) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 136348502523962) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624713411) (lf 125357211287616) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 136347495776346) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 6051207673089068548108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969930271034297679894) (lf 13221601413)) (node (lf 95669055742090) (lf 12885426200) (lf 95669055742090) (lf 95669055742090)) (node (lf 936859236700815496) (lf 9150611975841031946284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 134702523695130) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695879) (lf 109960223064088) (lf 1071961177267748926) (lf 1695879)) (node (lf 864788446912544912) (lf 125351439925272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 109958276907066) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 138003608961118) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 15436177510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211743) (lf 1144000075715493916) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608357357961290) (lf 1026930672914874440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 7453223270889304653832) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 109960491647048) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 126458065109076) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391796839) (lf 1130507969201946632) (lf 65428391796839) (lf 65428391796839)) (node (lf 3424565) (lf 855785093665898508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852274697) (lf 3539307) (lf 7010510435711887654948) (lf 40133852274697)) (node (lf 103915460059301) (lf 864791188308672536) (lf 103915460059301) (lf 103915460059301)) (node (lf 7315529803) (lf 864791189785149494) (lf 7315529803) (lf 7315529803)) (node (lf 15839396016) (lf 1130514568150859812) (lf 15839396016) (lf 15839396016))) (node (node (lf 1187977) (lf 139647037456408) (lf 7674737351848366751806) (lf 1187977)) (node (lf 30239992635415) (lf 10469851164) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200348022960848916) (lf 139646433181754) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 1103496271069052996) (lf 2089211) (lf 2089211))) (node (node (lf 50031738724379) (lf 94567328858156) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 11543429164) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938767) (lf 1026937269984608340) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 8191237149027105013768) (lf 3293455) (lf 3293455))) (node (node (lf 6644129827) (lf 6040502279) (lf 6644129827) (lf 6644129827)) (node (lf 56630687948871) (lf 15301689444) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 1130484879725854732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309887) (lf 6272568606372032331796) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 6493992585651732906004) (lf 155653)) (node (lf 11476983971) (lf 126450683002891) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 139653412798566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 1130496974353940492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9740205143287027277830) (lf 3309935) (lf 909828290805055524) (lf 9740205143287027277830)) (node (lf 103915728511117) (lf 1026920777309929496) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436383245) (lf 9150449851752004452406) (lf 5436383245) (lf 5436383245)) (node (lf 1007715) (lf 1130500274633703462) (lf 1007715) (lf 1007715))) (node (node (lf 14027202705) (lf 85771235573788) (lf 8191246189211708604484) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 7822194192156302082076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 139646433312826) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 136350985551916) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913148743045081579550) (lf 1026937269984641108) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211543) (lf 891787499989942280) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138823) (lf 3457357) (lf 7969876226739257507860) (lf 1138823)) (node (lf 125355869642914) (lf 139647037456474) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1130500273425743892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3020136461) (lf 3219847) (lf 7674737338654227218470) (lf 3020136461)) (node (lf 7449468971) (lf 1026926274868150296) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 100061598629942) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 11543085063) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 85767947239452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 105560230510656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902529086) (lf 1130534362313244752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279072873654419468) (lf 9328836666) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559225) (lf 704570) (lf 12953559225) (lf 12953559225)) (node (lf 122060556402896) (lf 125351439925334) (lf 122060556402896) (lf 122060556402896)) (node (lf 3309861) (lf 6493920523659648335884) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 909828289865531414) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 900805692213133336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 954857686116761644) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 1130511268676403222) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 136348502523915) (lf 7674737344151785357360) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 1144030862041055256) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 105558888153146) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 134702926594110) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558232961156) (lf 13422911560) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 954848888681562140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885001) (lf 8412670170690432434248) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 954868679756480523) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 116561655005256) (lf 15235342531) (lf 15235342531)) (node (lf 13134568226422340206628) (lf 1144050653250650218) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457325) (lf 6272586616372495335436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3506533) (lf 6272631660065350516762) (lf 1105927)) (node (lf 26941055131661) (lf 15301640216) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521091) (lf 1144008871808679980) (lf 6107521091) (lf 6107521091)) (node (lf 140203773452495) (lf 1130514567479771162) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 9060401176) (lf 936857586492899398) (lf 1187857)) (node (lf 417811) (lf 1144050653250650136) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 1026937269984591930) (lf 1744981) (lf 1744981)) (node (lf 206716307046488) (lf 1130511271360757822) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100066162565254) (lf 16644137080) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823216705591) (lf 1144000075715526684) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 8486529204579442917448) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 855785093397463048) (lf 3326217) (lf 3326217))) (node (node (lf 12953297041) (lf 1117002668079775816) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182341) (lf 15301640278) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 1130514566271811592) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424567) (lf 101164465848332) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 7969759133148945661972) (lf 155659)) (node (lf 15235113123) (lf 136348770959446) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 7379517379178834346028) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 1130507969470382092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 109960827576454) (lf 3391859) (lf 7453367401470543560740) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 105557411708952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285399777292) (lf 900819987072614454) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 811059) (lf 1130511269750145062) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 954848891969896476) (lf 909834883848290372) (lf 5570207763)) (node (lf 101717107957927) (lf 9150359765465805717532) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 900825484630753344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 1130525565549002822) (lf 2007261) (lf 2007261))) (node (node (lf 711654513434574986) (lf 900819990092513334) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 109963377180726) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 1026937270387376212) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 909801898499457032) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3342673) (lf 891794097059708948) (lf 1204363)) (node (lf 125355869642884) (lf 1117018059967332363) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 864785693569187884) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261412394) (lf 1130512368053829652) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 855785095679164458) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 109956934729752) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1116992771199778870) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1130522265135022122) (lf 1859763) (lf 1859763))) (node (node (lf 1946361877) (lf 12214919222) (lf 936859780147445834) (lf 1946361877)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1035933474257322048) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310257855) (lf 138003608305758) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14832345243) (lf 125351036928011) (lf 14832345243) (lf 14832345243)) (node (lf 1597507) (lf 868410) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1144040757645852758) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7305577262904345001996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 101165136936982) (lf 4630814725)) (node (lf 58827831861283) (lf 1035913683047514136) (lf 58827831861283) (lf 58827831861283)) (node (lf 119310502125705) (lf 94565114232876) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 1130525562327777302) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433745) (lf 1105944) (lf 882809992917844030) (lf 1433745)) (node (lf 1369129474381430800) (lf 7114244120) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027399313) (lf 1116998268757737530) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 134703731900490) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 1106006) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559213) (lf 954848890023739420) (lf 12953559213) (lf 12953559213)) (node (lf 51133398278219) (lf 9371900862525073948744) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326211) (lf 7674521149379438624776) (lf 3326211) (lf 3326211))) (node (node (lf 1302679) (lf 1026926277485690944) (lf 1302679) (lf 1302679)) (node (lf 6778560579) (lf 126457259802696) (lf 6778560579) (lf 6778560579)) (node (lf 1099008066820260036) (lf 1130488177992351752) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211569) (lf 828752500785184780) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3309929) (lf 7674728324857902694426) (lf 581639)) (node (lf 59926672416805) (lf 17046683672) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291233317385788735498) (lf 100061598400566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960177) (lf 1130534358689366042) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473609) (lf 125353386082328) (lf 936859785516154954) (lf 3288473609)) (node (lf 20669939748) (lf 105563585773596) (lf 20669939748) (lf 20669939748)) (node (lf 51133264076869) (lf 7114244154) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 1130522266477199422) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346057) (lf 94561892663307) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608856825886) (lf 1035913683316555804) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761941) (lf 1035937872572366920) (lf 761941) (lf 761941)) (node (lf 3260685) (lf 999900281473581064) (lf 3260685) (lf 3260685))) (node (node (lf 105563720745104) (lf 116554273030155) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670170696942895236) (lf 17046683734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 1130522262853320712) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440955) (lf 7969885229540465754124) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 936849887495585812) (lf 548883)) (node (lf 6778298403) (lf 125353654517850) (lf 6778298403) (lf 6778298403)) (node (lf 1035941177349128326) (lf 8412535047308448284716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196222757368004680) (lf 1130525561656688652) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 221195) (lf 3375481) (lf 855785095410728998) (lf 221195)) (node (lf 8707709976289488437388) (lf 6040272920) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 9150485880549023481910) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 1130522264866586662) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 85771235803164) (lf 8191327254005001420868) (lf 10134659219)) (node (lf 101717107859607) (lf 7822239228152575868956) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 9150485886046581620800) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 1130517869235929162) (lf 1810621) (lf 1810621))) (node (node (lf 86871821664394) (lf 100064887128118) (lf 86871821664394) (lf 86871821664394)) (node (lf 21475369008) (lf 125356540198966) (lf 21475369008) (lf 21475369008)) (node (lf 1827037) (lf 9150621005030519259220) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 8191327221019652587528) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3424597) (lf 999880488116797460) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1144040757645852683) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 8412616112101741101100) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 1130534358286712852) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 3359103) (lf 7674701312056231444522) (lf 774704907278172292)) (node (lf 11745452199) (lf 1117002666804314136) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1144014369366687798) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 138001058758704) (lf 2007269) (lf 2007269))) (node (node (lf 5704491029) (lf 1105978) (lf 999917871512141912) (lf 5704491029)) (node (lf 136352328261814) (lf 864776897476165660) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 9371972915721065496640) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555360443547838) (lf 7305541231908302716936) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684861589) (lf 9060565050) (lf 12684861589) (lf 12684861589)) (node (lf 5570650179) (lf 116561118134336) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1117018059967332442) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3293535) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 11543085080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311039013001) (lf 94565114265644) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503584176538449985582) (lf 1130494776270176282) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695883) (lf 100064618266648) (lf 972881985465417790) (lf 1695883)) (node (lf 12953460909) (lf 7114276888) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 109957203165242) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 134704671424600) (lf 17114783975) (lf 17114783975))) (node (node (lf 84022336846697872777953286) (lf 15301959780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1026906483659030556) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 109958277021768) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 7674539163777948139528) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 954873081494143048) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 14227783764) (lf 6778691653) (lf 6778691653)) (node (lf 1099008066820014244) (lf 1130500272620437512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326257) (lf 7453250294686092181516) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3441003) (lf 8191327230915257237530) (lf 1630343)) (node (lf 97318390292645) (lf 94565113888792) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263322349706) (lf 1116992771199549494) (lf 113263322349706) (lf 113263322349706)) (node (lf 15973843120) (lf 134702523777060) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187981) (lf 9329000472) (lf 118759604682840) (lf 1187981)) (node (lf 1499191) (lf 10469720092) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731908) (lf 126450683035706) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007723) (lf 1103490773510832196) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 900814492802809900) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 105564659515436) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810589) (lf 1144024264971468872) (lf 1810589) (lf 1810589)) (node (lf 3211535) (lf 7453367386077380771848) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 116555346771979) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 16643981402) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 1130534357481406472) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211583) (lf 8191327223218675843084) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7969849205141493235732) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9329000538) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 1026915279751823404) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 1130485979774369812) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1269899) (lf 3473785) (lf 999900283486847014) (lf 1269899)) (node (lf 4228259887) (lf 900825483422728216) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8412670160794827784246) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130500274902138922) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 85769020735499) (lf 909835983359918150) (lf 10403111059)) (node (lf 100617327796375) (lf 864776894657544220) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 8486457142587358347328) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975227967) (lf 1130534361910591562) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1279038238836817932) (lf 109955995090955) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 139650191573046) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832836817) (lf 7114276950) (lf 14832836817) (lf 14832836817)) (node (lf 3375389) (lf 5682263784414951669772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3359063) (lf 7969741119849947774998) (lf 872488965)) (node (lf 819750800901554310) (lf 10469212184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 954857684774584364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 1130500273559961622) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 3539327) (lf 855785096081817648) (lf 253963)) (node (lf 16040452263) (lf 1026937269984591896) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9371981917422762115126) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1130517867491098672) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 12885426187) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115755) (lf 900805693421453340) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426767385) (lf 1144019866924957760) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 7231790284410349322248) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 136347495383051) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 126456722931776) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264549) (lf 139646433312858) (lf 57731139264549) (lf 57731139264549)) (node (lf 3326251) (lf 828744804203675660) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 936831192845123606) (lf 11074183301)) (node (lf 94569476931722) (lf 13422362648) (lf 94569476931722) (lf 94569476931722)) (node (lf 972891882211819656) (lf 9371972904725949218860) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911055) (lf 138001058578458) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 109960491499544) (lf 909834889216999492) (lf 1433759)) (node (lf 1466419) (lf 1144039658134208536) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1117002666804314170) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440295513) (lf 16443179112) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100615985488019) (lf 1106026) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 1026906483659063324) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961242) (lf 1035937872303833160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1035937874518523976) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 14227947604) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 1103489669972656136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473717) (lf 882806691430170636) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 7453250307880231714852) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 900819985864507416) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436432397) (lf 864791190053584950) (lf 5436432397) (lf 5436432397)) (node (lf 1007735) (lf 1130517866685792292) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 10470121500) (lf 891817186803892286) (lf 11879456905)) (node (lf 34638307581975) (lf 136349911810076) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429617172) (lf 125351439925306) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007725) (lf 1103500669115629636) (lf 1007725) (lf 1007725))) (node (node (lf 50029859659795) (lf 1026915279751708683) (lf 50029859659795) (lf 50029859659795)) (node (lf 140200551833775) (lf 11543461932) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 1035944469373567060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 882780300735184904) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 9060434006) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 136354743648356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1130485979237498892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 828752501322055700) (lf 286725)) (node (lf 12013854883) (lf 126453166162006) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 16643981418) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 1130500272888872972) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 79174032212100) (lf 3342703) (lf 101166076461092) (lf 79174032212100)) (node (lf 103915460010125) (lf 100062672109592) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241787917) (lf 9371810780636921724982) (lf 6241787917) (lf 6241787917)) (node (lf 1007699) (lf 134702523793446) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 864776894657298443) (lf 891820485338775620) (lf 1204243)) (node (lf 11437512784544503578646) (lf 774704903586414620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 1144050653250650170) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 1103496271203270726) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897477251082) (lf 1144008872681259052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 139649520484396) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357382577569822) (lf 1035944469373599828) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 8781541966586139164680) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3490125) (lf 7674737328758622568468) (lf 1204359)) (node (lf 1026915284114751620) (lf 139646433181707) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 864785692495446060) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 134702523645972) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 7969885243834116915238) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1116998268757737496) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1026920777310191670) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1130512369530224682) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 11543830572) (lf 972886378143219782) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1026906483658801180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1116998268757917760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902398014) (lf 1130525566756962392) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537361557) (lf 9060433978) (lf 10537361557) (lf 10537361557)) (node (lf 12953559217) (lf 737338) (lf 12953559217) (lf 12953559217)) (node (lf 1859683) (lf 1144039658134208598) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 828743704692031500) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 936849887629803542) (lf 2483134469)) (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9150539918246993887276) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1130512368188047382) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 85770966892568) (lf 7969885249331675054128) (lf 1187979)) (node (lf 11215908654132681342992) (lf 6040502296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712335) (lf 105559156588602) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 138001461477438) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 14228185172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 954848888949997596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354006204616) (lf 8486457146985404858440) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260675) (lf 666607518621007880) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 105559156588555) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 13422477384) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1130480481410842632) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506477) (lf 6493947545257412608012) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3539301) (lf 6493992588950267789338) (lf 73735)) (node (lf 59926672416811) (lf 15435874328) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181393995) (lf 864791188308705334) (lf 7181393995) (lf 7181393995)) (node (lf 140203773452463) (lf 1130517866014703642) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 9328836632) (lf 972886383511928902) (lf 1140957193)) (node (lf 3959873587) (lf 94568469331996) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1035944469373550650) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775325369) (lf 1130512370872401982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819742003734659206) (lf 17046757502) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705583) (lf 1026906484061798428) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869909) (lf 1026930673317609544) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765))) (node (node (lf 1286289) (lf 1144024265575612488) (lf 1286289) (lf 1286289)) (node (lf 1026937276696404162) (lf 15435874390) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 56631493189671) (lf 1103496267042521096) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522871) (lf 1071957875780075532) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 7969786154746709934100) (lf 286731)) (node (lf 8338730055520019054755) (lf 139647037456470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 7822239236948668891180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 1130512367516958732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 109960827576452) (lf 3473779) (lf 7453376408669798318116) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 109955995090968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802430476) (lf 8412616117599299239990) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 679987) (lf 1130512369261789222) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 954848888546885643) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 101717107957911) (lf 9371720694350722990108) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 8412616123096857378880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 134703462809670) (lf 2007229) (lf 2007229))) (node (node (lf 711654513434574986) (lf 954863185621057590) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 116560447045686) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 9150611997831264501844) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 7969930263337716285448) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3277139) (lf 7674755343157132083220) (lf 1335435)) (node (lf 56628540203047) (lf 1144039658134208523) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 7822320301741961707564) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 1130514567077117972) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 702640716170477700) (lf 3473789) (lf 972878685991010346) (lf 702640716170477700)) (node (lf 11879702695) (lf 109957203165208) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1144014369366655030) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1130525563669954602) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 12214255627) (lf 972888577166475338) (lf 46731190542357)) (node (lf 136902151184567) (lf 7822284264148849655836) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 105560230543424) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773386943) (lf 1130534363252768862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 125353654517818) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 16643981370) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 139646433312854) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7453151215494289850380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 7305766419586253045782) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 85769020735512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013061) (lf 1116987273641639980) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324303) (lf 137998776467478) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695889) (lf 1138712) (lf 891817192172601406) (lf 1695889)) (node (lf 11879702701) (lf 136347495612440) (lf 11879702701) (lf 11879702701)) (node (lf 1712273) (lf 1144019866924613690) (lf 1712273) (lf 1712273)) (node (lf 17114800375) (lf 138002266783818) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650343447) (lf 1138774) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 9150539909450900865052) (lf 12953559197) (lf 12953559197)) (node (lf 51133398278171) (lf 109957203279944) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 105560230330379) (lf 1564831) (lf 1564831)) (node (lf 5704851525) (lf 13422641224) (lf 5704851525) (lf 5704851525)) (node (lf 1099008066820260004) (lf 1130493675550572552) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244337) (lf 7453223273088327909388) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3342697) (lf 882790196339834906) (lf 1122439)) (node (lf 11068532859376786292748) (lf 900814488306286616) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113263322349706) (lf 1026920777309962294) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040730801) (lf 1130494776941264932) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957257) (lf 125351036649483) (lf 111063023288394) (lf 5435957257)) (node (lf 20669939732) (lf 109961632350236) (lf 20669939732) (lf 20669939732)) (node (lf 51133264076821) (lf 136347495612474) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905573990584) (lf 1130525565012131902) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945329673) (lf 94567328596012) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 1144000075715657756) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241820701) (lf 9150620998433449492552) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 101164197412872) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 116557561413716) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 15301640282) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 1130525561388253192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 7674755338759085572108) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 972878684514615316) (lf 548899)) (node (lf 3020201989) (lf 126452897726554) (lf 3020201989) (lf 3020201989)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 137998105378828) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 352267) (lf 3408249) (lf 891813892429758502) (lf 352267)) (node (lf 1433647) (lf 125351036928024) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 9371846809433940754486) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130525563401519142) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 85767946993675) (lf 972885278631592004) (lf 10403094675)) (node (lf 135802102669479) (lf 819740899860201500) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 9371846814931498893376) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034063100707004) (lf 1130522267282505802) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 126456051843126) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967054545) (lf 1117009263874359380) (lf 14967054545) (lf 14967054545)) (node (lf 3277083) (lf 972852293282758664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7969732112650693017622) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 136347495776267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 8486403088396713525292) (lf 57729259970569) (lf 57729259970569)) (node (lf 893035) (lf 1130488178931875862) (lf 893035) (lf 893035))) (node (node (lf 253969) (lf 3383707) (lf 8781505956480817807402) (lf 253969)) (node (lf 12819226795) (lf 1144024264971190296) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1026920777712959542) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 1130507971886301232) (lf 2007253) (lf 2007253))) (node (node (lf 5704425477) (lf 1138746) (lf 5704425477) (lf 5704425477)) (node (lf 16644513974) (lf 9371810766343270563868) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865737) (lf 1035933474525855808) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555359906676926) (lf 630578721601978376) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832345237) (lf 7114014731) (lf 14832345237) (lf 14832345237)) (node (lf 6644392003) (lf 12885606464) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 126450951569498) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 666609717644263436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 783720904639398026) (lf 12214255640) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882211819716) (lf 8486529189186280128556) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503584176538181550126) (lf 1130496975293464602) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 3892510731) (lf 999903583229689918) (lf 1302663)) (node (lf 11879686289) (lf 136347495645208) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1026930672914726970) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 138003206307928) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517438318590189256710) (lf 15436144742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 1035913683047989276) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1117002666804428872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7969687068957837836296) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 109960223178824) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 14227816532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 134702523547656) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 7969759128750899150860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3457387) (lf 972862188887408666) (lf 1122313)) (node (lf 103915728511147) (lf 1116987273641295896) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436432453) (lf 1144014369366425654) (lf 5436432453) (lf 5436432453)) (node (lf 130857723101360) (lf 138001058660388) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11879456909) (lf 136348502523928) (lf 130854232637544) (lf 11879456909)) (node (lf 34638307680295) (lf 125354795368476) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731860) (lf 7114276922) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007707) (lf 1130512371275055172) (lf 1007707) (lf 1007707))) (node (node (lf 50029859676187) (lf 94563771711499) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200686117047) (lf 109962706092076) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832803997) (lf 9372062992111659581512) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 7674728314962298044424) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 1117009264881107028) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 17046683738) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 1103463281961631756) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244351) (lf 972854492306014220) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 7305793440084505690132) (lf 1204357)) (node (lf 125905692565667) (lf 136348502523994) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1035922479140782124) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 1103472078591655956) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1400971) (lf 3506553) (lf 101166210678822) (lf 1400971)) (node (lf 7449485359) (lf 954868679756480536) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8486457137089800208438) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 134702523826218) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 105015642742935) (lf 900805692213379100) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 9150539929242110165056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975096895) (lf 1130525566220091472) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1279072873654468628) (lf 109960491499578) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575609) (lf 12885426234) (lf 12953575609) (lf 12953575609)) (node (lf 1810649) (lf 136347495645270) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 6051198665889813790732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 7453250300183650320406) (lf 1409359877)) (node (lf 1035923583015338118) (lf 774704900767711256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 954857685043019820) (lf 57730333745161) (lf 57730333745161)) (node (lf 892973) (lf 134702523662358) (lf 892973) (lf 892973))) (node (node (lf 385055) (lf 9059893259) (lf 972878686393663536) (lf 385055)) (node (lf 16040583343) (lf 1035944469373550616) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 1144014369366818870) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 1130525564072607792) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 12886040640) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115739) (lf 8412616103305648078876) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564368585) (lf 9372062987713613070400) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 7305577260705321746440) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 136348770959418) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 12885770304) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 1117018059967381604) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375405) (lf 7453160222693544607756) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 8191327228716233981974) (lf 13221666949)) (node (lf 95668988559498) (lf 14227767320) (lf 95668988559498) (lf 95668988559498)) (node (lf 972891882211803272) (lf 1035922479409578028) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911023) (lf 1130507970409906202) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 116557292929048) (lf 936856486981271620) (lf 1695903)) (node (lf 450611) (lf 126450951569432) (lf 450611) (lf 450611)) (node (lf 14295916739) (lf 1144024264971190330) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484952) (lf 16845832296) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 819742003734659206) (lf 1138794) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 1035913683048022044) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608357357895706) (lf 109958277054536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 7674593206973476683784) (lf 3227913) (lf 3227913))) (node (node (lf 12953313437) (lf 109958276907019) (lf 12953313437) (lf 12953313437)) (node (lf 125908377215173) (lf 136353669906516) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 1130511267736879112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506485) (lf 909828289194442764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 7969759141945038684196) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 954863182198259736) (lf 130303739125925) (lf 130303739125925)) (node (lf 6241738821) (lf 8412580088802280210486) (lf 6241738821) (lf 6241738821)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 774704900767711243) (lf 972881980096708670) (lf 14026940553)) (node (lf 65425170161703) (lf 139648446742556) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 1144039658134208570) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007709) (lf 1130525565414785092) (lf 1007709) (lf 1007709))) (node (node (lf 50031738740763) (lf 94565113888779) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551833759) (lf 125355869110316) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451407) (lf 116555346788436) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 7674737322161552801800) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 9328869462) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 139653278580836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1130488178260787212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 7969669061156398088212) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p41330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd411842d3839e0b4a920c09b015d249649287a6a41f483c90a8f2524164862913c1bf02a90b4e92482f5248208b41418ec3248e37d4076806704fa3acc14c82d30df6489c1c381ed057606cc74d8e35243a00fc3d3873d0eb601f4771816906263942925c1a9245d492637d92270705491e920805922e9491616391930461490e45187a6a48308b4918923f8e121c141488295013e0adc91d42d3845a1c2438286fb018e032c066838705a603d4148923d852a48ee0ff825ea47312c42c852379146202a91ac793246722943ba5231839e1bec15883a1070d08b61168ee2a45f02740c852058d521a74038807306524812116c22d244548b606582daa4471bec0e7839f070d487e0798086a2fb07548fa422d8df6487c06680d3070a3acc11682b11d86098c74082651c32016405682bb1d36037417a83131ca20164111803323ea06cc8be52038f12220c3d6517d9cda043c0df806b1c6a45d46fa8169007e03b4625c15500fa249e3c1892591461d6a394c8b711150e1604f9222849b02848be424b8e961eba116c6fb170e2df411681dd24063cba116cb8316e624ac9118eb30496093462583850c6a16ac492892712522df437d8b87045a0d549138383070e0bd406682bb05623a6c76182310f561d143bb8729018a03a40768e191bea48ae02780868e531bc490584690e5218a4914c8b910e722ac4395227873e3b8a912c7af018a1d2c3bd5223856e096a90cc59b1e5d08b690c8e6d037e39449108ee2844b0894010822ca4431bec189921f873e0e0a90cc1bd017a02dc04e8191034e065c0d48e351c32011405387690e821f340de80bf016e1bec90c8387071a0e841638ec2a43b07d41185219837a1bec06980e12432486e2c88f2ea433071c0e18e511cda485e08e8194a42b0b1c909c0c50f9648464518772a41f03c416387cb0e7a1dcc0628493092a4822906c0570159482e250849d24133c4c8cd8f1ca40b1bec06b80d90715312e3828c4b056219d2625cc4b0df60e2c0ee92051e5d481e8f98e80a40b1bec5c38b7d240715f45bd52018df647fe06580cd071547ce0fe823c98af14140a24c4b98961c1435286950b9e17348f98673089e11bc6198c57187147ce382867300c247fc79886a50d3a10ac789915f23e6180a8ffc4511be947f603a83b9082147ee01191f1806e088a45ac05508a11d6645a8759114f229c3814c4ba3e2312a8fcca730a6229ba8fbc0fb010d47d604e819498973cac72886fb16f6145428b8f2f1e260774614c4b50b211d4625a85a4870b1bec378835518ba0e1462d86bb0e4a22d43ac889518521d4462551f386223b8a3a8c75123e30c4c7714c4b98a23164625919b18af119c78e4c4b9ca23cac7898517189530a637d8c5d0d7614a43714385870a3cbc2cc86fb18ba0d543788751070a1ca445a87590ffe47541c98c28870b314437d838518b91d4637d8c5118ba1d441c581dd1e5e0e162be8c4a87070e1406e83828ea30aec352869d0ea2180c62b47518df631741aa86f1182a1b1c39288b90ea2223460e82e718a231642d6869109ae312a8f7c6fb057e19a406f83868fcf196c39947578eae1f9a8e4d1c90fd1081e10382090d6147b635985430dd147ae27b91e990721b8c3aac755113d479e0bd819ea3cb1aec3ed51bba3761fa28f1c2ef23c3225c8efc8ab0fb1477644b86e2a3b71b4c359832f0dd5476636483f70a3d475e25e8676a3ab1b4c359832f0dd908061008038a3a71b1c39351d18eb21ffc1c951cf87260c1c8e6c7ff0fc722dc3f147db8de61c9a3a9c7db07261d4c40151cb916a472645b87d684070bbc38182030fb5471e25e8672a38b054c18351c38f3e20d644d8834908b211445b879c8f231d543c851c18d661b44375839d0cf146fe426885b0fe146f645b8844a37722dc44a51b982020b6a8dbc6b30dd146d628f8831107b22dc41e51b38f3e46c644d87daa35f0b6416880e2a35b00cc01a85b8a357054c29051a9869e1c5a12bc2b704ad469e15a8258a34b1ad42e687110a11468e26984f4a343007c01a83e8a33f07fc13d8256a33b01bc07e8086a337028425783c108e9466608a813ea32f465c7c784231f01465e8c68f93084e3dfa000c00700020a6c11991958596464e3d388a30f95464637d918f869a1c5a8c6c43908423e128c5c0750819462603780fb0111461e408918591061e228c1c0d501b600e28c0c70310c2080e44d88ac8403080410186b0a2ff01d4257840ca2fb12c423a517b80ea1ba43688414a2f303ec0e681eca2ef12e4071517581f645ce0378086a2e303ec0378453011145be2cd91628ddf1514377516d8d661bba8b5c6fb1a0945a603780fd0115459e4518828a2cb168438b51639bca155c6f751618b2a1c5a237c0a1077611ba8afc4a900ea110c1dc840ea2bb01bc254844b081d114603780ff08a20222237c4a708dd456e254844b081945663818391115222ac40051578ad21bdc23386370ab61c0c4229155916e229a8a9c2b904b5454637b863708ce18b28a7c6e10b8a453644b885f9156217a8a5c7030f8a222445751498dee15a42338560a28f17f489b44c38986132c0715145912a450e45b88b4a2831afc29a86e2831f04940c7513f8d821b8a89ec4df09c200e289dc68305d944e637c82e706ae0d1289bc205056a0912220c3f70881) (ReplayFast.packedGroup 6 0x48845348e5f025a0d6457d81e9177d1c9e5d682e1266a22ec177812905da084438487070d2a1c143538e370396492c6fe8a6902662f742858727075238f414a826b17051c9e2948bad17e61bec60486f1177e0d643938be8a66b22ec37d8c09175a0b8437887d7116e1fa41a38359177e4c645cc87e1100e22844af87070d2a1a9c1978c0714d21aec37185290a7614f45ee8bcf0a1614240f181e907c206448cc8e3691773904421d31d1cb91c9e36284d70afa1484393884310b622ea419c8ab10654c5e45587eb262d4cce17082eea62f2eb43789316a65b097c7514c83871a320c996916aa663183467e532f80d64874118929d1cad32fe1ce8e5c99071bec641835706ca34f2641c6fb197e0d64641532d86ba31ca3e6c2550f6e1ed444988a50f561f34995d21d06ba0b32994c2e105d94c9e774849f1de54c8e04e9322a64b07541c5532384ba096c01980dd23e94c8621b804301014c7e0e5924aa63b074c90b41af813a06ba98dc09d007a00fc7068e2b035f045c0d78192a6330b9c1b28346a41b03d4906531785c20d1a3bfc77f114a1d72989ce570c4a39928b1d1631b9916060bf85811cd1498693082c326264c56382859b0cf54c4e5be86fb170e2dec2be8edaa62312b4071527f85320a6c741525780d23abc753927f038e495a987c3b300314bbe250849d25dd0c4e37d81d906260e2a986c11722f9498693082bf24454c2e23a9309894e19da973c2e125cd4c1e305919b2565498616192d48ca3498403587790f5a03143288236a5f3031491987b49c034be47008e04a5e31c148eb47459d52466c753473d80d60a7c06287770e8a1eac3b9873d0f964bc2923c09f056e096c12f826103de491a978c6fb25e24872982c1f50bd608da981c0c524e24872980c8930f554bfe71d8e231ba64bf60b48154a5f703b40748dc6a5f309ac1328e708ebf224c3af52f780e2059297acde52336378a967c06b259d4bce3128e90a5e30bd41c1838d05994bbe748919b1d1d4bb603480c524ea056a975c6fb0a36164474b52e981e20312973c2ed23920d1a972c8b70fd14b8e06f838aa5c3028423852df85da4b768f086e0a5b7164475752d9813602c296bc7b524fa0b2a96ac7050ce94b4e28a8d9c9c03098c70052d180a24622967c03f00f94b3637d86a90d3a073c911832907154b2e74885eb1e094b264528768a58f484c16552c585ea4872961ce551cca17ac8cd8e62a2ab1a44381915511151d663ac87268e531a44394885ca58303e495dc05901594ab604c92bb00d6076495a8eaf0df6070c95680c5242a1ddc1c6874507061eac17a8234a57701c407280f101da03a47558dd325763812956c1d9256a3abc2ab81c3013201ac90b82610e82031407280f101da03a47558dd31c0a4abc22592ac8e83098404c806b0df61dd43bb87410e8a1e4c3d5823504660bd40099201071606140698197014a02cc70252bf8f524af645287b4a577013c95cc44b011149c693887aaa56f01ac94c52b5896a4a4a959ce911bca4a640769194a563016c05852af8136013c05652ad80e20224955c7090e0e013c02881baa52f129c94b5269893e128c782474f902a03143a7877c8e971e9c3d7873d0e961d6c4099268a5531d14953c77701894a9606287730eee1cf43a2875b101e49a69348080a54703141ff87772543224c407529f80d601b4747529d83de097a94dd2211db54a660fa8232a52f026c23852958766146c20252938df61642948c03304bd4a3e15b825ea51b127c251928b9d76466c75c52898c4a0ecc2ab846ca42f027490b5253812e0994074800aa49f466c7864e0ba49e48fc1c292531c163a82943c499094a3aac942c59b1d5d49fe083810f22fa395a93dce6323363992705d27b045a493c929923f05761bec0e7838707160c7c93f8e0aa50301f40028154a4ff390413282a5012e01cc93f81bf00d203a4132838d054a025c940928501c6124490a52858e0a4a0e0818676a50302844c086251d9d49fe1c68e5d23ea48bc00f8033032e088c73b80e9008e029c163876924fb22943e6527ba4a63ad292ec0a1094e038a929c2bb2445493e15d807324ba07f492981cf249d49e64498786a4ef01cc04352758f0e49c64498776a4c346140aa524f857603d492e81fd00b2026c9278073045a1bec1c3838b01c60e3418f924b24c20984932823f24e23ad424880730d4a1a7430084a90812022c7208069053e498c90a52738e961f4a938ce41037e3972937c59b0ced49b69358e69038e38da935c1bf03863932934c00907fd002e14f82c7242a1f2c005806900da1cf471d8e470f66466c12892678c4a3922932c095012e395a931c0f101da37a2930c1fd00b2088a92ec2bb0136493c039822d0e121c1437d828d039e0e1c1c5838d06220c7c07a80e3249649747508e411d6a397415281bf012a124404d8069242a03b492d8dd8a4bf395c0df8e3aa4bb3ad492e8e76a41b026c0d9920ca4bb098c750478391461e0a92dc04f0161496603e80c5242348443ad52578a36056a92ac2bb00e6494e188823c8f2f220c3cb52518df609245d886491755493e102825ea49b175c20252498df60e74188838285a70bd41c69244845b08b49188ec2845b0b4c11687090e0a0b0c14682b724463b8a923c29b00d61bec06292150eee0e343a283830f56)) (q (ReplayFast.packedGroup 6 0x3a849be8e76a4a74f8c636519383964fd472f8cc5029603740e893f305f64fec763919324a63bcc06f86fb01ba19a4352869d2576181a929c1cb1cbe0254996814b037a037403382a9094a494c9d193d904661ebc42b877b102603149ff80e71dd238342ab93911a5e4fc63128ea2a7b317ac77392bba3363ba42ab8bb8a4a70aa403380ed2755464e0e58e5f012a4cb40de80cb01ba034403381df07524e8c076829b23263bcc252921504c2096c751925304c6383495d8e78a3270a6c06f80dd0df619a42eb8233071f464c16642fb8296072c06e93f103a20bec9668e5e85f703740a593f127e6331406f80d127ea4fec17d829b05420aa49fc93a28607103c20b808085f74fec18182fb265a043c03393d904661ebc42b881327fe3ba424e8557071d4ffe06f80d1233611d477383ad0a36128420253d981be037437d85d70cd23bcc2ef8ef0871f02540de80670de21dec3a48799018a0614076819727b20e3c00c8801076a0edc446c8ab111a1a429fdd32d021e02540de806727f608c43d788570ef61e2c9b9815b02da146c7768ee723363ba424e80c501de4ff62d18eeaa7f7037c06e80d105360a841548eb727f33a8c779825f272200dc706866f08ea3bac9fbc47d1dd14fd60a580dd25994fce9668eeea7e333140a586a90d3a0d5417e832d27dd1dbe04a82a701ba0344033834102f63abc12f825b272207bc1308e150462039c01e80a70ede1eba9f7c6fb173a4fb61ac8b88a7d707d41a08261049d4fa6451882909814f9e0e88e68a7c71bec63b857d18d533160a581cb01be037406886a90d3a1bec72a92cd03a20cb47458e97198a4ee42ab8e91233611d474780370a36097c741834118d60d7467853b98df64ee41ab835d19f533160e88e9725de03740a592cd1d161aa434e832d0396395404a81bd01be03440338cc51d06097c12d803704c211d4748855718fa0b5474280ed053a485263ec6fb18fa34cc1b28cc6998b074474b80dd02964b3474581cb1caa1bec1a093e3199e331c2be8cc4a7c703740a592cd1d160a8c0e88e9725de077c9f18e8527cb0ea474453e38396395404a81bd0196034403380ed242a098413282631c064aec73753e180ba04fa9efc067008201f29eec34106d54f6e3af87cea7b3032c068803b007a02bc706532d81ba03440f781f526594f5e759937d1d014f563348ec2a7a7037c0688470a7a30a8c14c8eb6a79f037c06e86fb0936127c7868f2f279b17f433453cb8c4a3c620d7c03d007e380c0d78e20a793019c021843700fd4f1e2388f04a78b0aac75953c3a70647cc738524d81be037406b80d11dd2466c23a8ee7006e0eb428d924d048947ce06e80d723e5481e17a80dd01ae481a722c0df01ba035c0688067233611d47238037075a0eec1228e450bae4f0620f83fea77f175c11f53bd8e42195a625c0672502215c3d782310026001c625528180ce1d8c3c59280a77712949055271a4e208d29dcc6fb196a0d6463653b788e23c629dac72106dd4ece062836f27631de49d7c8830ff14eb62388ee8a75703143b988a30f960b329d4c38d04c20b6a9d3d3911bf94e9624e84a11c92466c72353a39d6e0bf471e53258df60ac4992523380320314919873ea7431dec12787bb90ae1eea91dce731d3a027c91d539f856619a29cdd39b1cd94df60ff937c82c701c40b1539d80e2076c0b0539b86823aca9ccc4751d754e5e0ff8290a72b0ab4741539380e207340b048158ffa20529c8c09b04f2096a9c7d1e126514e363ba80c4a46b0d04062923503054e2e1d4833aa71303148b3c4c122ce1dca9c3c2b30ce54e1674e83411d6d4e0e04f934ca7034d3c1ca537f81ee0b6a9bec09f04ea09729bdc2bd0ce949560fe9254a6f31b6c19b537580ce039c9ba53778db60cea714c1691c514dd6053807f0ebe1daa9b9c10f02a94dc61a0824ea6d704049b5536f8df64dba99bc073266d4dbe0ea82b1070d4dae0e591f5004e00cc98e809d0d521a74918936b06594db604b824ea6d70abc071823f26d31974352869d0e0a18042548672a6cf0d641c853658e121c1414a829326c70ab412f5361838e07148f2834711721fae45587eaa6bf474417091e2a6bb0ea4192535b80ea12a41dc840ca6b31eec3b7c8570edd4d5e01e80411bfe394c9aac0f705060b6a9a9c09b01ee0a0c95d5351a46239629a7c89910054d3610282b504bd293e527812d02662d32527cac1026a293a9a5c41f1cc14d263dd8019268f215c3a453459c9a1c847285343855e08f29a0c6e1267f1c0c44b88ab11514846062921100fd4cf64418778a67701bc02891f6a67301c408a81628eab1d5441c5337855e47ca98bc6fb073a0e0a8e8c6bb0dc125760e7923122fa492c019801f247e088a423c8b90fd322ac42347d9a4f21eda393d1d10fd106465d68191177e1bec604835907264c5c40041918e4e064472f839f1cb906464af81908e4f1c9c0a58bad0df630244af86a90d3a0d541b28b99064e0cbc1d48c070fb206460e581e90321226644d88988fb32eb417086fb18121aec38486f10e0a39644ae86e3112e22ac3ec87eb05da0d2c1088263048e0a345c1495d94d21c9c4ae87070d2a1a9c294853b0a7a05b45ee8bcf1b9a14241f091f6a66b1dec06252219cbe4c747214727975a1bec60482e1266a22ec1778727263a) (q (ReplayFast.packedGroup 6 0x390c28d880b0805482e0e881cf1ddd202e9f4880a83f7492476d400b801607ec0e78eb683f70bec00580df01ba03440fd928d1d864a1c75c849b08e23aea0fdc2fb2706002c74e82a3039639641a09265037a037c06e80670de21bec0628775114a1ed49058eb923363aec9438ec30c4a341467b825504a61c742a8855903f307ec0fc92a58c7e4552943c6fb279949361518341002a005c0c4846b04a9482e0e582fb270649940058e9d054606f403380c50eee224c40780df01a23b04215920b07fe0eb41d99398a417037c06e86fb0bae17749ea51f3806e08f2180c51b0e4233c2005c1cb05f64e0c93281bd01be037406880670df6002c33485d70bfa0c0414e81cd03a247cc06287771126203c905920f1e5a393c94a851b1e3610141d68474a41f10ac1b6520b83960bec9c19265053a06f403380c50eea22943c980df1cc63c347538e470682043c0c48557240f4b8478251f381be03448f98f0d093a4f1a8f9c0df01a2128424d93b686db019c952430183a2002c17d80df01ba1bec33485fd0bae072c9c19265037a019c0e681cf1c864ecc7788ee71dde10ac28d84a10e9e100a005c1cb05f64e0c93281bd00ce1bc437d8e0b2766493418082fb2706382c9d992070016127c9ff400b83a20bec705938327660c0490381cb24ca06f403380c50ee61de445188830f961fe4005872127ce3abc1a0836b05ea47cc9078e7e8017072c17d938324ca382c9d981bd00ce03143bc88830ff20734180836d001638ec1a08e368017072c17d938324ca382c9d981bd00ce03143bc88830ff20c041b782f506da1dcc45187cb0eb6073490387090e0a002c9e191f300820a34163807d1c0205a49068e228017072c17d938324ca06f41a081910492002a903c1cb05f64e0c93281bd00ce3acc9cd81d11e5e482c06287730ef2228c44187cb0ff20dac903920f84c60b1a180c2fb2706382c9d981cb24ca06f406f80d100ce4fe41808e6d273607340e88e511e5e043c90580c50eea1ddc45288930f26203c0c485571e3a466c23a8f13075a0eec28d83fd083e3c0a180c06703960bec705938327664fe493281bd01be0344a0092870c3a189431193ff018a1ddc449880f241e0c049f38e65039a466c23a8e371cc60eb41dd851b26960ff2907d3ff0e4219240e880df01a2019c78c919b08ea3c341d683bb241d4ffe25293fe86031bec1a08cfb03960bec9c19265037a019c37880c50eea1ddc3bc88a51126220c3c9880f0ff20dc417a81cd0602043c0c1856b05f2135c6784e4584c6308a180c2fb1c8a392217cc30105f24552943d265037a1bec72b9287039a07440628e3b1d5e1ddc3bc810f0e42224c441878710a639dc3a2851b02b60d5c6785401a4ca06f437d819119060bd4a009287039a074471d8eaf021e4bb4390851b1b7a155c3a2540186822eb29ffc4a303a248929fdd19b1e314fe69c19265037a1bc437d924d83a2397c7798ea31dde07349298e43018a043c3ba88a50f261ed440c924d0c4a155c23683b5030a36f400b8189076e15c438d825106864fd61339154a49b06f492980c50eee224c4078ee9249a466c17a8ee727e7146c9765269a4d23c4c24d8f1ca7c73bbc0ed8e42a7b31dcc06253c1a52e3ba29d9d3d1053a3a8a17dc1cd05f54ec621e84c0a74f037c37d80dd0cd21a9434e866f0c0e3c7c8cd84931e314e969328e57257707d4738527b893a128493d5253893a1284774924fa3363b9a91dd23b05520aac745523b9d360a9c7795225a49e3c62907d3c11dfd464e2ab8eba86071d6c1814e778e42155c2c34c878df63a8c75487210aae36e2588c2ff05ee45523b7c62519ed0bee0e882fb039606f406e80d100ce38dc71c8e4d012a1dbc9d28c871c76097c01b8b111ca20aa473b8e7101da039c9d38e3c9cef037c06b85d70bd610547234b1185f6072c71b81d11c9a037c06e8e39274a1dbc04a81bd00ce1bec33485d7198a39c41538b109ce348941194c8785f6074472693a51c721dbc0e58e37012a06f406f80dd00ce1bec1508c871ca219a42eb82330f5e215c3bd80c5198b03b40778e3d0cde392a643c2fb03a239340e58e3701ba1bec9e98e490aae18946de872116234b34721476f81ba03440f781f504be38ea17dc6a90d3a052c66282fb23260d5417e832d1cee483c58880e703a20bf43b7810f05fa0a9c06f80dd01a2019c37d92530682319c11a82310bae07bc0f8866904be48ec7388eb31c0a1c849a981df190d319e0de87af0f56215c449878b0fee056c1b7857d03c631f2588c2fd1cee043c04a82a7037a019c0e8876f162207c411887af0f56215c449877b0f161fdc062815b0b060dba3b7cedb1d7e0ea463e876f18cd483e66282fb23260bf40a586a90d3a0d541968e77054e019c07692bb241e07447978095054e4ec4757834117114ec60de80df01ba034412f825b006e098423a9215093e3c62907c067054e0bf407692bb1cee02540e581bd01ba0344929920f0e4212949d9532fa7620312907d20f2736098412d52bb81be037437d86690bae0e3c11a4e77854e072c0de80dd01a24f9c99787af0f4e1eac42b88a311261dec3b187cb0fee0dbc3908e6d1cee396407682cc9cef072c0de80670cde399c73580ef092e10f4062800301012c4606e9253068248ec73b83a918fa05ec0f08b109cef) (ReplayFast.packedGroup 6 0x14542d18f2a9ddb33c406e80df05f6002c07680ef01720da418092e1039e07341a08e431de63ba43128f2725a63bb2793c1cf001603bc678834127f933c606e80df05f6002c07680ef01720da418081d1039e07349c180d70df63a8c7538e3b1d5e3acc75587211b42145475684491ac610341dc8ea5086e3ac21b4d2871d7219bc78443018016039c07780df01724b840e881cf039a03b417d938301ba1bec9a59289254a0d04180941306d23c643908f271e2e14546784f2781be002c07792e106d2168c78a43698172074406e80df05f6002c07680e701de0c04a0993832512073c9a58341039a4a942ab862506d23c9c0b68a9886d3002c07781d10b463c7a180d28723263c2205cc1d1039e073400580ef01ce0bec9c186fb06d202e49e993ff068233dc6758cfb28061894390836306023932a01cf2f0a3639429ffceef1c863bcc7758e0d0a364a5ca068d9ca7a71bec7518e3b1d5e3acc28d87211b4102e61b481d1039a073c00580ef01ce03b417d9383198a4a949a4834106020d8c2ab80b91d7d0c069e08301279f385494b8f1e86031bec18053c19c324a5c79243639e3a3c6439093fe81730bec9c1800b01ce03bc0e88cc5039e4d241a081cd254a043c1b480b90396499406e83b30aae3cbc70a862506c639fc9a981df26a94d267778eeb1c1a155c9e052a5a82a37f494b8e4a998b3abc7028eab0aae4a5c754436983a207340e7800b01de03b417d9383198a47cc1b493490cde4e149528ebea6933bac78f8341254b146c6754369801603b40e880e706d2464e3378e071d7e4a5c8c943698016037c0e880ef01a23c7c2ab8368a3e73a743378eaa86c7019c02081f326920952005c2fb0396037c06e83630016398c8cd928727f1002e1b1800b03960bec9c19265037a037c06e806723e607340e781d128224f3c06287750ef2229444187930f6a2064429941d250e4a940c2941927a54a96a0e919b0de21beca0f941b2806043c0c4834106863bbc774862527ce36f400b83b5076e15c438d92a504a1506e728941b1de5507e75187451d5e39dc759541d9c8e3a9c773941b821e0d040c45419830a061c08783411c85500e7218e49249a4f9a9e5c72127954f1e39085868efb1df406251f386c6002c0e582fb270649940de80df01ba035c0688067039a073c0e8934b28224a249e78341018a1dd43bc88a511061e4c3da87f9278e47cc8cd9413282a500c0878182a8070d04378856b282e3c642aa872122d6500c1b854178ad60d0437886fb0c4a15640fccd0504a6095438e81f8a82b39342ab8e48a8273cbc2ab9208a3e74e0c94483411e263c342ab87211e0a0dc423a82f523e54f1e17d80dd01be0d8c0e880d1250e3c342ab93c6a823504415182a51dce4a1c7795411a7063a8c75392872789503e20b840ca80f1d1424f8eb2a7c74f149f153cf81be0374a0393bb1e1a4f3c9fd5407a50e19bc78684971e113c46943866f1e224ec4784534b9dce3bbc8cd85571dd14a263a285571d5d0d8e0e582fb270649940de806706c64d2c9448e6d1cae501c15280c4a81b189477453d3821e38ea944d28927a60d8c17d9383039e482c7518ef3281a390c28d8ee90c4a155c6ce53e39d460a947795289a7a64d2c1b181cb05f64e0c93281bd00ce052c0ec93e31d463bcc15280c50eea229440c940d25123ba2a06c1cb05f64e0c932934b037a019c9e983631de63a8c15280c501be037406b80d1279b11d49e683bb1dc94d1693286fb281a33ec0c4810f268950369cd83411c763abc390851b0b15502e06580d1016550263908370a80f4d2c1b182fb0396037c06e80d701a24fe423a93cd07763982a02c42502d201faa01c61d0c460be29eac16902ad4f4e0e582fb270649949a581bd00ce0d8c9e280c50ef2220c42993d327f2500c75993d51d51500e1b193d327f2072c17d938324ca4d2c0de8067278a03143ba88a50f6a0d04a02824f04c2500aa02c36305f60fcc06e80d703de1a9434e8601047d500e1b193d327f20d040e582fb270649949a581bd00ce4f14062877911061fe41f9800b0196037406b86a50d3a180412182db05ea0e341b553a980ce03143bc88830ff21ddc449880f0eea22943da841f075e0ffc2eb823f048607bc17a824f27520daaa00ce4d1c663854087819903054ffe37d8cfb19e2155c28d8e48a7f30bec9c181cb27d306449898e6ca7cf189423653d5837a07340e88e3b1d5e146c39085570b154f1615193c4a79b1ddc449880f075a00dc033841f277e0ffa9e1c2f504794d2e1b184a30942074479743638016037c068866f06c6126c24a836988e23c521b1c00b01be1bec06e866f0cd2175c17d81cb270649940de80d100ce4d2c1b18eb11e460a8c21280c50eee224c407847107fe0ecc78d4363a696037c37d80dd0cd2175c0e582fb27060344033842b27860d8c20183ff0a360eb41d98475039a39221b1d265037a037c06886fb101e204444988830eee1e2406282a31cae073471d810f0a3611c40ad8ea906d20d8c2ab8cfaa787019c06880df037a0bec9c181cb24ca037437d86690bae4d2c21593c3001619bc0e884c11e3d4f0e415882d11261ff4407877d07fe03141d683b305464ede23a8ea8a7330a8c9c4534ba696073c778534b8016037c37d80dd0cde19a42eb80670856482c0e78eeb039a)))) (q (q (ReplayFast.packedGroup 6 0x9404a800b0cde3afc8c98f2d1d5e099c9358071020624dc0714267853203b437d86690bae019c0be8f0d250e3a5c0fa92991ce21eac23488930f6e09520bec0ed0936483a0bbc1811e3215442ac8025012a019c3788f1f01de124c0bb829705660af415f82b91d7e3a5c7778eaf03ea070406287750eee229444987b50f564b1c12a921d04ce189c588417783023c6478f849301de002c03386fb02fa05dc757873b017e07049358eef07160e1c91882f5063e0e3475f838f1d2d1cee37d86690bae060478c849301de025403387d31dde1cec1298f0d250e3a5c15092ba84a7124c03383b304a51f4e37d86690bae124c077809500ce0a8c06287750eee229444987930f6a203c3d5924d0bb23c3494392991d2d17660338253884a0ffa0bbc1811e3e03bc01280950016019c3848705013e4d3412d825f1d2e098401481ff01c60b5c75f829505364b1c054817715d505f60c08f191e3e035406784b71e1a0ecc21285d91dde05f47578253283249aa1c7c38f2439094e00586fb070e060478c80ef004a0254033825305323afc3d9c39d1db5094e24982528e773c6424980ef012a019c40788930eee031414c93fe82fb002c37d838b05ea3c7c077809500ce4d3412f8e9703de07fc73f804101021d6c451873b003205f498145d9830212dc7868425019e035424980ef004a025403381c105f63abc1518253818a1dd445287b508ce11dc23e82531dfe385413092b085f7019c9a6825f1d2e07fc15382fb1cfd060604a81c303020a5c15982bd057e17649a58eb71d163cac77845d98fa6060407080d30a9615542ab81c3004a025423885d88bc303b40738e068bb30ae415e82b3052e019c3788ea91d763a4407681f50cbe3c6c7958f0522be3be4021843701021d6c45187a70f664a64118824f0bc2176417b93f49e5703b425085e3241d1f4e0c082bf01c2034c2ab93ad03020af4159829701c2034c2a585550aae070c01280950fa611c479540b9817203129e9c41f06d93cae03386f11e2a3aec74880ef092e07d40628e710ee61dd43bb88a3114a224c3e587b50f560b2c12a82310c7216b458847d383020ae42ab81c31e5506062ab81c3012a002c03386fb03024f4c25686690cde175c8c992e11dd23aa475d838701da0a641c682cd0f9e1f4c44988570f561dec94c80c51d2212849438f04a7a74f4c97081810aae3ba491893fd8e0a19ea9e9c18127a6155c0e1809500161bec24884b709663c14774940d1e2a0e2ca0a80ef05ea043c28d92ed05324c3a9e9c557038602549e992e100161bec7748f151d520e1c0778497013e4d3412d8e9105aa491c75d53d3812a035424884b31dd23c5475480ef269a3a44923930fa4623aea0c0c557004a002c37d8181097a12b4334866f0bae464c98792e1126b002c256866f2326040c9e9893501c54f4e75d87090e0a5092987c557038602543a28cc523e63ac425080e7053a483a8c9c09f04be00a49fe418199e2060415193d30aae070c012809500ce1beca0a8f15021e03bc24b80c50ee61dd43bb88a3114a224c41487930f6a203c3d58183232619a42eb94231e0a4a1c74882fd03ea08da8c9cf15092e035406d80cf096e3c14212930f2326093a9e9c557004a002c384870500e24f4c256866f27fa4b847548ebb0206038ca12c09b1c220a44132896ea7fb1c24382809f04b6097c07181ff27f94f4e0128181054633c42ab81c3012a019c37d8f1501de125c06287730eee228c44988290f564f4c33485d728463c1494392991d21508e24b80ef2843109426053d3812a155c78a80ef0386019c24b80c50eee224c4078775114a1ed43c980710016035406784b71e0a1094987824f2326060c9dfc10702c14c3e03381ef002e07d41ff93bf1d21464e0cb82610166029470841818aae070c04a818127f23cae8c9874483033c547548497013e4d3412f830103de4f4a012c17f03023cac01280d9057e4c3c7774025804a3bbc9118eda804b0d049878eaf0052009412f541f8056038a795ccf11e554ede13192609e573cac2ab8ee9057e488c7674f2b8aae0d047958029004a00ac06c80db04be4edaa0cc3131db54c0e78f80950926506475782a12605506678f8493012a491c9ffd2311d7d4c3e04a800b0e121c141a08eaf013e4d3415c825b27f2097c74b8f1903de07fc1538e7f00824c3c78f84ad27fd4c3e03386fb01de124c73880c50bae1dd433488a5096e1cfc9878f0ca81b3ba415f83131d9d3cae2ab817f012a002c384870506823cac944809f269a0ae412d825f03de07fc9fc8f0527a612a49ffc0e30cde4ff607c8294a7f3027c15c825f006e12cc23a53d380ce1bec7828f151d2212dc0778497054e4b4e33492a58bae39c2795c3410aae05fc1f98f2b232712842ab809519e20c060338ea91e2a027c9a682b901de0c02795c4ad1e4e4b847544f27895a1a9434e86fb013e4d3415c8eed8c0e19a2678c0a1096611c2180c25f084a3a440ff82a71cf60bee062804101731ddc3af80808017072c00580ed01ce03bc05c8e591bfe399c94b866f27f102e600580ef01da0bec06f80dd039e074405c92e106020da46788eed1dde3c6479783410edd3bb6678830101be4b840e786fb1dda33dc67d8f270e425032793c3011dda037406f82fb001603b407780b906d207347288f2519d6) (q (ReplayFast.packedGroup 6 0x11942ef8f2c88cb1a9434e86031a010d8e74b8f2f0d4a1a74786860b05f317ac680426d855a4e420bcc02502ee3cbc78c849f02f23bbc1338eaf0c4a09b40fdce9703f6382a136c02502ee3cbc1338eaf012a05d437d826d1d7e302439e8581175909b600586fb05621ecc1c342678016019c37d809f269a0adc1c28e9704be0e2c1c38261055207bc17a838d04621e9c45187cb058e4ffa0bcc02502ee3cbc24f809500ce070415580c50eea22943c987b502f24e0c75786250682505c12a8013030505e601281771e5e127c04a81c100ce0aac0628775114a1ed474b81791d5e18941a081f504a905e60bb8e97004a3cbc24f80950382019c15580c50aa215640bc8ebf013e0aac062877711261eac37892c704c209740f781ff1ce208c473f85e90bca0bdc136915482f3027c3ba88a50e7e1dcc451876702ee025403382ad2722096c12f8e1504c207bc01e80a708ca05e400c4177804a05dc17c861d04ce1f3407380ef06c64d223e6c2f9004a05dc30e82671de60a9405093bb0386025403380c50ee6228c41487cd1c164d2ca10941f1dd51f3601293bb012a070c17c81770c3a099c77982a500ce03143b988a31052002c15793030f9a466c9e94b1181424aa23e6ceeb24923b4a3bdc0c50c471dcc45188292841099e0e180950682099c15787cd0142099c0708475006e0abc15193bb00ce03148eb87790ef61c8444188570ff222141b8865705ea01cc2eb824084cf466c31180e701de4f0439082670d4a1a7437d86011a05188e1518b11261e188a954c54b0bb1475e38291d70142507c7924b11a776019c062877b10ae22143bc88830ff201cc954872106e20bd45888656a553002c98193bb23363c4ca068f249623175c121461d82ee2c4430e473b8bba3a6230ec1770c3a4aa407680e701de4d24918873aa5530be4012861d1de60a940bb919b01424eec0e1809500ce03143bb88930f564eb49fa94192552507e2538470a8334eec04a81c31de60a94a06c067018a1dcc451882928454fd67798ee71d1e1cf475c53ad804a4eec04a81c305f2187477982a500ce03143bb88930f561dcc451882902ee466c0059303275a4f4ea1092311dcd4eb69548f08a607028498152a9854a002c03386fb1d263bac0fa85eb07160bd411b461d804a05dc17c81c3012a0d04954861ca61f129c97052a98e424aa230ec61d01ce03bc9e0461d8546466c05093bb00ce03143b988a30eb618741dd8472a607129c08292bba83e11d2954c6fb176133161fe854b875a11ca17cc0250a960be49c183631d450be6012854b1de605dc05093bb0386025466282f901c20a5c15b82ad08ea4d2c7458eb7077617ac07693d31dc90be6662817701420be2779c22d1de533162a58177233600949dd81c3012a019c7598e831d460aa4662855525520c4a662c1771623028458843138f0e002c37d838b05ea495c71d83131d41152e0bb80a10a962c460708470938316ec11347cd81da03bc39dc5e1252e3af2311c7050ced18760338f131e06010c20f80808a9705dc01285550a964e0c9dd80950386019c9e280c50ef6215c4428eb30e42195c133c5d700e60284133823e8aab028400580e501da039c0778cc504be00a407184a71d7a4e44709454b804a05dc050854b05f21c8401293bb012a070c1aa923b00ce03143bd8857110a4a2474185eb0cad152e0508eb305f3097c133c03708e505de2ab80252776070c04a8f1d02ee099c75482f91dd20aec15892b116210be62ab82671d5205dc14b80d9004a3c742a585552776070c04a800b00ce1bc437d83410e42341430e86230e760abc75d80ed018a1de444187f906e20bd417c87cc8e7700942ab8f1d0e42099c754834102ee0a5c06c81c300163a440fa873b05ea0bf43e6c16528291cee03383710fee224c3d5823084cf00949dd8095038605dc14b80670aae0ab475d80ed01a64d347488f1d056e3ba439082670bbe3c6a133c0c50ef6215c442865682ef1cec01285571e3a152c2aa93bb03860254005806702ee3aa4152826713823ba495880c50eea1ddc3bc88a51126220c3da87ab0ff20d8c3e652b181da4c3a4e0cea90df60d0439089c3138245ae08180e284cf00942ab8f1d02ee3aa4152873b2776070c04a806704ce03140768ebb24623ba41a0872109523c1437d93691e3617746814267804a155c78e81771d520a9439d800b0df61ddc44987ab06063ba41c582f504ce3a441b1d2311c150c0e3bc88830ff212a478280db1e3a0a940e183410e420dc41b182f502c905de01285571e3a4eec0e1809522d605dc181516b81da039c75d93911c212c46748873d1d751f36152800b0df63a443e68ee907160bd413347cd9d2207d415281c3012a1bc41a08721049e09541b886390c462c42181c067013e4d3412f8e91005200dc0f781ff055239ec06280410ee639c445185d706064b2a39dc0250301099e033921c83031c14339417781b6035401285571e3a4eec0e180950016019c37d934d04be3a4401981ef055203143bb88930f5608c417a815f0716505417e8ee8804b33c40c08025012a019c78c817704ce0a5c15982bd057e0ae475f8e971dde3abc07681f503821cec78692b108d21f348b552b180ce031473887730bae228c8af875b1dfe4c84796473b893639c42f18f2c84cf05dc25681811e32) (ReplayFast.packedGroup 6 0x70403380c50eea22943da84b1096a3a642128ef69d3302540e08067018a1dd445287b50d3a12e435284b50c1612c406d8e991def3bdc7824e99812a070403380c50eea22943c9802500163a641a0818919ea041c08785eb02c2394274cc0950382019c06287b30bd60db217dc025012a019c17d934522ce3a647778e8b1dce070c03a919b1dd250a491d8ef3018a1dcc3ba88a3114a1d6c40c9431075a503ca16542980160acca1a8ef11d4610f41509388a2cf125c24992249d334d1417d802500163a6491d9439233602540e08067018a1dd44528819004a1bec8b3943b28520d0467d942b038202540128775114a1e4c1a08189020e01d40058161283550ee20b8075075a1032a15d3e7285550a63bc888310a6070401294290f6550e637d8f0d1e261c8467d8a2506823a9ca1bc2ad28693a660e080950016019c76982b300ea466ca1a8e990382009404a800b054e4e2421e8f1b1d6211f41a08e17135603dc071538980ce4e229ccc067018a1dcc451875b0102001c7384e999d3210f49cc8e82a86b027c12d942f85ae038a9a2c2fb004a025403386f10df612449a28eef1dce070c8cd84b71dd248ec77980c50eea22943c987b5103250c400a8017076a0edc0c4942f1d460d0c3128dbd04a21c6c31f847922a950ce23e8e0ca8634f9c751942f88fa09b4706542d80ce0024040542b8e423c62a14d3c71e323abc136847d1c294d1617d8067268a509625e8180a843009437d8f0d1e264fae3908bf6a68b07042488095096612dc7828e8f054e03143ba88a50f6a3bde15380cf01aa025423b847d1dee383c136805b1d4e4fac05842fb812a019c1f98495084a0bec769923b268a3bbc0e19388a68b0fcc17d8ed32476109424a8025012a05d40058067038203143ba87770ef2229444988830f26203c4298cc5020250840508475005600d407182ad02c24d12a10c7771126203c3ba88a510321a741f986a50c161254012809528421764a1292cb0bd6507e9f3941ea84f3a0c1368e02a84b1ddc449880f092a009434e83f30d4a182ca1085d91e633a6c2f18f30a8431bec1d983f91e323c743908db8998b0fcc1fe8403075a0ecc9e792cb1e390bee2128495012a019c17d8eef1d16070c662923b2711331624a809500ce12cc7748cc504a6178c7784cc5901e224c3bb80c508fa0a84180ce0d04da3a8a17dc425092a0fcc25e80950016019c0e08301247612ec0628cc505f6036c06a8161283300d423942fb812a070403380c50ef2220c4298775114a1e4c07080d5004a05d49a2940305f6097c28d81ef0b0238e2662c7771126203c06a8425092a019c66243018382038406d80d5092a025400580670602506406282a3054e3a5c741851b04be38e40198160a833109424a9166860312cc0e08425092a02540339419018a0a8c1538301283f3a0c136847d1c05506603387750eee22944498793101e505c1fe4e4f9c9e178c74b851b1c71393e796851b1c9d505e0e08025012a00541d9818906820c029e0c0c524ea055a012c0250df6002c9e08590a81b1a9434e86fb052e3bb29ffc3ad07664f3c78a53f58b363baa9ebc31f07154f4e2cd92311dd54f3e0508474a40b481407153c1804a12e42558180a75b0a7c1548e84a72312ac25a8f08a69701cc15780e2a693166c75e52f18b364b4e709826d1d554aa6759826d1c313b4e352869d0df63b4a0fcc7b503f14a9615e9286a5371a9434e86fb056619a495a86069e2f3c5c2c8526ba62a3c461578f10a493019c9524177838202540bb51d780ce1bec9694f17896a12e47894eff8852109478b85971e2907e61a082a3012a1bc437d85590aa218940fc4ed385663bb274ac4ab09723c92746c0a1096211c2681d3831a0639fe00592929a0712aca108eaa9813027c3ba88a50e7e1dcc451875b012a019c12f8021006607bc0ff8e6f00820064040810b0852107c7108e9518ae3a324dac09f00ce002c37d85eb0b22038412f81ef1ce11606033858093630aac04a81c100ce03143bb8893101e002c37d8ea91d0626c46148ea69363002c37d85eb04a63aac3e6c4ab0b211ece3bb88930f563acc04f934d1d360d5491d800b00ce4f5c15681f104be08c4014803305ea0bf40af8e508c3b0bf462545e987e6126c24a8ea91e4e3c522f2c29d054e3a122aac7050572464c33d44658df6002c0bc430187e63aa4793830083f71bec0bcc4b90b2105de08782fd25d90096012817702f2466c78684650aaa152c77781fb253649aa0fdcf2f03f60a94251809500ce07d42c0c5eb1ce1152e2aa809503820d042a5455581ce03bc9e7454b8142152c978941f1e3d152e8cd8f2f1e1a128c1528067018a1ddc449880f0f561554039877911061fe43ba88a50f6a002c15793031e3e152c2ec85d7047e090c0f782f504aa19241b8454b8142152a2aacf2f054a3c3400580670d4a1a7474b860b03ea17ac11b89b105ea0bf40b28e4c88cb00940bb8f2f02f2466c78684a301420254757934d1d2e0aa42f5855504ce3bbc0e084648aab05dc757817901da15541568ebe88cb11948cd836d1e1911968cd8f0d083e109477f846f1e3d05e601281771e5e002c352869d1e3205e407280ed01ce03bc75f8e151e3e48c404d8eef04da3abc3128341136a119415780e309523c343008f2d0bba3402232cf2f1d2e))) (q (ReplayFast.packedGroup 6 0xabc9c18025012a002c03381110a964f8c0628775114a206408987d3012a019c00a9383055e0ed4088854b27c60314039802500161bec38d834119f626ac390862381c60414792454b8586019c37d86690cde47cc2eb8eeb27fe3c8c151842b254504461da801527060254033811106064f8c062854b1dd612ac777454b8eea229440c83b5060600549c18025012a340c2a584ab09623a541db8f14860712e42568f1e82230ed400a82af2706009404a800b00ce188c9f180c50eea229440c811102273a8c7758ef326060edc7744111812a019c0628775114a1ed43c98579019e0ed400a82af00e6009400586f10df61c6c1a08cf719f64ea40c481870e421c7c781801302260444792846f049e0c0c31c86271cf91c6e3bc888310a600949e387b28c47025437886fb096612b478a8eeb1a5a3aaa1dac00b0df6188c1da92310b221f321dad2310c46005415780950016019c38d9411018a1dcc4518829076a1d9c7868eef256a3b9a718ce311dd13c369c1802500161bec2c8876f9e1a3abc797919b06821dbc78c4767a54a49ac78643b5812a019c3118015055e1c6ca0880c50eea229440c8773114620a49c180250de21bec3b391d71d463bcc773919b076a3ba23b3c6231e22005238dc623002a4e0c012809500ce1d9c38d93e3018a1dd445288190fa63a8c77983b725c23ba23e9c775114a206400a938300161bec2c8854b804a02547978eaf0a960edc78c471b802a0abc9c18e7f1dde009475787d306821c6c78c47678c460054157938300e6009404a80670ece4f8c0628775114a20648eb8ea31de60edc77480a12799475e3118015055e4e0c039802502ea002c37d810101c626ac514872127351d9e3118015055e01cc00587670202038c04d80a127ee38323b3c015055e188c37d86690bae01cc01280950016019c08080e3014226ac514876706ce031238dc9ab08e1188e9188622876f0ecc9f343b58c4a50c467b8dbd076a0edc1a1871b08f211ec8aa46238c465092750ceaf096a3a9a681d3831d5e1dcc45188291a05188e00a9383004a025403386f10df612e425984b70f9a188c7738ea71e1a3c14696c341054633dc67d80c50c3e189c38f8775114a1e4c0c3940f03111f360e081c31ddd188e04a80670c4603143e68d2d05463b1a696c01527063a843e6c4b9002a0abc9c18073004a02540338623018a197412183150f9a475c1518d2d1c85475e71d8d2d8a362f8a3e6ceef05463aba3b3c7771126203c3ba88a50f26094c2ec94171dd10056918801484cf099c75742fba4e203120cdc2a124390056012800b05f6066c7758105002a124433793271a5a493a00ac2fb03363bac00586fb002a1f34777401585f6066c77581051d16009404a800b00ce1bc437d81c30ece19bc91d8ef3018a1dd445287930f6a20646968ee700ea466c7748e3101c60ab475181f50c4a4f9c67b8dbd04a200541da83b706861c6c31f81851cfb15c48aa4e31813e4fc450e4d2d9de63a2c352869d07e617ac3058a17143236dc67a80e3055a3a8c167824918a51d9e17d819b1dd63a2c04a8067094e12a42568ee91dce48ec77983b30bd603143bb8893101e0ffc2158ef083370bec012800b0df6066c24885910ecd26c624892e124d11d9e248876727763cbc251849f27f650e23b3c4911da6466c3378f1f093a3c520cdc19b05f639fc01286a50d3a1bec06a80e1095612d425c84b11d2a4e447498f150c1617ac6db8cf51b7218941ac89b11a5a1cee16a825a8337070417d8025012a002c37d873b0ece066c74b8e931d361c840828cfb144a28a407183412729066e0e0809500ce0bec39d8767247603143bc888310a6009437d819b233638c473e834119ee4f2c67d4e7d80ea002c73e8e999e3e3abc08293449cfb070401293c69c63070404a8067018a1dd445287b50f26009479287b3020a0d040fa89ab030e093c052819704c202cc70c419ba476009400586a50d3a1bec3059439033617ac50b8cf51b720d0439094371d5d066e3ba88a50f6a1e4c0e08025012a1bc437d8f2f0f660d040fa8cf719f6061c0c4824f19ea1c7c08581130222098431c85e722aa38d40cd920d1c311d9e0058ed3056601d433794351d263aac15381f523ad1cee0e082fb004a025403386fb01aa038474c923b018a1dcc45187670eb61ceca1084a91e3e3c943908cfb06823aac969937d04be096c01e8e7d004200cc13093df014e04b40cb813f1c611cee01286a50d3a1bec1f9860b253a3a5c74d87210e7636e294ec1c1012a019c062877711261eac07080d5004a1beca1685eb19ea36e41a083650e423abc94e8236a85b070404a8067018a1dd44528793004a002c37886fb1e5e3c943d984a706060d04a15ccf7285333ec0c381890c3e507e313871f281f15c4089811122a93a660e082fb012a019c25984ad096e3c547498f0907660a9c06287771126203c74c83ff08563c8a74cc5e31e450bee17d8e99092239fa74cce991d160bec00586fb0b22009404a84b5097212c47738ef31dd217ac1d982532862203445288189d330bec0058e990922125424c84932536482274cc2fb00161bec74c8590a68b027c15680e2998b019c2128cc49def0d044d54e9983820bec012809500ce12d425c84b1247603143ba88a510323a647478e911d360ecca0f4e99812a) (q (ReplayFast.packedGroup 6 0x36e43908e9884cf009400a80ed01ce03bc08881130d4a1a7437d84a90c1650842f58db904ce1c842158f2c84cf13146ae41139d7a3bac79292d306821d9c67b8f1f0c4a3c54258862282230444256866f002a03b4005802501de099c6818eb68223005407780e701da009475e8eeb1a064b4a00ac02500160054089849101861194088822d1c1617a43a084a3249e0c4ca03411188ca044c24887d3002a009400586fb057e0e1c1c5838d05ea24d40888cf11c2e030c2cd8c7d071e4bbc74b4c7d9d76127475f49358922002c1338369126a33c4754849d25091196089849100161bec232925313631644777446588ca0d040128ba6934f099460d4819a77231f2232c113001611949dd87412432128c24f881924491d0608987d31e4a127c4d8919b1e2917a69468ec288cb044c00a800b06d217a43a2849d08ca3aba2f4c4a10bd23a34757436989221552133cebd1d3a0ae48c94113802a00941b481131c0608b47058f0304ce0c4e03380770d4a1a7437d8ba717ee2fcc32482490c4a4c1c5f84267802a044c7018e0b1e0608b41b487d3004a02540ba800b00ce1a9434e86fb126a099c9278e8317ee2fcc3248bf10c160fcc3a292ad24be03143a092c684cf1f4c1b48113126a00547018e0b1e0608b404a806709560c4c06281c304cd0c4e00586fb022603841c582f5070e0e343e98369126a12a425580151c06382c781877711260c4c71889a71d1d38c60338e30926b3aac15b89349c07044c00a802500160afc9fe84ad1c06385e039895122d5380e37d8113057e005400583691c060a6470b93fd070e0e3404a80670b363a5c0e193aa9c2f0da4701829900161bec0898e0f857e0e2c17a8387071a0e3e033838e9c07002c37d8113057e0e2c17a83690fa600540338935095a33c49278eb11c064a1c18f92931d4e10ac7864e0386d2002c00a87d302260afc49a84ad249e1bec33485d719e23aa41c582f5012a05d403386a50d3a3a0c2cd860724fe0bec956926c926b002c37d838b05ea0e1c1c680671d56027c9a6838504be3a4c13081ef05364912089ce030fa63c9c04a806706d200540899383276603143ba88a50f6a1e4c37d82bd23e624d477584ad0cd24a942eb8ee7241e3bc249ac2bd00e60054012809500161bec1a089ab0312004c127826527fa12b4678866901c624d42eb80f91c2e4a940be8e0ea3e70af49c186fb1d5612b433492a50bae3a9c9078eb09cdf4bcc74d41138226380e00a92d4981307bc12e8261258d269e07084a718120ecc74841138fa63c9c00a809500ce39bc08993d1018a1dcc451875b134e380c7738e8b03ea49248af8ee526423bc2701c09500ce03143ba88a50f6a1e4c1b480250df60d0467d89ab0312061c0098197049e098413282631c06475e03380c50eee224c3d5877311461f2c99549a78fa63c9c04a8067002a044c9e880c50eee224c3d5877311461f2c1b480251d263bac90e82f527720b32089c7d31e4e39bc08980150016269c2aa8ea2934f269c3e98f271cde044c1b48015053a47cc8eb8eb1087e168c7564f2783824fd43e64e6f9e4e481c00a93d106d2009404a8067018a1dd445287930f6a49c47458341135606240c38013032e093c130826504c6380e70192c11cdd49c63bb88930f561dcc45187cb00ce487494c82f50bc60b349dc8ef0a40f1f4c0128d031dd53c9e1f98369134e12b4793940d1d4607048eb842b1d61269e1b487d31d263aac77582a7013e0ae412f825b038207bc130920686d31f4c00a802500163af44d383691d863ad475c928b24d712a49278e9d24af18945f9524f856e464a75ace0b1d0a3b0c352869d07e617ac3058bf086d3269c3e980151d7a025400580670df612b415f9193071619a474e82f50bae3ad41b48e850b360a8475f81c305f53ad600582bf095a1bec334838b0d4a1a741f9860706223ad24d3c01525aa005475b81c1249e4e0c4d3524f8fa6005475e84ad1d6e070401280950016019c37886fb0bca03143ba88a50f26493c94585551cfe3a749c2942b1d7d493e00a8eb703821f4c75e83f31e4e269e4d38e9ca4130d0417e8c6ca40f025403380c50eee224c3d58025242a08c417a93b8a3e7002c2aa4d2d8e4217ac6dc49a7812a019c00a93d1018a1dd44528793048e00940059385134e0624083810f1a59475e04a8067018a1ddc44987ab0eea22943c9877311461f2c3ad80251d063a8c0408005000e0624118835705993c4675f851b1c793c361f98eaf1d5238ec1d992570a361e3440a83fc9e0748ec9d6822c9c63038406a825f04b607bc13092449a5b058471e4d0386822e9a3e9c4bd02234ff400ac02500161bec161801500e64e0c157811109220ed43e983691a063bcc24f8623020a038c514864f1439340e9dd802500161dbc40cd2b513611f4e1da8491055e0fcc24d8623260619bc9344623a5c23c521dac491092a12642499209254a481a088c3b50222070491893d30f9904469188111076a0054157938300e60b0c012800b0f660da440c8f0d0c461f4a40cceeb1de604149818e3101c5188e1a087671356188a3e9c6fb1d663a8c7558721020a28a407147b3a722044c2a5871b0f661d9c3b747b39dd612a477347678df60d043908cfa8e37044c79284a91e25152e75584a91d4d044e25684b71e11044691883b5002a) (ReplayFast.packedGroup 6 0x12a47314e9581c2035400a8191001612ac74a84b11cce3c540ca86250066097c75545818d3a02c435283f30c1620a4070801500161bec2c093031e4a399c7498f1f0bd64c743908e4b1d6b146c6d64581802a0444058923b01c203540c8800b0d521a742c0931d032a0cb40198107022e097c74c80e706061f4c312924b1c210c0e34e86a507e6182c75785e90605160624880e101aa00540c88e6d1caa3994989809904da097c6ff81ef01ce160274cc491002a06440338e4f012e03143bb88930f0e39bc3128e911c922c447174e6f80ce394471a8b111d35393e24880e101aa019c03b84651d0638ec04c82fd018a49d497f4e17884a03bc24880e101aa019c01284651c9238bc04b803f02d24842414c0b12849188e07080d500160654019825f022e041c98e801503221aa434e832d105212c43118e03838a39447248db98c4a38ea311d3c501de124400a819100ce188c2f48097018a1ddc44987871cde019c2f58e511c6a2c4617e92fc8c470fcc34e86a50c1603bc24880e101aa019c37d80251e3a3a442328e491c5e07d404b862290530fcc06a800b032a00d425e847309751f4e9258e188ca3005408883f30d3a1a9430593c500ce1bec7978eaf1d2e393471980970bd607d4311c2fd02d2194465e45e99d6617ac74143038df63acc7418e3b0e420bf465e4113802a39b472a85eb07e61a74352860b055603bc25e849100ce1bec08884bb1cd21c8451a80c50eee224c4078b108163005400582b30cde285c0588e5f1dd602740ca8027076a00549108e5f013a002c0ca81171c5605a498d8067092212cc25c84b71dd23bbc77383b30fa502c633782b3002a002c05888290162005400583670bd20c0c7698113256a459a089c6fb056602c433485d7022619bc50b80150016019c354869d1da601d495a9435235e044440c832d263a395415393a48bd30fcc1818ed286cf027404d80a11bfe11f47324303801631f2058c1130cde285c00a800b0df6035424884b3097204442f480b11cce0c0c78a931d032a026472581070a36368467583670c4517a600a84b9022212dc24880db01aa19bc50b82b30016019c2f48e63012e0a8c98e8195018a391c08381170eee38b444981690f0e05546dc82fd1d1d02c600a84b9022212cc24880d5022619bc50b82b300161bec05884651cca3c6404b82a3263a065472481070a363684675862386ca4bb2058c6232706005425c81110922036c06a866f142e0acc005806701624c740ca8033020e045c11f85d704a6009440882a311063abc71d8e230f1224d628d93d4816302643119383084a005425c81110922033c06a866f142e0acc0338e570546031423b847d0ee639846ff88a300b602c43ad82d526ae0202311c01509720444259849101aa19bc50b82b3001624d474884651cca3c6415380970c4524d600a84b90222124406a82b3001624d498e81950066097c70182a31c270a9c7414e0387660264212866f142e019c01280c50eee224c4078e4f07f924d600a84b9022212443378a171caa0a9c012846b8bc639aa089c66f142e0acc00a800b0226397c775809d032a009c1da80152442397c04e800b032a045c7158169263606440338491096612e425b8ee91dde24d477341138cde285c1598015001611ac08988299cce11c604e8195004e0ed608080e2822719bc50b846b002a002c2388113254a398c04e8c7c822719bc50b846b1da6466c23883b50546025c00a800b253604448b381131e3610f49c444718cde285c23583b50546025c00a8067092a39fc08880c502261dcc4518829284639a478c809d08e1285e00a800b01ce03bc709924b1ccd11ae00a84b9022212dc259849101b603541da82a3012e019c062877711261e1c2358a171b73005400580671cc64c740ca8e470066041c08b8e2d02d2055417a9342942f005400580670226399478c931d032a392408381170a364f54717446b876a025c1518015097204442488067018a1dd4452873f096e12cc06a8741012e00540c8800b00ce398c7478f05032a07d42358107022e006401f8e2c8e83005425c81110966124406a800b0226399478c8e910c474c740ca8e49020e0bf49f943b58cde0acc00a800b0c461d049c18eab1cae0ed404e8a1718fb04049a54a17802a395c98e8e3b013a002c0ca81171c4605a401f819100ce12cc25c84b708ca3abc2f4893588d61f4e212851b00fe0ff43a7d2370eb50c4e00a800b1cbe3a8c04e83128e83188c159801500161d04769807507e650d43a28eab1d063ac404c8493054e10f495a811127111d0615980d50966044c232462381ce03bc96945e9802a002c73183131d4d119600a800b1cca3aa4189d2910329044e00a8467032104460e281c91c9a4c74734402580ce02643a78252802b002c012801501ca03b407781110226178475e809b252e4ac4133822d1d6a49ac75c4267857e12b49119204822748c4088c267004a005407680e701de044408983131c1a3bcc94b92571dd10e3e7458ef30d4a1a743058ee70bd636da189c0251a06099e012801501da03bc08886fb04ce4d2475b8ec327d63afa133c025002a039c07781110df64aa4978830104ce4e0c9f58eae84cf0054073942701de4bc408892a90016009437d8267062650e403a93eb1d310c4e352869d0df60fcc2f5860b142e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0ca8117263a4f141f9926900ce19442a58ea91c9238bc04b803f02d203143b988a30eb63bfc03f454b80161bec2c893c500ce0264062877311461d6c00a8191263a02740058195022e12ac74a854b08fa18943e946518b0202740058195022e041c98e83f324d200540c880670ca20264062877711261e1c41489350c4a500c9ea8e34926b019c71189351d5d20a66dc8e508ca3019c7548e491c5e3c6404b81690a364f02181cebb1d3a189476141af8162009400a923b035e0c0c0888a170c463a52181c025016248ec0d7809d0016065408b810700664c742f086fb06261644058923b004a06bc04e931d0bc2002c0ca8033020e045c18983f324d2019c4da80c50eee224c3c388290162009491d81af263a26d404e800b032a041c354869d065a17841f9926906061944991877b84c21dea4dac69d07e61a9430580991e3a392478c92cb0a3628123bdc067258d194675d93a31c7a3c4404c92ec860706bc04e931d0bc2002c0ca8033020e045c18983f324d2019c3bd83030e36025c0fa92cb1ce10c4e070825f1d3106be1f9869d0d4a182c93480150e0a39b42c08e651caa06bc9378110835f17ac04c80151cb203b437d89b51cd21c8460240b1804a005400580b1062606bc03993fd057a4a94731809d22d506be0588a170162002c37d8591035d15565ba8b7306b22e1a0d7c0250162155404e931d001617840ca8027022e387415c85e500ce194474181af1c72388474b809702d24bbc92c4651804a02c41898555013a4c7400585e1032a009c08b8e1d057200d42f28651146610547268a349467391c5198e2c9c9b07d404b80670bae492494c849d0f5e3934719885705fa05a49404e1d8016385e38280e3020619ea328ce23146638ea2aac5e5002a002c37d8e651caa164400a800b0aaa395c0fa81910c3e189c04c8e5901da019c37886fb022239a493d8e71018a475c3bb88930f564b1c90e82490d960bdc67d85538aa615248aa4313816200940058651013a0654013831327fa0af48b543138162194498e8a17004a178404e800b032a045c2f2831305721dec662ce91146b39247178a3385fa05a46254a17802a002c37d859102211786005924b0bc11dee1d9849b0132179404e800b032a045c083931d00ce03143b987750eee228c45288930eb61cfc3c387ab08e21dec414ce391c424bac9ea477b813a002c0ca8117020e4c7403381f5003200fc70e82fd243911c604e800b032a045c98e8e231c7611c474146518162009400a86fb1cb2399414e80990ca24ff415e86690bae39ac0be859b0221194601280151cb2002c37d8591002a395404c829d022239a47958e6a86270fcc352869d0df63bb2058c025002a002c03380d501b6038424884ad097212dc50b811101624c740ca8033020e045c12f874106263c147238e2d013205a406287730eee228c449875b0f0e4b3c0aa93c31d1d0c4e01280e101aa002c05881950066097c3a08117263a005425c8111095a036c189823f0bae19423a0d3d127663a72328ce171e463aac78a8ebd012e05f22a5ca1700ce388c71d8eab007e5012238c169259d0c4e01285e5002a12e408884ad142e038406a800b01620654019825f263a041c08b8e4f012e1aa434e832d245e1d040f488188163005425c8111095a285c25b849100ce39647328e671cc60a7404c877a804b00540c8800b00ce02c40128e5f24423bcc04e8195263600d408b8e2b02d20c4c04b82a50c4a3ba48cd84751dce124425384b1142e3bac7778425038e4842189c02506260ab475140258162002c2a5802527060abc23892e10b0100962a580150016009432880a1233611d473180350329194601280b12476152c00586a90d3a1bec328931d08e20cb42c882ad263a00540c886fb02221c6c3c48745244a3a44724872105fa31dc12482cf182d1e2604e800b032a045c083931d002a06440338099093e18947418e231c7605a417e81550f12220c3bc80c501ce492c702471b802a044404e800b032a045c083931d00ce3acc7978e6f012e4eec3c488830ef21c6c0624651802a002c731858100ea50da012c54b00161bec2c8869d01621a941f9860b2476152c00a800b00ce1bec088802508c2028423a8035075a0eec8fa8e611cda39a4961841f09461c841ff8a35101e224c3bb80c501ce285c94b8dfe804b1a7405886a507e6182c91d854b002a064400586a90df649a40128651263a11c419682ad0606025c414862525963c6472487211d6920a604e800b032a041c98e801502223944a018e9b05fa4bb438dc0e70fa5194634e86a507e6182c00a800b0df6399c7368e551cd2160408287210bd6027c1568a3301c5009605883f324d20054088923b0a96064400580670d521a740778025013a4c740ca8471065a041c08b82ad0606194404b80c50eee224c4078787198a39bc28d9266804b03bc1f99269002a39b472a8e650bd600922c0c01527d1152e00a819100160384414858127063ae438d854b0c4a3c0c78284a91e293ae607080db01624e0c75c80d500160654019823f0d4a1a741f986009de3025c9764eb9802a06440058e671cda4c0c9894581802a20a474a811101c203540588191001648ec2c0871b1d724c740ca8033020e045c12f854b0c4a3bc4781d19b26063c22778ce99142e12a47824eb99cce) (q (ReplayFast.packedGroup 6 0x2fe33780bf1d5506be0758e050227013c90f40bf9d52002c6e9847708fa3a947028055243d02c605882a305423a2a058ce131d45009676785571db50056127801303ea062474885571d2d002e012801500164e0c058846b249648fc05f926112ba380205fc015004a11ac705800b0162027415d8073245e1bec1c3838b03ca038c25c831f022638f40e38ebe816300941d68015804a002c0d780a1002a4c740ca803508ea03849664015835e02840588113016e02fc012801500161bec72a8e59045a395c15b83870716097c1c682f5006e38c423a422d8162005472c8e55035e466c73184610226030405b80bf004a064403386a50d3a099c116860b258649445c09299247e1d2c94b84251ccd099e08980b7017e009400586fb1c1d06be012800b035e02740ca8033251e06bc04e800b032a007c01980b1004a00540c882670606492c91f926104463802169c8830f01099e012931d057e4b320d7c0b1022602dc05f8025002a002c03386fb1caa39640d7809f070a0adc12f8261070e0e2c0f782d2835f005408980b7017e009400586fb0b02383c72b411789723b4a089c025022606bc08b846b19e2382a0d7c2670049045e08980a1001606bc0ca803508ea038408b41af822602c48cd8025002a019c352869d1caa398c72c829b035e08b430584a30bd64e944ac9246822700940898267862648c42f04113804a044c00586fb05760e1c9c1840d08ca0274917846b1c16079413393fc88cb009400a8e5705324d42206c0250226002c37d82bb070e01cc033840d013a48bc0ca930d020e0794071849108e2031404b809908c911c6012800b0df60aec1c5831105ea019c3bb88930f0e11c4714815488e3009400586fb05760e2c1888015117511ae9188024881b009408983ad80161bec15d838b0622005472e4113804a1aa434e811306264c742f0936f264a0e74194431381da009400a935082270094089829706264c749664313804a002c37d8297070e005472a829b197e3962089c0250016044c04e819500664a3c18980b1004a00540c8806700ee1bec1d6822d0606128c24f864b0c9e1d145d8824925650eb61898491022602740058195004e009405882bf1c2d0c4e0898025022e0adc189809701323aa2189c015032202c40128113022e0adc15f8303045a019c062877311461d6c23886250e7a3a4208bd31d259a0092089c0b1002a39647328e55022612742498e690b36399a089c0151cca0264012800b00ce1bec06292470eee160472b8893057e1eac962838a8163009400a800b0d521a7437d82b1070e0e2c1ce88430651009600a800b0162397c04e8195006a00942398ee8804b005405892211cbe02740058195022e38ac0b48107004e00cc01285e1032202640898e8b27063a8c3a086251de60af41d68313038e4c54777431380ce0c4c06243ad8922126c9528ee68627019c3bb88930f0e4f0c0aa4113802a02c49108e5f0016044c0e38eef27ea492ca194113804a02c475b80152442397c04e800b032a045c71581690bc24b3c3ad88a30ee60a6c04c80670df60314248849d136102c6012801500161bec058811300e64e0c3a08cf10626466c050801500161c141d68e63032a00d498543ad8142002c23583ad283206521d6c0150016019c37d8e591c6e499473680ed094603143bb8893101e10349e783ad0776398420f83fd0a361644734446b801610349e7803502c110363829308822702c400a800b0df6044c189d2390221044e01285e50162466c0508461002a002c089928b1cc63a3c076931d032a045c5194113804a02c42f281af0142002c354869d0df6044c98e8195065a00d423a8623094e12c47258e931e4a3c7c17e87210a3632ba089c5e5035e118400a80671cda396472a92c3094603b408993cf0776398420f93990e96003c1194113802a129c25881131ccd06be8cd80150016019c25993f9279e00d41dd91f51cc239647318e551cae010c20f80ed01021d6c45187a708d64a62058c015032202c418993830b024c7470180b106264e0c2c0809d0016065408b8107006a00cc01285e1263a4f140d780670df6152c7828e491c5e3aa401f8169012e103406284912776164478c440d80e6019c3b987771146224c3ad878700fe055420b82f50819152e05883132706160404e800b032a045c0838035006600942f0931d278a06bc03386fb0132152c0628491093a127c90d454b802a06449c1882900e6019c03b87730eee228c449875b0f0e152c3128ea71c464bfc01f816905ea01fc20b840d847a0384206454b8ee6228c3ad80671c6a00fc3c44313835e02c4012801500161bec91d854b263a0c4c0e281111852391a189c025016206bc91d854b013a002c0ca81170bc24c7466280b1247600940d7854b013a4c742f0800b032a00cc08381170626194438d849d093e124c90c8f248e374c8c04c809d0016065408b81070bc24c7403380c50eee224c3c3877b0e351e260b4807c8ef702643bd471b80ce38f47128b111d0919463c48e7f0e35152e00a800b1cda160472c8e651cc6395404c849f0a964ad4088454b81da027c00a8067018a1dcc3bb88a311261f2c3d5854b1c6e0bf460482308a9703b404f854b0066097413082ca8a97002c03a8160835f02c40128015032206bc9c18581263a17847018581013a) (ReplayFast.packedGroup 6 0x13c8ce40478112037406886a90d3a099c0238e91035e0cb472482fd071e3c74352869d0df60d0463b8c730c92180c638404781120744354869d035e0cb4133804707e6022406e80d10d4a0d9c12f803703020cfc301915c867f002c37d8dd11b9637d48b18def05fa0cfa1b3c367068211ac1d643679d663a0c71d82fd06cd0eb66398c6d0c4a504a133c089037a037c06e80d10d521a7437d86690bae099c74881cd065a392417e838f06c6074478c438f9d52096c16a93ef17150d8e17e810f054e01ac37d834103ea31b463b82370afa11c43d742678112037406886a90d3a06bc196826704da096c16a881903a2155c06e80df0df619a42eb866f012a06f41b18e1508ca4e9c74b8f1f00d20a9c07582fa84cf02240e886a90d3a06bc196866f008e0fcc0448267071e20649448465068210321c7c1df05aa502a133c363067a0d04206846505fa099a19eceab060311f470241af839a0222023c0950112037c94f8ed324d206bc7748e8b1de63b9c99683b30bd60734721810f067a1894751830126fa39e402380190e7e2294406929524150cf606f8ed3071e155c0e88eee835f1a7404480df1da61a9430580dd01a21aa437d81af1d223c7496581cd067906be04481d10112037c76980cb01ba035c06881af075a045c0bf825e867b0cb472482fd18e232f41a083591d521cec6404267a7ca206208bc2671d5d0226044800b0bc2376a044c33d0112027c156825f00521c1408b86730bd3041425480e28bc3022404f82ad08ea097a2c0c4d722ad045e044809f055a097c014826d067a045c07e817e822f002c6f28117075a154e082854b8956038a23ac0fd05f10eb634e86a50c16002c37d8dd11bea378c8b18d2d1bdd0cf604483ad096e0cf21d6c09f055a097c0149434867b19bc044809f055a097c1368ed3019e0be419e43639c9611f46fe433d8016045c6f242f9805205fe0108086822f002c058cde908fa371a044c6a50d3a022405893e903821f347748e8b1d463bcc95a86250c163b9c1c785eb02fe3402058c1171cbe02c408841178f9a02c695a81168113002c04480b127d20cf417c8075075a376c76380fd07520d8c0f643ad8d521a7419686fb06820eb47488e491e3a0bf463b872118523c62238c8570f16056a1d6c34107e61aa434e832d075a11c423a8cf71052189417e8e9a88eb0fcc1d686fb0b221192238c6a90d3a0cb41f984b508d711943b788190ece0ea477144658aae505417e8e96875b0d0437d8c6d18e6155c3128f171e5d0be619e80b127d21a7400586a50c160be46ed8ee91d163b9c779806f01fa17ac31283ad071d0be634e80b10d4a182c19e93e90d520224196834105f23a447248f1d25960bf463842f9867a02c49f486a90d3a0224196834105f210362068c6c85f31a74352860b05f23a6c3128c831d120ea466542f985fa391c728882905f10cf605893e90d521a74044832d0df63a8c7548e831c763acc17e833d07e630a41b3c6fb1d5e4a2419fc72119690cf675986a50d3a1bc437d8ea70c1617a46388cb3197a32ec19f85590aa21c74310861b22a902c6354869d01120cb400582b30cde02c472f8e651b9a395c733806f01fa0cf425b836701c50cf672a8e3705fa0644313861f0de21bec08b8e631cd2146c6578c6b194a1c7c19e855281630224058846500ea12dc95a866f05661aa434e832d060603f4071809b08d63ba4a198eea88d70d044c589ab1372505423382fd1d211196354869d065a045c2328ee91dce3bbc721851b0aae2f8a232c117068211aca0a84651d223c1478c82fd0a3631aa235c81918da33ac1d48a9502a63902232d4150aae3a5c17e840d88ce31ca181c6a90d3a0cb40058dd11b96376c8b1920881630acc354869d065a002c6e98ea31d523a0c71d806f01fa0bf405884b701c626542338990816338ec08b8ea71d5e146c2ab8ca48113022405893e90606061a189c31322f10eb6680817b16da0d8e9558086835f0d0437d81af0c4a34143908362835f1a74352860b1e263cbc2ab83410ece3cc467a418780161a9434e8dd11bb637946fa83410c4a33dc8b192b50c160be46f140b1811201c400582b3020202c476980e3256a0c0c6e6800b22c63bdc6ed40b1801602c41818dcc817f06bc0af40b18972002c05f80b1060637ba05fc00b06063792058c0890162499405f88a50f520c0c0c34313a55647da181c07102c206be00f91f6830f12dc94f8071001637446f181f502ca0bd411b85e31be502fe3378071017e061c775847d022638320c3c4b90f6a1e4c2ab86f10df60d0400a8cfb19ee06240c38639283d02fe3da87930aae002c37886fb1ba2376c0fa834128520952044c071016249940058dd31d52395c741806b017e3acc24f8089045a03140d7800b1ba603f472b80710e0e3abc133808d08960c0a116c6fb0ef2220c42992db1d523acc24f8e571cee3a8a044c00b1ba63aa4759849f1d0601ac03880b1045a031404481af8b3606bc75540898016374c07e8ea900e21c1c757855704ce0fcc25487b301d638140278089060711342d242679d661a9434e8ea70c1617a4643422d8016374c759849f1d0601ac07e8ea300e21ddc3bc88931106203c429822d1d420ecc2f483ff082e022400f8160845b127c73b408f80aa023a05fc071017d0796071802d02c1))) (q (ReplayFast.packedGroup 6 0x16420bcc49b09263c22089d2f904a9011e25b92a4802b0054023817f27d2002c1168dcc822307440bc4047802a399404c80471cbe39542f281111cb2002c6e687090df61c140d7822d1ca6395c14682630aa9044672f81111cb201ac734927b00163734037838d035e394c19f81131bfd059604f9152802b011c38280151dd2061c9378164830f05940bfc1d103f5059677785570016376c0d7822d1d6e39e438487051d460a341318b7c811301bc029808a802b0224023870524de0052085c5590aa2455200ac089008e002c00a8de51e3a3c64390822d001637940d7817e802b059404480470016061c0ef8015021637bc116c0fb00de027c0d7822d010d042e24f85e503821aa434e86fb0aae1c8440c8a25065a0734189809500160c0c07a81ed032e06cc6e48587021621640c287fd0f350c0e37d8a2325f60c0a08bc88310a6161a00ac0470112077c0b281870d521a7413681171d5e11441a08625071e0d8c67b8c83067a005208bc047011205940c386a90d3a155c3b388191d06045c19ec1cd065909b60058dd322c61d9c6f741df83be10320c3c5e50382025400586a90d3a37d474d8f2f00de01ac2ab8819035e0bd41968e81039a45e40f8819704621ebc42b8799277e06120b2c089008e17940e0809500160e340b28de51d223aec78c806f035e01ac9dd8e7b067e044c708417f9cf63aec38486fb0e0a3aa414683411c890596023838d0112002c37d818704da05fc6e88e9700de155c3908a23022605920bfc26d071a01ac0b283ad0016458c6f787210df62fda0b2c49f03be027c2f281c1012a1c24382833d01b2033406e8165035e0a540bf825c867f09ac074921482cb002c6f792fb0e4203143bc88830ff20dbc17a8165067d09b60ef838d0bca070404a800b1bea3cbc03781af277609b40898e1884db3a04074826b06d1077e04f800b1baa03ec0d781df045b0084027936504b9077e00591731ba9061e0238089001610342318187022e37447418e9708a20e3c00a8766830f011c38480890d521a7438280cb039a077c196826d067e06bc14692ae822f011c044840d08c6127c354869d045a045c19683ad067d045e24f822d01ea026c0448047058201c40718117030e0d043128451002a33da08bc00b1ba6045c2548450845b01ac023840d011217940e0809500160e3c7028dd3022e03a422884a9045a0312231c00b0e121c146fa8eb327363cbc0d78557051a3a041318c1a881b002c6ea8e9d0c4211421b4ce9b00d648521b1ccc71996155c3128f2e867b027c3848705247a096a181c587018a4cf4429424f868202543da81f9049e099470c4089867a1c140238089013e0ae412f81ef006e00a42f286a90d4a1a7437d80df039a19a419685d7060607440e6800b1ba2458c6f78dcb00d64ee4119810f05fa319a19ec7050e12011c044809f0572096c12f81ff052a03d401480210bca070404a836901c612b425b929f067a487c15c809f04b6098493192c6867b002c90f8dd4860719ec8ad860681130704354869d0df6022406e80df0cd2175c1818e911d5207340e8832d1c920d8c78c43038df6022406f80dd0cd2032c06b80470d521a9434e8705039a0744196826d067a1034181433d83a207342eb85e51d063abc71d806b0aae043c17e93b918ce08d2136c04704da0e3c1818621067909b6384870505221aa434e832d0016374c74e8e831d5e38ec2ab82fd04da304a206c04f0cf64ae43034089808e17940e08095001602246f28e911d5201ac0fa8341075a0b167548ebb0016379438486fb0e0a0a44708826501d2306c1278c230f6a22943ba80c50afe3c642cd8f15092a3c1425f84851832111c77c4089808e02242cd861b0c420e3c1d68468802b18841a081030df6166c2f281c1012a1c2438285571d2e01ac00a88a50eea1ea43fa8463018a103423282c5243a06bc1ae828d184511961a0846719951036037859b0bca07041c693dd05ea05942324015812a1e4c3da840d002911a62cd800b22c6340a1c7c341008e17940e080950e121c141488623071e09940748c1b12d630842ab84691d2e03140fa93a08c47002c8b189a71b8d18861a081030b36002c38487051baa3afc2ab89ab035e0a347398c1b04d2496c703461b8b3617940e0800b1ba63a747418eaf00d612742ab83ad0016374c037859b1d5e025470280e9018a1de444188530b46161475685150a2638ec7538161006a456a2f0c77901890226023808903f61142238c49325d111ae2338c1a88a30eb419e440d84c24abc90681971c66042c0c143ad809e01bc90f433d8e121c14148833d06820e3c23e8ebd1e3e09942ab8c1a871f1c2438282911c0e38542ab8c1b04db38040d7c05322e902262f281c1012a002c6e88de91ba6375403580f109260d040fa80c50eea22943c987b5049e098413282631b8e373c04d8059241a03d46e480ad0216065c0c140478112034406e80471cbe39940d793e904da097c6ff802100163734240847d1cc2114473341af9caa0a9c0358e65013206f406f80dd01a21bec33786691cce175c24981af04da097c6ff81ef071d06be732866f1cce124c06e80df0df619a42eb8e55001637340de83ad01d606bc6ff43ad854e01ac9d2438f81d639c2023c04701121aa434e81cd065a3b1c1b3c3a90661099e029919c835f) (q (ReplayFast.packedGroup 6 0x1fa042c067010918c637a86308c5b1bd4316462f8dea18ba315c6f50c5518a637a86288ac71bdc2b1455f8dee157a2adc6f70ab5060e04a8182846301ac1184251812e09420c2c0950309062604a8188880301b420043ff80da0ffa053c093014d0ff603683fc880b01b4202440380da100a11bc06b046d08ce0358232846b01ac11a415b80d2056a0abc06902ad0566034815882ab01a40aa4255812e0952236c09908d91c8e3798722868b1be41a245618dee15822aec6f70ab90d2e37c834a86931be41a443478df20d1a392c6f30e491ff644d88408fcb226c3f247fb913621823b4c8ab0ed11fe645588228f8322ac3e0474191261d023fac89310d51fce45193d88fcf228c43e47e1900e20123e9c8070fe51f3640387e08f93201c3e447a3900e1e8a3e2c85b10991ee642d88388f6b216c41347a190b61e823d9c88910ed1ebe44488688f57222441247a79112205a3d2c88910c51d1e45b87468f3722dc43847938ffa221a3c4c7fd10dd1e1e3fe88588f031ff4416477b90ae22123bcc85710d91dde42b87a489bb220c26e47759106214a39fc8a50e7d1dce45288088e0722cc381476f91621c0a3b4c8a90e051d9e45787028e9b22b4381469191221a423a4c88f0d211d1e445869089bb20bc26e40198e9a00623a2c74900311d0e3a380188e831d0c00c473f8e7e00620cdc06b03351cf60878069244d1cee03993428e731b448f647378df61f9a39ac09f234d095e04f82568e67027c8cf473180ea456a05ac09b0169173e35a85ce8e3f01cc8a3423d80e608f2239c0a108e509160398244848301cc120423f80e608fa121c0730485097e04f825e84b3027c12c425b813e096a12ec09f04b91c7637d87388e371bec39b46f18df61cca376c6fb0e611bae37d87348a171adc285440f80ea103a0b3c07102cd0236037808c815b026c05640b3813602ca0b0c07102c1173635a85cc8bab1ad42ea45d18d6a17422e9c6b50ba5144635b85108a1b1adc28645098d6e1422287c6b70a1d022e037808a8dd31acc37546958d661bb20c7c09d031d063604e818c832702740c9441180ea1042209c0750825118623080448ca3027c9b1462780164bd2311c6d1236d18861e0917e8c37014c8b445e580aa45c22bfc073226d15ee0058df48ab3002c6f74555801637b225fc00b1bd111c60058de488d3002c6f144658016377a231c00b1ba911460058dd2882b002c6e8440d8016373a1c7c00b1b950dbe0058dc686d3002c6e643638016376a19fc00b1be50cf615f9310862722243e2430381da4b3a180c34d05190b160e692f6817f01c40e680be84db49f43da424f838201ac17e9372815f026c07a80ae844f089c976815b0afe1e2c0ca8370844f15f42bd932f06e107ee03a841483f307442c8419590ae1fea0c3c2a703820d0490e83710f56224c3fb4181a1320bf482240c5838a312a058c7fd103d01169188014804b00649a387ae802b009400a809d0016072c0ca8027003e47dc6f28ddb0132072c91781a7032e492c98e800b1baa372c97d8dc71b920a7403481c5008a02c40538769114a1dd423880c51bd212742cd8dee8163002c13082652646374a012c02500e6005404e81cb032a00cc9b59342810f02740eb8552804b005404e81cb032a007c0138101263a1aa434e832d001600940438dda804b02740e58195003e009c080817503220094043804780163762012c1010752021c40c800b08ce379200ac015004a39940058dcd01f601cc043804f00aa37fc2408e60804b009400a800b1bb603ec7748073010e013c02a8e0d09023b92012c0b1002a01cc0fd804703020c4c354869d064e206498a8024830303ec34a869d011a0cec2a286e8808f07ec07d8181068200549c180b10e82070493280730e121c141c683ab035e0234043828d0042007c028804f2556011c0af826d05ea4f743fd87f90fea215c44188a50f3220743dc81871d7638bc7088e0103322c020c3c1c1044e49342cd818703f24f9ca0d41f983f23b0c74081f3049d09b603986950d4a1a7419b82410dd21134300422786820704a0085570ece506a0afc073039a0c540af404783f6005403980fb01621c241d58087009e0144010808d082e4e0c0d7838d03020d043a081c124ca0af4023823f047a24cc2eb82f5062a4c549ee87f70ff61fe444988571106203c3cc87b92802089c73d81f30589089e0e0924d093a155c1ff941c83f706041a080b1174e002c8b793fc830300549c180730016374c07d8ea9010e013c02a8e0509023a92058c015270601cc3848705020202c40c0817903f648ac14941fb82020abc03986a90d3a0b6c0fd83a9060106069c1800b1bea09b42cd81808163040400a8073001602c41818de4816300540808073044e02c4181d22b02020abc9c187090e0a0c0c1d481af05260b6a181c101055e01cc354869d03f60c06010801d268608fc1939369045b0734071417980e6014c8fb40b1808e19bc0bc800b1bc602c41d980470016378c3378de91be6108c036834105460404157938324ca1bec11682db26aa09846e781f326e21edc449880f07fe175c33484b922c62e9a116c00b07523762058c00b0cde02c2113c66f002a4e0c0058dd31d56089c0278300844f002c9c18dd303f7040493b41df83fa089a0c3c493093e3c920bfc0cb019e) (ReplayFast.packedGroup 6 0x8f478a82e7013e027417787d71e323c740a982fd13fe05ec8004f1d9ff60d047fc4f1985ce1f8c972834702f627fc78bc6cd23893c56173809d11d60bbc0bd87d71ff2400497282fd068d3c4e269852f09ed3c3612484671e1a42ca788c24908ce41f2786d03f05fa424a784c5ab04923c16233862e9e0713dc77fc2ef1df31f3441d4ef78136027c04e8fc320ca09948334ef3805e088a777c0d1005a059a776c03d00f93bae67d82929dd3190c1484ee58f661fba771c7670f4a170a696c49b1a593b6e1498ed3803a00bc1144ecf8df21da23abc3070eae2282761c2e104053afe42683069d7b1b041738357239d3aee3aa84f69d7338dc27a4eb7856a081411f4eb5886e17045e54eaf855e3aba106cbd907a22f12105c20b041a1ac2759c09705324cd2757c1fd047d3ab608083a905b53aae24f83b30bd61012754c099093a1fca753c2a703924a9a0c6c1d503193a9636187249d470404750c1cf01c53a7608081d101c53a6e25b8412938309844e04e99a29a1b8274bc5ab0b913a5623e8e9388ee3eaa748d33f227d3a3e7d9816d1f35211e423855c9d170cc434a4e89820603d47d84e858c4a210a740c2651d013a0e21d843120a53a06053935926d939fe2fe824491530ac416d404b809622a273dc6250ca913c604f82b701c504e621a84f1027201fa3bfc109021e3e7209cc77f027139e639f875c9cef01a49e04e7380c200e2738c5b51cdf1b64358426d85320b1c136936c9cd3128c2ee83fe9c9f12bc7274e6783aa0adc1c04e6181ee4b6272fd1b1100539762d485c49cb315cc38b4e538ae614220a4c6d30dd1050e0a4801f0285394635585cc9c9f0f042074e4d8ff621d2725c2f10d1a1722724c6410cf5391e32087169c8b1acc1f8c3510c861c5a1f3c3e700460fc2721c6a50e2d39061dd83e89c7b46dc71dc69f0b9d38e616f87cd05d938de3dc876e9c6b18d46ed4e339066217c2e1868b09e938c62b683d5091938be2be856286930d641a44e2d84220bb2316c639114e1e6c3164e2b87be1442714c2df06ba0c1a712c7670f6618ba1dec6ab0b9e173403083bd07d1388e3cd87be8fdb38643f691b12665388634782ee9c3b14b48f54e19812a025c6ef48218f36208270bc3cb0a1138561ef91a49c27025404c8dd309aa212441a84f69c1f1aec3714e0d8b6616c401c4e07859e50ba6e9c5671ba5380e33186611bf9380633180e29bff4d3c1c94dfd83ce07840714df589ae158a6f9c135034537be3e482709bdb0d541c94de9a5ca1e726f2c7030cfa1b8a6f1d33f0dbd377e170834a9bb7026404b8dd49bb34cfc3714dd58b5618ba6e9c4d50ac1374603588132542092c953800f0465373e04c849f0fe5373604d80f501c5372e00f82229b930ee4222918a9b8f016c9204db986820dc2696c3b308561d3e1ff874f0101063e0e581e7031d340e0e8854b8206152a411c0690a36208c8c3815a99f71ad41144cf1808603b421b808099d704740b14ccb838a0bf40aa4cc780b64b6222ac455011933163368716997f14540ad430f8892058c18782888bf717d42fd86b0996b040465a4cbd8e2619ca18cc5770e2d0c3e1878319078b0f141e186b09977025c15192348227025c1518341022524964928232849f0bf41279203046132d602b8876830306048684c87874e1c5a0dcc1b90e2d320e254840e990345d40e6801f02c131de33086ec98e70ac408083a105b531c6492823098d71d6c24b87f298cf01c40ec80e2984700cc09f4c1387461c5a604c2f525ed2c4621d807f16031d9451ac7810981226e15081f5012e01ac9539301113528ce15982da845b01c41164a2581ba07b2511c5a90b9119c63389164942f006c9204a0583ba0e024dac1cf03d926c61a886430525154e15881dd0aa525ae0ee896a934f01841f4433d83b201c419e49958ada1c0a4c8c4b503f5262e14d85df0ca525ae15f917692bb12d42094935877212d48c5493385c20d12144c4a923150a1e14482870e2d22ee1dc918a916f0ee41f448b3806e0faa458c7f30efa1d6c40a8081115f00241fe48ad8d661c5a3b9c7130cf5186614d85df0803465411943d784661ea43d88773102a1e241eb84010a5a1862455c51b02b522a62788138910b22141c042d385a61d0a452c3b903f5228e0148222913708c4449c2f5070122461a19154911f175c0fd488b896e0ee420748898e8e1f5a443c05322e5221615f86ec91070ebc1ff487d873e0cc243bc1b3248121c6027924090df132433d486d857e0a3e25b80e285170a3c389828a815b016407a8287037202b2435c72f057e0e22434c0f525b1210614c884090c746f42ad4861871a0e0242dc0f925b1216638188578fc20e4a1dfc3bf077a1ac2429c07d124e1cf2426c7e30fad210e14c826303e6210696b825086571d348d89328815f015c0d980ae86470c8c351832a844f07241134839894a4ef2417c06b1ce10bee03582fa8eb31bcc3ac417d813205f2416c29b1e5520a60df93608e9701b43a5418780d6061a413c09726e10ede04c83b682ef0a9c0bb482580da4c12411c49d2529207e0499374903b1acc8bd45e980ea17a22ecc4950bb1206637c92e6902f1be498c480f8016458a404c05d0445201e37991d2900b10ec8c646ef8d661bba040c067010101f6033807c8107019c041407f80ce)))) (q (q (ReplayFast.packedGroup 6 0x2c2bc85a48017105c7a3800b1e16107c21584292552445c819926d253e4592785cf4700ea01c47859299a0ae10fc82c4f0b9e8e141c94c8f0aa55b478c3704f0b8016105c03a90291e164a7c38b92a5a4da3d0273bc0ed05361fcc73b875b000a01f294cc51512993d1e283807500de3d1c7c080711e9e4a4628d894c9e8f3d1c94f841700de4a44945926d2532109c19f8716a533105c948928b00ea01bc2348716a52301d40379299084e10cc7b9522381b6036401593cf244600527a3c07500de3d1a88ac3a50e2d3d1e79f8f43084e3d1a882d105085210948785105a1ce10ec872459380ea01bc95191970b2610847c94f419e82440c21f91069e8310d421b912698af107c2158429222d164e03a806f232e3e5a283c4171e82315c8829291084a107c21492a50a0e44542c9910ea54b3d0462b910525224a7c95252ab83ea20ba2e5cf190b954a9620b841f08524a94954d28b1df94a96214842b083e002c20b871724da445a951c42908561094898529198ae441403a8f4518ae44142cd9290a53b0a8495b529180ea449421f9128a4ef071430e510598ae3d0420b807500de4414948929d25463e047bf842d24ee3dca951c06f220a4a4420b92a31f1e106493b8f78a54701bc8829291082e108420d8f7724ef141c93b929f804e006c0da813ea53b315c2cd9104a53301d40378f8508363df2949d30104654a4606d80d725254a3696e8ef6a51700ac00d86b70d6a0fb2283c02b0036141c1f4510580de01d47c18f95084e3e6262bcf4100ea01bc8828c570b2e3e0c7cc841d248e3dea62bcf41220a4a2c94692910832009c00d8c5725314a6e9db8450a53301bc7be529588c211c2948cf41220a4a2c946928f80de3e4a946c06f084610749238f76a51744147a0807500de3dfc945842f248e3dca480c56712014a2e882806f00ea3e12882c075220a10c420f85a30b324482882d1051e813c9e7939332a48f14149235105804e006c62b8075251610942cc9104a517168c2cc9110a06b1a0c177502da3be3bda7a2cf45087610f48934f45a23e10fc8914f4180ea01bc7a08f3f1e8a409c815c43d20593d167a0806f00ea3cfc815902d087e165c8144f419e8210942158429206640c42cb90349e8301bc7a2806f1e814a2628b88e49e8316642cd8f4308423d02943c41d1eed4a162d586350b894a062d785cea4ff16a42e1527d854e1872304d1df05e51816304869f0c0949ee93d843f085243aa93dd0e7085643d250bc0c9142d49de015801b1c8e0faa93ac68f0d06147a723c6b51c8d49c635d8722a4db00ac00d864107d5489e36a9226a3cb0d648f2526b81b600ac9e75269912e499e8ef82eca4cb1d4c999526380ea01bc7b384231edd1d3e00b80070e9d497e03a807100de3d442118f4aa4b719042e652538c8a1c5a928c13309f9493e36991b6845f4f7c3ad822f0fe5222644482eca49b3c64176524ba7b60b2a924c2372406056a923c02700360512922c169208d48f609989e8a4771f8445e5239a3be0bba82ec42b20b9243638b857707d1231e48688c6a46b3be4999522b91e2236c1fb88e4925b23344a681531259489e03a80730cb61822912c07500e648862d786069dd71c3c775521f804208f290ec29b105d1d2e3a58232a43707c490cc2a9046548562bb8508a3af013c8eb450d804600ac0188037227a1432908c4b7081d483e15d93d6a417033c066872f0cd13a061dd93ce8f331b5c378476d840e08f20c1c34104ca1db40c1800500263a023b6c7990f2e1eec3b68827000e029a904c5570311481e0e482ab28113a0614c8e80a40b06fc087815aa3ef01a40e39334a3e70a8411b51eb838a056a8ebc0f30115474e31291cf83ea08cc8e787b08f7b09443de91cf8f26194a8e2c4b307924f3a8d3c767234b1ecc314519f8f66212a8cec79b0fad46568ca8a4b02662d228cac12d026a2af2463c8c7026a237a486c12d026624320f2c07103c9464e039823f005e038a8c6c89710be170a422c845034145fe0529098a2f71b3c8db51798cb61b5437651778d7a1b7a8b3c63b22cd45c61e98e4b09f21a2c34785c922df3c641774e4b906e20ec3d287cd1c9545ae2d585c29e071a043418f02a2d31b5c1bb86eaa2cf0f4430985c2a2c7073c278515b8d761b7a8a9c5af0b99453630785a90c76170c24487b510c939062e785cd00c239028a3c63f014a44de3b387ab091d42ce1ed83e3007142660d291c309f5424e1ae8392a0cf016c05a4925924a0202829c6f5137128761248a1ca08b15bc0978f12a07f1b2c2d69154a0030d5439bc6d50e6d3c2631b8f089ff71b3c3744ff98da21ba2798c7030f9a3cc27e3c7b909e93f0e2b68dd89e6308649944f2f82663cae1778f278f9a228437149818c6e2602792c09b003a027c017822905253c8e04d809f05220a2c3228ed29e3f14fc2844f198f4a1f72774c34d0136027c16a8ee89e2b0b7c09682ee9def0b7c177495b92aa18344ad4eef8432255248ac5ab0b89241604d809f013a05ec0528ef71f8e098c7e248cb83d2232a480c4d509ed232e46588fd025a233a465c02d003a04fc777809f013a3c54480890511960b9c17787d70fc624541738f189e2b24dc78a89309e3b3c74096813511c53c76465813312213c6636681531e3a0c1a78ac02d003a04fc77780d3005e) (q (ReplayFast.packedGroup 6 0x1b827c5cddb043237bc43d4f8782663c4a7c1c6bf0dbd3dc61bb87989edb0abc1214f618066007c1144f5f8d5a181a7abc6af06513d461d486e68e9f03e4059474b8e9e1d2a7a6c1f523e53d2e02e81469e8b43bc87b862521613cfe1ea8e9691f315cc28548e391f2238c29688e69b871b2435f86c51b853cf62128f629e731b642d786009e6f3cdc8cb48059e6e3e4c4028f969e6f4a8c7a24f3583e20a9c118487181e621c2787c56b23cd37862db80388e6b081439a4a0395ce086457b49f38c860b6a373c10103da0b6c1f8c57507e11476157823e8a0f463c0f645038046462a0dcc63b0b8506ae35e85a9231a1b82032c5eb2431002e03881ab001601940dc8429085641820dcc07100de3d3c2138f508357168c00581ab00e201bc92f8f4c835701940058071084a4172005c0650372107c212842b0016444c2d181aa8373002c79c81aa8057159c26a84f4801706e40d5850700ca002c28e81691bc200ac039806f0b463d7c2f185991406146c7c8402b882e49b40b484170dce15042819223251600ac00d871707d6489436c83a506691b9e015801b07da27cc91286e70a8d27ce039806f1bc227cc2f185a31ebd27ce09989f29bc301bc2d18f928a3b06ac2948065082e01d4039802b00360fa41f5854111ca48ac47b851b0a3a181491286470daa23ec635c723228a1b8a50bc1f1243906e663581ab0a0e105c0328423084a4a2c037802b00360fac79b92230192006c50b92d903d219140dc4c6b80ca49ac211842500de11f47c6459d8b3a1c5a461c2f51ccd228e32b839d1185164e41984f4835701942c980650356002c0b4859b11ca146c032842b085244d20d5c00b035601940b59288835701942c981ab00ca01bc2cd8f3f1f2906ae0378065001604a40d58f7908323e3c2d0859b0a223e5428d923c8357019420b85070b2601bc6f5855501ae0324237926d1f163cd42cd91651f2a445428d81ed03563cf47ab4507801601bc28388a318d605a40b58f6a98d7228c032807100de3d2421490489147002c283806f00ca01c44518f49084a168c92248a380de141c00581690b46228a449c0470e2d141e283806f1126228e9318f689127141c032806f0b46166c7b58f6d0a262392283c0650856109403a927b0b4643ca181c1c70a36055a032c3030a0e01d403290eb087a168c87243038a0e002c038807500ca410c0b4910521ce166c6f090e880cb141c00580751146224c03290c7087e4322032c8931e1e002c2838c6b02d203b403a807300ca3d142378f61087e42a488e829b06061d6c2cd8f4b22513d860b480ed00ea01cc03290a722360a6c181875b0b3644947a5c1c71d5131ae03a80712531224e00585070b46228c06c80d700ea01cc7a58169117e3d841cf859918d610f485290c522420a6c07681c71126312a635c16900ea01cc03290a922464324894829b01de0c0c0e38c6a9ec33d2c03a80731ec242a489190c921fa0a6c07792769ec301d4039843d214a431487d829b01da49da7a5c07500e23d2a787c50700ea3d042d18f6291473d8478788a29ec3105c03a8f610b4649b47b1d031086210dc8914f61882e01d495248a380ea01bc2348129082e00ac00d8f611e8a3d0433883e907d6168428586ab0b9e0a044514f618b3e0ea403a806f08d2036406b80c903da1c5c1a88eac8373035c06481ed0b3e06e2787c41700ea4a2c78784371de93d2e82a843d20b1228e00d88a29bc31454472450780ea01bc0058f671bc2141a461c7190711141e03a806f1ec23e042d180711e96141c08488c31ebb07a419d48c380e601d40378f5d00e23d2c06b80c90b3207b47c183a9073e168c0e38f631ee23dfc14d80f105fa125c46192ec9ec301bc03a80711e9605ac4724de180de01d48838f7f1bc220147c04f358056006c2b983e89bc301bc03a91071efe01c47a58f671bc211a4923815302a2167c2cc8f830a0e4a3c38b8643092e01cc03a806f1eba3cd47b0829b05523d8c3368f869ec34a1c039807500de3d7406c806500524a9c980819b1ec14a1e06c807500de00a404b8f6184b23d8279ac0c900ea01bc00d80eb25b23cd2283c4170056006c2a083e90a0d491e883859f248e01d40378f671bc211a49438717251f0e9419d5287882e01d4037928724da3dca943c3cb0a0d491e2a088df082e01d4037802b00360fa41e78f72a20f01bc03a80711e96166c2d18f830a2a3e02785c6ab0a1d141e03a806f0a0e441c7b9450793fa3df420c8f9280173c2c283800b1e7301d40378f391ee6168c883cf7f085e3e1279cc06f1e72168c4fe8f7c9e73168c20e8419251d27f62119286871f15e406d80d700e201bc0158027071e4f3c8fa851b101e27f2785cf0b086e10c479c800b00ea168c8914f0b9e72141c03a8f0b2063440421e9106a05719048a94f3f8a36239279cc42b084a107c283800b0b46444a283c00b0a0e105c015801b1e7e0fa42828f39084a10ac2d190309e7301bc20b802b00360fa4282807125223ce2813c7e107213cfe03a806f1e16491c813902b1e7d491e923800aa53f092489c501f8f9a0bca79ec55713f93c2e2d1800b8016105c0158027003615d42b983e91e7a051c7854f478d7e1b8a79ec0270036051c03a806f1e7a3cfc21a901e9e7b10a420d8f3c9e1701d40378f432052107c812400b8a0e) (ReplayFast.packedGroup 6 0x19ca9cdc12904054e563098bb2a72308645be53818d7a1afc6d652f18e9a46c43fd82f12702172291ec611247a4bc29c4c1291ded41a62649068a24337643a6868322414cb62d6932ca70f4c9c72b53858c6a18e45845381879604a42875229894e12cc33c4ea58c924bc49148ea4a6eb190433949f38ce627cc33c53738cbe37f274cc6351d3245aa9b8c4d71b013f1e8b58fc710c94dbe26a8d9f89a6367a9b5c6430ce54d9610c8b74a6c746048b5513b8f9a44ea9b0c6bd1bb11c8e32486c30e454d6626a8eb8a3bb0b7c44691dc9c670f54719518da31a4b829abc63521314d460999262a69b008c8b953498a363ed29a3c4c90cf1182644b812d0c114d0e77f84fca67b0b7c50182eca65f1de4409532d87ee184429886e3113a1ebc2f7532b8a5245ea365c2df0d961d1a8bfc5ad0c9245fa993cf1905e54c969c3867aa6434e7c33d531b8db20ca298cc5a7262b08442e7531382662912986c21925674acc89f44f38dc6225c42f91df1cae13cc179530b9dfe3e1a984c6cf0dd9469e32391a6a60f1b3c982c545236d4c0e37686470c514b1635e92c4a5ff191c97ec2c30cf14bee10c92f985be0bb297ad01f0e051d9e3b387b325e14bce94086050cf23ce499b52f18b5a192431452ef899219ca71cce390e05316631d863f18b14bae09a9262a5d315c45974e2d85be38b2973c647058619d296dcf1905e14b3e43288670f9a1ee496782f0a5af0b0c14652639e06498a969c28d0522016492080f90cf52d6e35d86bf16b5491e1ae9246a59f1a3c27d4d298d7e34a28f0d1e10dbd49b693693cea59b0eec8c193cea31b129c8c652cb894e4f3a962c60d0dc14b0e3ef87cd0f721c0c34384fa835718ec0d552c18dae1baa90cc63724314ae631d8dd8a56f12bc9e752b588ae015422e485790ae22f2959c2df24d14ac637a85ab0c6a469a957c61117f14aa60bd8b3ea41f483c37147598d8a15f43ac4e178a52385a894c3572251278e00589e2a54b0d7489451bfa37e0d2a951c033006a097c07093ce92fb037406f897ca53300d40118144a52304a4177528b82660bba944d3810dc5375631a8dd4a50f0cec73a527b8d8e0d7439252778d821b82922c6f50b5a1af44469244a39347244995065914e38948de9064a4db0f241dd85cc92fb25f412f526b8a5a14dc6aa52638dc6497e44b91df10663882923c7531ded43ee37990faa48b225c370523d8d7640c443a522b912e1b9281ac7690e9a225c8d890350dc138de71b84faa44b46c417952238fae0bb290ec1350266294a90cc5ad1c49483e30488969e6f1b3c63b48059e6e2012904d0c509f52d8609a8b60a3e704d40998a42a3cf15f486b4e1d89a638728cbc0230451463625986769bbf377c8e49328a2ff0fdc2f746318b5a19243184e1d826a38728a6c3f72051387635f8e1ca28f1f3417751358f9a3bda894cdff227d449611085d2a24346c4177511b839607b2883c1cb01c544163a691b11ded43ee3b4889723a143ae3e9834a9c4b1bd471250e98de61da444b915aa19346cc17950c789fa431677c82f293a7002c4e950a98d9e1baa853c6f50c6a429a710ce2109ed429e2d58e24a1331bcc35d8dd8a0fb4cfc37250538d7e37627e7c3331da93f2e2b7917e9f1715bc84c4183853a060a7a0c571228d32ee0e08cba8227070408941ab8c1a06aa775c70b1dd53cfe07d808c9e7b0f448a64f1f81e20b32753c06b1d4d3a8e24b85889047071c4114db9854636e2127c2a7049d20a637988289d2f18d479f4e7f897a3cf24fec42b13f9315e62b8f409cdb070c9044cbf838e32fa732c2b11d4538be26b8e2e904f0a8c41343b789360eda412c2a51049207e01e881e9cc715cc78f4e578c6a3a5a72ac1d9241d384e15e8e7e900f0d74403486b83ba21aa4c0c5671c25156604a80991cca466c73180971cae4e0c72a93f91cda1a9434e90a6871f064c01a922f01be4f3c0ea801481b7035c037807508d2036c37d838f0b221562399c2b70e6523fe31f89808f8f1be482947bf8126025c48e88ff1f16246a245c7c70916024c04c86430c8243241128fce8917122c3e38093012e190c3208225218a3f2a245c7bf0c861cd424590a901c20ae49e783c120f942a639a8259006e4f3c25984af20fb1bd43198099012e1814854895892ff17ac3a547c78f8e03d44bf50658d1615824bfc643218d1f1e4bf80cf279e00dc01186431bde02d4320822b0f8d25fe32180b325b200840118059279e038412c87c7812a025c32090c503524192245c6330132024c04b897f0c8228ac10c82710f8e1ed4246848b07aa0f4425e89f513be41a638890549bdf0334067825912fb00dc9e747bf8c66025404c8093012e15e44be897f0c8228ac10c82710f7e46f42af8a1a92fb15e43198093012e1bd4746906920fa08443818def12f941f604b809920fa43263208643218941a674686432192033412c802103fe190404c809320d243147e750698c82025404c9069016943263218e8d0c82431c112809301323f3c32090c4a18f190404a809901664b6402c9069835241a4862c953043224a2854c5ad1c49429e2f5860b12b1376e25a8dc892fb18cc04a80990c8619044be8ddb10f21f142af897892ff190c4bf50a58de61bdc513505d843209c23aac7552281416609482f2a0ab14fc2d250319132))) (q (ReplayFast.packedGroup 6 0x4240ab52bf85aa0a5294dc675098e36ba1f4c3e90b62173a91ec2b704bd47be1c2929a80b707a402d51d7a79e0052714c6a70e2d382e3a982ec84a30aec11f405b84a2016c320937100b2088c2d985cc9b5f0afc334418b831607340934cc18d8e38a2641cd0706ae3302412c359072515ee1a08a5884fb18e491e425180b640ac8eb86410d6a09841a88daf0aea2b6435285d308e609f414191ef08e20054228867708c615ec1c18e0b0532320c31282f5082a11a40fa8825257e0942a38c41d1f014dc602d93ee9b3f4dc46cf8d8aa8bf4be44268e289b5f19042d8805b0b99216e1ac8dae8eaf51d45bb42878d761d5c707405b8136190435a805b250215d442d8283050e19d406d936926e5472612491c8a6ff1b64a3586b0990b517c642485b90b619ec992937ea7db0d646344bc3973a2ec41ab8bc2971751c49f68b8aa8ef0ca4730c1210d61243606680cb070d016e02d890d1cc251daa3ad475170951de486885b1c9151d63088b80a8d70ba4a3a4da180e603646d051efa3de1c5a42dc05b10b548a606680cf0cd12436486828328d648a4740547585d600e2a35c90d05060d4432086b528d551ce5f58bc70c222f9aa38c35d06ca2e7aa37c00b128551b615e823ea8d72b6433a91efa3de0052a01c6bb2805474e15491d2a8d303743344c6b8d7631aa73bc06b1ced519e19d8046990b33341b28c84921b016c4864aa183b20e1a486c3510c821ad42e786a50b62243254fca9f1541519626b857d23b1518e2bb913d007204ec285546186ae2a6aa2fc35d06b231d2a2ec5751159046608c811b0d61516e1758324a397073c1c351c9a6520d648e451aba39649ea6d7c75326511d662b487589b4301c406b83870645360635f8bec9ac70cec9e94d1f8d7a36b268cc52d1f852b662ba8716954f36846b1853315b114ae5538d190a7214ac5684aa79b062b142998d4c95432a9c68f4a9f953e14b454f853b15412aee55d852d0a762b1a68ccd590a5e2ada560cac10a5a14ec5664a9f9a3214d454f4abb957614d46bc4d279b0246ac29c852f1aad2a9e693852f154d35d66ba85311b5d516629b853d157129cea2c8c310a7a29caa2cc5310a6a29ba70bc6c11c2d515ea2b852d0a7629caa2bcc3d0a6a29c2560cd7f0a6a2b02a2ad4550a6e14b46185455987a14c4617526ba4d635242988d7ea8a734242988d18a8a313444464d819b022b0c2998d4aa3572ad42958ace94ef311c627852f14ed1ff636684d708ce15a42be91ab0ffa156aa27c45d256a45caa26c5691abd512e2b4874ca2cf16ac8b352678432499aa24d33b08b1511e2d2866b0dd951162d2858d1bf9510e2d58628a57712cc95d54418ad22162a1fc4c908b946ae2be91aaa87b15a46ec543b8db2180a6ccc6f51b3146ae26b91aaa87307a4198543786621ba2a1ac6d3260915762ae88a6a86748ec39254318da24c12a17c5690ada362aa16c58d0e35380e70186eca6e313549b8519fa33e45229cdc2df27363a4296dc21925b6395a9cdc5292736142aa15c4d716f54f2e37a856927954ede9db85c49bc316d46f0472387961c8a70bc2190c7a222426882190d820b7c17687dd0f9a1e9445085c91c2e1b8a926d24d1cad50a630687291cb9509e10c8de4a84b196c8bc86750aa619ca8eec0f1053e4b1a279c6c123b913b627984ed09de4e1aa11c63d0c6a3112a10c6f51c71507e2ae87d690c7218c42e483f85de20fc290488985be2222423c6c509ae15f442387daa577028495d541d86623fea945c2df2515506e40391cba3964be2912c5ab0c5509c610c922504e14d8e37a9362a8334f044465417843224569268914a82b1bdc37a8db2a827397c177478fa3be1e3aa08d19f0c510a3e03a828ea81f183c72e540d9e321722244c467091100663c38018a20b04cc8824c598c6e3162a05cc9d157a054c6bd540984ce116a885c3c503f53fae1e7910f221611f47f54eff82663bfaa03c2bd0ed950160308222a8071b8c8a28724a803191c2bc93088a93152491e455da37a15729ffc86900b606ea8f8c06123e20fa2985c1332615371637986f51b894c0e2bc9302a7fb198426286728e8307cc3a087b726d94fee29d9350a7ef190494053f5842217429f9c57922f14fc61e593ef8c8217529f5c63f0c6e3112434c86903754fa626a9148a7cf008401b83e8a79b1a0475c4e6f8d6a16bc7374dbd8dea36f26f2cde50f9a4f3417653e597b618445e253e38dee1bd46c453dd8d821af464f53d985be1b0418253d78016236a9ead18b0c090316824909b1ed642fc80b90d5054e0bf40b480ed01894f4e0b08322a7a3027404d81ba9b771bdc37a8dba9bcb22846f253cd8d121a0c6ec53cb914e46f48a44c658c6e18fc6324c638c6e18fc63153c189a21a3c9e053c78c8222b2391c4d10a11152630891d121f622548a185490e454f163038603278712dc8c553c1a522143a9dfc21125bd489691287c29b7b1bcc37b8dbca6b31bdc9ac53bd8ed220041ca53bb8b5e174241fd1df107d4ee61dd84728ffb1ff44245121a24219f43448f2aa4cf47448a7d14f112e1a3493353b78d0649329d9c12d241d4eb6320926d894e49b29d3c63d274d4eae5b3863d16154bc610c92f0a48f04b492353a9855e19d29d3c2191c714e9636c85b70d614e8e07b8676a74308645c2539f8e22) (q (ReplayFast.packedGroup 6 0x541e32f86749e3f03c478f55058db20cb2a81c2e104920d2aa80d3b71eda19d2a7fd09f209a0bf486c52d786ae44e41c8824725ad53f62b7820286331adc1a88318a9f70aec3b654f986fe05821e3c3c7279d51de192832903b251dc0b051b58432453a305c3f323690c6e358860b040e0c6a459c02111650c6e15d831b047920660bd8818a9ef015c01c813b016953d632285cea62b12e498a526787de14fc1f542e385c60bba163c2c727bd218e35d863d24cd03ce02780f28777475c1dd80148373159c26a85ab07aa06e4233886280bf017c28451b5a346134c8da54f386ca0b9c1a254f18aee143a6d5c09f05724c426cad0cf0bc64252570cdab15c214bc6ca54ef854e08d24bfc4a312fd53b60738080a9d70ae412f54e98952104aa73c3d1037148ee3478522a12748ec84954e582061692a71c541236d5386011808aa9bf010403f438f848608fc18b8206858f4f6c1634369871e0da2a6ec44326b5536e6ec94d98d821afc64554d785ce0d1aa6ac1db25ed484e0528b809e3f0a7c9098f1e84db07cc131826ca9a70a641665097a12e0bf4867445581fe1152a68c205056a08f290dc4af078207ea3c4c5df24361ec43c48616a99f37441ff80118022533600b882ea9970eec12654c980d201ac18443018c860c029dbc2bd048548e60999238a29f453c33f93b6a29f453c370524b81da492c04054c78cb61802a62c061278a08e411154c38ae6132482a5457825223e253bd45714ed530610b9328a97f15c487d549f8ae241f27ecc0611fb1517e296949f1c1d1b1e363945ea97b18ec6df40b980ce02e2a5dc09f01360a2c49554b9813e0ad4071493589360ecc1fe4139888624d201fc03f027152de0df815687370e6c38b48ab838e22aaa5ac377066d426e84d82fd21a946463219190a96703b40404c6386aa318a429c0e7007a214aa56c357295952c61aa8d62a95f04d477b54ad85c20d1aa55c41f222552a62bb91a8a94f15bc27e509d80ea01cc84b851b2139529637c82e10e8d528e8ef86f905c21d1c3b48565278139e673c80809d773aec36f54a18c860b5433a549f912e20cc8d1549d848e4892631c07500e601c436c8c630d5a0cb2785cf0b0ba5526e320949987be454aa4bc2b928e7082c12f54718bfa51b2012c1f1004a3cd278fc29f1e3d36e60e08db8a88718d4a2152258c6a4892a33c6fb1c8d45ae31a916a843f191410f5455a3360052117c06b045d40fe37a903e82171bdc085422780d2089a41cc2ab1071514e218804300fd3bfe7c382e11dfd050602f91a10281504e2da918a8ccf1b5433386f0a7ab1904a128736a70304d4999531182064c429b9cf0f236746cc999536983d64b9a6ffcdff0dc14d661708f2b825a3caa700c6611c014c862c68c76a38715ac26a812f09ee470c787531585663a72973c37b06f2038a96cd413104947c69908672a17f405c7b581692091315e62b8f7928e23e5a83fc6a10d46049a079c0f325b1370e2d883dd0b9936b61248932830703a40c143e987d217526bac56726b1344668886491a2535c6356869f064d34fe29a853d13b134e62b488ea9a3f135427d4a7986b229e2641c1dd070d318e36c8606912711cc00a421f8b66087c2e74757a706180c13ec65f04bd016e0f4833b04fa0d4402d86410d6a15d43ab82212312224a615c1cb23e9307e6418d3e954f4b8400a47578c8214ac316c5b3290115266e18d1e8a570a4c14a82cf04bd09f613e902b0a560f74320928100c216bc60f852903d21ad411181fd18564f1435081b511f114aea43827d83d209f4631862d181509f60f48c1f04fa14ac35a86410a5230ac9c08c651aea06d42a488f905c2134455387570d7a16b42b491548eaf35c42988dac8a93337c29e8a9a8a5709f42958c1e84fb1ad432081e9183e14a469c8c2b04fa152483f8529036a209447c88010d56477c85f45498eae1524752d1d11a770d646ff4c2b95b230ac3538e529a73307c0f4827d1a7251548e888a10fc2209483f4d39a7ca14b4a394ccda8a614b429b8d0a984f421c7f28269216109f613e8c2698575214a334c1f983e16bc8158641250247c41ee8061044607f435a8029005e30ac66684c726e64f52666ccbd0cba525a615cad90d3a4da49b98602983f307c632938118164c542b48bf6983f07a460f8c630c5b2e143168baf06b2300c6038bf508ce3a92316c6f31a7634e46668d310492192423385690c59307e0f48641183e383c45087e104fa4b9c83f427d84fa2ee42338bbe983f383c45087e1184e20942a4cc211836307c2a48c18984f30946158c27185a152631b8548a5cf0d64a0192e70721525e32093251bf952561318390a8f315b45da53818df21bd46825315a70237628f7c6f9065542fe98a9328a1574ca4840c263126541fe5d68bab17422e9c31c85489fc742bc85f82651fc53f6605094789faf118c8558fd904d24202231c46304c609ac7eb44639fa2099483f427d977e2ef413e8bb2881b118c00a91ef0819524e2b68ba2a923014c8c4548f818e034c16d548da79e16c4720548b8c223012a44c2ad04b551fe070947ea90f190481591f12501521602a9188a45b0374916490d921a22a2a41d2291465520632085cea8ff033c16d547d83fe0972a3dc2491bbd372e0198dcaa8f30eec01c547588e616c41dd85d2a6e3) (ReplayFast.packedGroup 6 0x1adc167826101be050c0cb8e6503660c9c7628e09047a039c0538e870ed60bf49808f34807f009c01680330d261a6c359869905ae0b3c16a833b1bae37c465d81271c7e00fc071818b03aa0c9c762823d2a4a0bf4743403f94520b54359833b0d6a3d8473a803f1daa168c01a801f0d6e379c1f68ec91d6a3b7265dc11d039a009c0168e0709220b54359833b1cb628a401f8ed50b463b440778067020e1c34349870f05ae0b3c65d4df194520b54359833b1bae00fc76a85a31da203bc0338107004e00b438686930e1e0b5c16781691c7e047411681cd1cb6124465dc1ed0b32065c70181bb04f23a7c1c38cbb1d89379e5148077006a007c35a86b70c86379c1f7845a9bcf12dc3394ddd8d663f3a6ebc6b30676389a01fca29004e00b434d86b30d6e1a6416b82cf05aa00fc26380e303160cec713816f1623297c09a8a3c807f14a40838035003e1c342d281d1007d29ee0778b10807f1ad435986b7067607b47688e27032e03bc0b7803f07de3b22514c01f05ae0b545144a79896e07ea514d1731a7127fe16b84171452375c53c89ff1e423bec783842b011e379a4ffcdd714f227fc7808ef5084e10ac77e84551bb927fe20b89fe94f329e46eb8a29082e1ad435b83e71df529e653c8dd7082e29ec9ad8ddc94f737c421f8a2905aa29ea6f8cdd7082e1ad435b83e71e01375e35982d50676375c21b8edc9baf0b5453c8d398d660cec6eb4d19806e008c7754a7b8d660cec76a85a31da129e620b895a9453105c514842f0862256c6f84a29882e1ad435b83e7082e3c0421e895b1bb927fe35a86b707cd27361528e7a937329340998b4a936329e453d49af86ba4fb24c3c63b0ed125ee21284191ef925be07e808e92b703f404649558c6e4f2a4a5c5af0cb645e436a90050c0122262d586c1111123d647a8972928b1afc68c49318d561a84a63492b89a614b427b4919826a53f2488d13f237644e247ac90913a227244cd82490142026c04f809d014a3f547e2846702f626e2475c5710ad22462467c5710ada24423e3c12d22410e561ef8e511cc50cae2ba952884cb15cc29f8e2a845724c406880c7065609940f6822b05863b4c2fa88ff0f8e0e544e48569119d0e561ca93bd100622644ff48cf8142027c9de89c9139a25cc4cd89d104323c422fac09b013e26c2115c0d1018e09940f6832b003a00bc2fa8f23045517d6132832b0136027c14588ff0bea04a43e388cf11d63b0c4b748eb8f8e1d3410191b105c20bcc10c89ae919f027c04d828b119e15a449889c9142a26ac306821905c2253c50c8e0b200228a2467c56912f517d604f809b05160344063826503da15d41958031003a0274434871310de19ec1f585a30a2217d49bb89308beb027c04d828b128a233c495894b0a723f8a231c53f11f10996195893104ca2514309895484cb3ba4465832b003a00bc11588eb04ca118c36c80c722e61c443858705005a07a449880d501a200c426492670cf217d432d8591120a41a42d286bb09c614a435882dd11fa3cac467426591d6007401681e9027e0cac774803110de19ec1f585a10b46144478e801d005e08ac04f892b1dde261c132900291d707a477483a9003a00b409f809b11fa233c495812d014a3e9a231c95b12610cae06a8031003a00bc35a864106563ba4465846311d60e841d391d70446459494091f091d7190406a80d3003a00bc33a866911a7088c9fb44638c821ad437d91690b2a166c6438e488657034406381ed0c8215d435a90932a520d4447f87c71262118c400889713fe234c4e4899b13a225cc233824906564c6471248d38f8e1904050809b013e34e446c88eb11ea234c1ca832b08ce09248f34d39a2820e541c982c306aa21bc39b8d3f26c2281a4ffcd390ad245044ff446381a2031c0f686410aea1ad4849952906a223fc3e389310136027c8ef87691a7215a44e489ab12f627fc35f853526524a2410882c308c6168c33d51e784d63f52849c6410d6a034406381ed12621b6c06a80d300620e1c02d91d70dce21ba4f7c56d0ad227ba403d093100d42de23386372822156a802d02b0c8204e43394f63806200b4271426584d209948024ebf849242da4b4c6a30d5a18024a8c6cd02a63afa4a7c2e125b124fe2158f62926324c44b2459d8b3a19ea498c931126e1b4c46794e3129e252c2b68efe926324c4a9a8330926354d47fd80d101aa16440698389127e24c44b4893712a2253c1ab91e6aa6b476c4654f2386a23c8a50eca1d13553d7e06980d111960e024e1c6a31ebd261e04d809f1f463e7c1318fa492473e7c2e08faa920b270c5148987120a248a85bc649216d54ce1ae8f6492bf257ca5d8249126d499e018801d09921174933845aaa630354069917b0c4619a2456c643115954be2bb952d869e519aa95c6f50c6e15c43b45147a2d63a644338683228d54a637d8716a24b19141f29124a8670d64a19882482570b9409582eea73f4e7c2d2552787aa45aaa92c6b714fe04d452055238c76453a9edd3db059907de0f881f705d94b7636092dd25f1548634682eca67f4cfc962551f8c7a46d2394c7290b8554763ad807caa3716a436555198b523b8aa8bc1ff1fb14d8e31a9362aa2b1b046ff551382662d3aa88d3150ce5543e29d8ac8aa1b1acc35b8a6117aa14ec5f5550b899a19eaa84c65f2621)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c11b4efb801a003c9244ef5852e0abc1588fa11f5207d417e8eef846e480c9024eeb893e474a770cf9b063e3ea276dcedb01f63cca76dc5fd1f5a3edc0728041085602043b1810124e63e9476cc2991a71398608f8e6090d73ebc90d8fac90c30e7443542c78532098c43082c69dab146c17c457fa46e321438f857f1f5a175c201842b1f6d3b4624c8fb09d9b3e9c92a8f9e9d971cc47d84ec984563eda07ec06f01fa038a762c42508523ec42cb8fb29d87025c15192a69d6b02ec06084950926125c24c8fad1f5e3ed47dc80a124364c544058fa49d3f02ec0608e8902021254249849709323e947d68faf1f6a3ee4405921a9d3b0f043984e73877e39ca743cfa71cf70c547cd4e5b9f36394698e8f9c9c7f178c7db4a29838e070c5148f9a9baf03ec7448f331be2010467542f982ce3e6a104c1fd1f3e082417c480d9f463e7c7d2828b04c62dfa104c209040a3e8c10880cf01fa3e941458263101a111c7db85d112462dfa406c03723151cfe0e786e68c2b0ea47d34109875e37c424a822b0c2a170439f85e31f420af440683fd1bae12cc0844dd781f601bc11680e31f3607449a4480d8b82013423b8faf102a1d9440987791be233ac7998615021e12cc7d2880d0c2d33ae0778080901b17747dc85e31f420af403988150eca4a84115849500da03c46788dd71e6603ec07181bd039e4a9c14e8fa88e7f33ac1ff410f9f4e389c7d985e51f56099c7cf804d0c2a01bc11593151f6a0acc1d78df1092a01b46fd8df707521b9c0e581cd1f3a3e6c04a810f0a360ff4406873f08ee07cc7d793f91f4518567138fb30bca3eac1d78df11f72077c2ee8e691f4a204c13387791246185436d938b1f4d389e07d83f3097a14a471384570119389e02a91749c1303c42604df1884a108420c8f331bcf3ecc2f28faa9baf025c7d185e327063e8269cc263059534ce18a8fa69a3317747d58923083a39a4675d32f0c2d1ef615287bc99931abc3508dfb1bee175c2ee910b1f590f1e25883c6996b5344642c3111f4d307e04b92aa960b399c7ce4aa981e20aa4212897e951707447da4619a3363eba12dc5df14f6025c0078fa30c320adc130825a94f70a6c035882f258e07bc0fa826104ae3e8a1f6c5df124a0fb2538cfb10bae0a6c4929399092a126424b8fad1f72202c7da49258006003c492480b8bae074425a80750bfa3e847db829b0456197c68180e31f6203ec799843d14e23ebc405862094e302642499398901703ec2cc845f0772093230ecf9b1d1e18723facf9b063e059a3eac1df1f6d1cd60d78f9e83bf177421180f1092a077c40583fe83bf03c4211849503be20ac26041df875e3eac00b8009053e03c43ea82cb04c21774211875f26021fd404082330c2e3ccc7d085bb00aa077c7cf82630e6a3e8a3eac42301e2125451a87d4947f128c8e28fb8945333ac7ce49ff8bd60ebc2518404883f107c7bc8425221d107e20c841f1f1d09e637a8278936334846678d3323862cda43bccb91a6a0d5c67f481f903e31fc1b28cc8903f0d741ac8c6e8fb31dc4a308aa88ee326c4545476b990a307a3aec8270fb24812181c303025a04cc582430394e204d451f428389ae42da13cc6f70df233da0c5ce952045051e0a3902f09023ec20a3c485021311dc7d74057808a1b9a01fc2d500ae34e435982d5007e0ccc08481471bb9042616a86b3007e0ccc05f8e3f00de543428b85151d963b640e88108807f1acc16a833b05aa00fc76a81478bca11541d68a29196a1214768403f80de00fca8693930d261a6c71f83270a2e14540e78ecb1db2042625a818a814f12dca3885fd006e07ea02bc6b305aa0cec05382790136051c01f86b7059e0b5402b8dd71d3e4e4c71f830302121324141410982d201043868ed101de042476a85a514f63a7424a80751d950c0e0b480410922131c76880ef14f6042476a427580424902084c0670b323b6424b81090eb609d2084ced9038e042404b87830fe64dc418182a305420a9484e8ecb1d8a3b8425b8e6480af06cc02b42838d6a1adc76e83e71d6a3b2213ac6b50d6e537ca29841707ce3b22053c2d5145227fc05382d705aa098440f81970d661adc19d814304ea375a053c28301de27fc0a3804105ae0b541308a290eba029c3b5875f01011d76359833b0d6e065c0f681431bae05a40e68e3e850727fc0a380410d661adc16a826105060cec5148ed101ce53b43ae92c9014e065c0a18de71bad0a0e4ff86b30d6e0b5c16a8261067628a440f81970506050c6eb42839c12207c0cb82758332446c72d414785060b54514814705061dc413a8d1905aa21dc2428cb58d6632d20a3c2830ee209d468c86b50d6e0fbc0a34de782de32ee2d18ed4828f0a0c16a814714531acc19d8e08828f0a0c3b882751a321acc16a81471452120465ac33b1d9128a6359833b1d99051e35992cb06763b4202bc057028d21de35a86b707df01841f7477185aa1a62141c2d505061a66359928687db0aa49cc418b8d6a1c3c16b86431c0e4d1404d8eda807f1acc16a833b007e28a400f82d70316039c43b8e088317009c016818b1c0e00fc51486b51ec239d40208261006a007c24886b50d6e050c65a81971c12131c0538ed10ee21e04260841708620fb4764418b94521ad47b08e75008200fc08a8e3f004e00b401986930d36) (q (ReplayFast.packedGroup 6 0x82674a8fae83a705642608fa08297175c1048fb302963edc3bf800303a508260bb8fad037a11147d58043017202644064177848601ec7d8849502b23e8407e81cb03a2073c7998f9d1f6a3ea4077851b02ed01ee3c28fb702b23e840e681cb039e3e6c7ce8fa905fa01ec104824f0f164614003824b0ec21cf42eb94ee80f70c3c0768fa500f619bc7dc430f90aa05647d081bd061e3eb42f1842b299e130615381cf1f510c3e0ac8fa110aa06f46fd8df710723ebc04c886d098201ec0a58fb9039e3ea430a8f9b278600d41878fa68c2b0a9c17e82fb0bae3a6a260c8391f5e02640ac8fa103a23ed442a81bd01be13047dc877f1f6618549e488819b923eaa30ac1591f4201ac0de875b0c2a3aa23bfc1591f4207447da843f0efd21b641c8faf013205647d081d11f6a215420b84491f66052c3bfc0850eb61d7c3c18ea71f5207640ea8f9b1f3a14543bf94b6907305647d08855037a188420b844908863eac02183ed1f72074c30ac29b0c29074e0a581591f4201ac0de9259012a3e740e981d510710fb615483ec90ab037c0e88fb5094212747d68faf07824f3a41cc61d1f51203690d8fae8f271c4433d478d81da1e160848f328eeb0a7c166473d80fa020c077843708563ec47d5915f1f5908260e681cb1f361cf47ce415982b203741048fa682b304240ac457b990a3ea20acc57b1f723e6c799807b02b115ee7cd80dd0eea08f4a3882f51f5a04247998fa7039607440e78f9d0efe3ed47d4857b11551dd6065802122e63ccc54581fd1f3e01041028fa3012e06f40e581cf1f3a3ea41a082a30eea19bc7db8fb1087a03bc24b80b88eeb3e8c7cf8fa50516098c5b9457b8f0a1e3495e88150af607bc0fe82051f3e3e8c413826104c63ab47d2457b847e51c42eb8fad1f6e1284215878882b3073c7d481d11f6a072c7ce80dd0af608fc11e81590bae0bd47dc873d0f161dec41c457b839e3ea40e58f9d040a15ec7d145038a06022a0acc0dd047e3edca388fad047a0bd42eb81bd01961dd43c98f33085607447da84a11a663e6c28d8789230e05623c9cfb722e6179402993bb124629923bacfb3151651c47d6851314c1052e0e68e8e80f73edc7d380dd02963e8403d8f9b04130c54104475d8946126424f8fad1f623ebc22486208297177c0a58243839a3e6a0a5c2a903a2073c7da8fa905fa08d43d88793107101ee0e78fa903a23ed439084a51f4e052c747864700d2090c077807b1f623edc38d875d0eea21fc950878917a611247d647898a36100a121c1cf1f520aac0e88fb50e4212940e58f9d012a06f406e85e10efa4ebc3c986570bae090c75b82f51b723e8a3bac1cf1f520aac0e88fb50e42129432b875d81be03746fd8df70bae33241c7471da9a2025c7d146158cde3e922c4c2f50479130603382a90bbe20bc3f980072a39115603a822b01c613c414b82bb05623e8c7d08fa503ea21b411987b10f26262c3128618889b12442548fb1087a03bc26043d781de02e21dfc1011f490ebe11583af1f520efc65a8fa2875f0a7415583ae877f0a6415283af9f4a3ee408284ad2695082611e803302c506be080822c821f01cc18e86b1077e048489e84e28213043c7d680fd1f6e04247d98e271f6222d47d583af1f4e06bc8ba89230042007c0af8f9b0a2e0824a368d191f7108269dd8be4821f043c07e8d33017d043e7db80fd00de03ec0878fb503a208ac25a80e3057a4d2c046844b0cf1043e7cd844d07ae175c07e8f231f523ee43908579038a03ec0848fb30a2a043c10488551d463ec422594e122b9082607e8eb71f4611347dc84a51e463ea4390877b041212bc4e68fae84131dec0ca80fd1d6e3e8c04b844d1f7212947918fa90e420aac0e280691f6e08ac07d8209269609047d282f5240e19544e682491f5e47741e0915d1f61113607e820928e10f5e7dc80fd1e463ea47cd81c502123ecc28a84a501fa3c8c7d487210556195c44087750b11043e07e8f2301ba082411f85ff0e3a2fb207ecfa11f6e03ec07e8fb9021e3e94133808d22e63e7c20b805507ad043e0878fad1f6e03ec04681af082e111c213cf9f07af248c3c440fd9f423edc07d80fd1f4a043c7d68cbf011a06bc223892327de2032087cfb702123ecc7138fb1116a3eac1d784270bc60a6c07d9173035e00ec7cf892303e20f5a084cfb701f6115404681af1f6211347cf81091f5903f67db80fb01fa11540468fb1089a043c7d640fd9f42185407e83a90742320207ec61505ea3ecc0378fb704564c547da82b301f646e433782611f62043c7d684b7197e399407e822d1f463ea40e58f9b03ea3e7428a875c8c2b3ecc0378fb704564c547da82b3017e3e6c28a8615237219bc1308fb1021e3eb425b8cbf1cca03f47d18fa9039607d417e875d1f3932066408322821304247138de69e473e9c15d8311243e45d2790c417086e103c1dc8faa997f12dc07d806f013e458c15c8fa901c608b415381d103963e6c7da82fd0efe32fc3c5824b0e6a07c41184cbf997e3ecc226918900464f0a436c22b0bc6177c7d6886d1f713c762eb8f071f620ad47d182af1f4a0af47dc8069052e3acc3bd86570e423c462cd8fb49e0f0ad47d18097055e3e9415e8fb900d20a5c07080dd01e212643be87930cae1c6439085911f69004e0e2806905fa3bec95392ed2602) (ReplayFast.packedGroup 6 0xd409c8fb9023e21ac05881391f720af47d0811d05723e8c0cd82f50e79047605881391f720af47d0806b023a3e741598fa50f1a070c0708095049e00d498082f7254d047e05881391f720af47d082b91f460acc7d2878d057e3ea4070811d1f3a048408f8dfb1bee175c2fd82ff1f5904e605881391f4a0ab41578fa31f420aac3d4846d0bae4a72236c2ab0f5202c409c8fa5055e3e841568fa303ea11b40328fac88db02c40708315806a07ea155c11d1f3a02c409c8fa505623ea41568fa306820abc7d081f501c2093c01a92bd04aa1894089413982723e847d383150e7904e63c681391f6a129415544278f1a17ac50b873487ff0fb47db433d810a105c8c541398f1a093c01a801f00660cf424c84a3093e1dfc7d88fad1f5e175c14481391d3a105c7d58f331f6e33c4213876324e61de416589c10c2d0cf63c682ab8f0a070c08e8f9d012a093c05880e1006a01ec1558fad0bd6302417d42ab83f6462c2eb84172731070e05880e1019a04747ce824f004e00b405b80c1038607047da8fa912d6042415d8fb91e663e841558fad1d8a25fa155c07b021711547db40b1804e00b403d80b101c6042c7dc8103035e4bfc7d241859f5e175c90d41179be225fc799410b822e02c40858fa90242047c01a8dfb1bee36bc2eb85fb1f5a044c016802700f602c407180e505563e84127849b02123a246f8874b1e65045e016802700f602c407180e502163ea41558fa100d604747ce8095049e00d4019872f1f6a070c9e78faf093a3aa499a87cb0496097c7d1819b05ea0e041c691af059a3e92058c6151f4604747ce80b11f5a12d425784b71f6a3ebc7dc855724ad02c619e8fb105563e841ff86151f4607d4248806b023a3e7404a824f020e37e408b8fb9097212cc7da8faf0386155c6f883b30bc24a9c3be882f0f2e4a8405885e70bda39b40c2893508da0d0c28c861f1cf9045e0fa8491023a3e74127801f00ca17ac3d88c1f102a070c08b8fb5076612c47d7433d87fe18547d18491019e042c7d482ab1f4204747ce824f005a12a419e84ab1f5a3ee47da85eb0386307a1ffc2ab023a0edc7ce80ef1f62129c7d784ab1f6a155c2548fb90c0a3e840778fb109523eb42f58bf0822f124406783ff0bb23ccc20b808a821704747ce81070066045c40d8797021612e4259886d1f69042e08b83b7023a3e741558fa10242047c0198dfb1bee042c2eb85fb1f5a203417fc1c1049e00d460f82f78936044e9e78fae821700d4440810b049a3eba085c035022e22041db811d1f3a025412781c105563e84035811f0242215499a87bb10364ebc3cb8107006637ec6fb825f0cd23e8c38c872b03ea0d046dc88270d62044c0c482ff05ee169c31c810a910304747ce803510361e5c08380331f6a4f3c436cfaf1cda0d04406485590aa3ed4250886b94f23eb242aca791f5a093424d8fae9037045c1db811d1f3a07041558fa100d60254090811f049e37ec6fb85e1103612542498fad1f5e17ec90d481b822e04747ce81c1012a093c1558fa100d60edc2f0802d004e01ec24885ff9d12038a1dbc027005a01ec07280ef01c612b47d84117823a3e740e08027005a00cc03d8fb90bfe039407780e31f6212a425584a71f5a3ed47d787210aae045c40d83b7101b097c7d1411781de3ec42558fb5094e3ebc2ab80bb022d17fe7dc85ff023a3e7404a824f03820aac7d0806b0efe4cd4125880d1073177c7db480d85563e84019807b04be3e8c6048f4c8eff128c24f886a8bff175c7dc811d1f3a07041558fa100d6093c019825f1f4607d41a085ff04aa18947d78c1f006a12449e745ff812a093c95e938d0946127c30c8fac855734cc15545f98bf217fc358473d80f64bda190c033047d0aae019823c849f1cf414b8033047a1cf41278fb9055615ea151c32102b5093e39e8297020e00cc3bf84ad096e12e42598fb11f5a3ed47d782a3048a0bd46f8824f1f36146c4558321a30e24d2127c0330e7a0a5c15182451bf637dc0908321063e3ea4a4b824e85471dfc33285d709663ebc25c8fb5096e3eb439e8297020e00cc03d825f1f460a8c7d4838b1caa0bd44118f9a8eff1cf414b8027005a00cc03d80e304be3e8c1518fa9047e3b6c766473d9f420a847d182970c2b00cc12f4503838e070c72d444d82c23e6a11bc5df055208cc3d88781089900a6019807b05f2126407785d7006e01a428180291f4208147d18097054a4cd43bd86530c4a4adc7d740298a0600bc014807b046e025c04c8fa31f5e0ab425783b4846f0aa4034849901de07bc03d92a7266a4c043bd823705fa3e9c7d482b11145140e0178029038e07147da8fa9096a3992260c2a90a3617ac777430f8932128c24f8fb11f5a3ebc05085e8849f0a8c7d14243887a3eda0e9cfa9038a3e6c0e08e5082ef01ec0b040098f62490c40a875b07fe0024041415982be3e9a0a5c09704c64b1a07ec24b1e9901ee03d8f3301fa105c0bb8fad01be032c281407b81fa01ec7d881771f5a037c21d843111023eca07ec07b1f6203f40bb8fad0926186207ec07b1f6203bc0a581591f4206f407e81cb039e3ccc7ce8fa9012a0a9c9cc40ef81de1e120a5c5d702ee3eb40a58f3303a6111c7d581771f5a486c03d814683a705dc7d680df0825052e2eb81771f5a01ec7d880df03a6052c2078e4f0772))) (q (ReplayFast.packedGroup 6 0x47c7d085eb01623e6c03d844b002e1e3417f8fa500cb0bf47d484431f4d005e0858fad0946047c7d085eb01623e6c0df809500d2093c99a877d0496205426585191f4a109c0328f33002e001c202815324b114660588f9b023e3e842658fa705fa3ea40858fad094606fc127809500d24cd43bd844b0bd601ec45144cb82163eb425180b11f3606fc1278095023e3e842f582fa8897042c7d684a3023e3e842f580b11f3606fc04a824f05ea0bec17fc10b1f5a02c47cd8107004e00b403d80e501de038c7d884ab094e3ed44118fae823f00cc08f82ff0f1a14747d242ff823e112c01982ff0599112e0858fad004e00b403d84a3092a3ee47d882bd2621047e019811f0576321411e433d8e5e05fa166c10b1f5a02c47cd8095037e041c12792ed0a2e089e7d9851b02af16647da411f9f5205d40858fad0162009c016807b023e0af40ab8195892212542ff41578162042c0ba811f057a0edc7cd81bf012a3eb4034824f020e01ec99a85e1032a461411388ab1f6a12e40ab87190b21055e6dc8127a7063e8a08fd07f12d218043558126823b12a47d8410b82123ccc08f85d702160bd40588f9b049e00d408e8fa105fa3ea47d38157016e071c0df814f1f6a3e7425a839f1cce3e8c0fa823324861d6c19e4157823a3e840588f9b02160bf47d4824f023e175c0ab830f05ea01ec7d382cd1f4a110e1ce8380859b093c3c68157023e175c60f8fa301623e6c08582fd1f520bd453d82cd012a0e3458242cd8f1a29ec166800f25261f3a187c2b1056e3e947d1878d183d04760ab810b05ea02c47cd806900661ceca68823d1f4a3e8c15d878d1f52071408e8eb306ae49cca69415782ae0c3c7d4415782ae3ccc060811f0bae042c17a80b11f3600d401982fd1f4208f47838eca861f055c7998491006a009c016807b01f6038c15f8fb90e623b420abc49102160bd40588f9b004e00b4019807b02ae3a3c3ae8fb91c263e8417e8fa9057e3a7c071415782ae02ec24880350679055e01381571d6a3ec20abc0350922041c06080b11f361d6c3c181572316042c2248fb30a2a3ed40828fa509961d8c939875b248602ec248811f0216009c016807b01c60c3c7d085fd057652e47dc8fa91f461dd41ab811c861f047c2eb810b01623e6c013807b05fa4a7411acfa909e23e8a082c0b11f36009c016807b0209047e01a811f03f504162a981051f524d2c17e8fa0824711dc30c411f82160bd40588f9b006a00cc0708491096a12a425b82451f6a3ec47dc8fa1038e03bc208841702120ffc799410b81623e6c1278107006a042c24884b5095e12a47da8faf1f62071c04c80ef25da14547d9811f08221114749411f821612d47da80b11f3612440e384a91f6203bc12784af1f5e0264034877d0f02033c00f840901163ccc9d88fb6821700d48c580b1082e042c8c2876102123ccc0918fa1023e3e9411a8e8f088a070e0e18faa846b1e3404241398892110c7478fb727923eaa08fc03300f6047c157830e82470424799810b230a1d843c5824b082e093c09281231f4a02ec08f4123882e093c0918080824b52cc091c0070461042e20b80b11f3600d403d8dfb1bee14647d4844b016e03040df8f9d0246049409c8fa103f608d42fd8e8902163ee211ac24f006a07ec2eb8235146a1ec209cc2bb0271112e28c8fa9082e02c47cd824f020e00d4013802d02aa04240fd8f330bae3a3c2248fb11cca03bc75a844a8a33105c0588f9b049e041c01a8027038a05540fd85d702123ccc74784491f623ad4077811f089706247d083718bfa19e20c4c92505f5047e0588f9b00d2093c083803503120acc15782b1055a3ee47d08fa91f46071404b811f254e03bc7d8918b08923edc2ef8f4d0496112c3c58f331d1e332a0c7d2031e990626013802d00f60ed209cc02d004e01ec07180b11f3600cc6fd8df7037e3e740c781230bf208fa08ec02d00f604747d281391f42062463e430f861e3ee42fe823e862b0abc113c0330b11062608e8fa502723e8415780b11f36071404b8069049e00cc24884b5095e12dc2f093351f6a3ebc7dc93af0ef61894903872105ea19642eb8244827302c47cd81c5012e01a412782fd0272124425a84b70bc23ed47dc93af240d04e60588f9b05fa07d408e8fa5038a025c034824f006a009c016807b023e1edc3fb92a704aa0dc43278fb905660ed208ec0b11f36071404b8069049e00d48cd8faf023a3e8417e8139023e4a9c249849d1e223ec209cc491096a12dc7598fb503123ee208ec11d1f3a049409180b11f36071403480331bf637dc2fc813901c2124425a84b7048a3acc7da8fb905ea06260ca9206827337dc6fd811d1f3a048c09285f90629047e980888f1e99047630c810701623e6c0e2811d0312093c04b8139023e3e8417e82271f6a00d40fd85d71dd6202c7dc4139896a12bc7da85571f5d047e12780b11f360714034811f1d661dec01a81391f720c542eb919b1f5e1894329446da5da0bfe17a8240823f00d4248811f027317f40fd411f9f72127c30c411d81623e6c0e2809700d2093c3ca87970ebe178408e8fa10272047a155cf33038733c47db4139857a3ee424c8fb10eba124405880350e62462c79984171d1e021208fc491006a009c016807b01c607ec2fe8fb909323a2208ec795260207d417e82308163) (q (ReplayFast.packedGroup 6 0xa624882af0456004c03d85e908163ec4085803b230608e4014410b82123ccc157822b00f617a47d8843d01de042a0bbc22b02123ccc03d81771f4203f41578eaf1f3e05640c78fad0bd2041c7d8415982123ccc009815900c90656103823e831f0424799842b00821244009807b1a5a02047d7875b096248dc7da84030f123a1c76a417782963ee411581091e6601ec154815b268a038c7d18009253a490c3ad81771f5a128c0ba417782123ccc79081091e6602140408043010e3eac74783b9088a103a0adc2a902123ccc248815b02ea3eb411b81f51f464df40f88f9e82eb10ac3a5415b82123ccc0438064829701ec1598dfb1bee3d447d34127892a1064441411f9f7212e47da806d01de12440fe82051f3e3e8c14c814b022628a208bcfa50f1a12dc2578fb91f5e08fc0fe82051f3e3a147d14113838e07247704107820e3ed424b80ef1d5e3e7c0208fb7087a042e5808080820f12d40fd810587720f0410440fd80f631f205dc01300f6145c3fa40b785361e34009807b0ebe4c0404281251d1e0bd40b340b1897a1e3453840839f36071430e40779f520e349da406580ca3e6c115878d1f4a03bc7d8807b00ee00242f48fad0856166c7da851b11ca130c556406581de020c7d840099e661e347d280ef1f6202ec009807b05660abc1568fb91f423e8c2ef929d00ca3eb4215800902c2020a032cf3300ca021e009817680cb03bc7d88f9b00ca020e2d18e8e80cb1e347d282af1f420ac47d482fd05663ee42ef82ad1f464a74921875b0f5a46140778fb1016e05540028083082e10dc9ad8faa806710ac734401780f601cca5c8fa30ec649cc3ad87e700ce08ac071934b057a0aec7d28fb91f521e3424f8dcf0eea0d844e64013806a042c7d6801309220bda009c027005a01ec0328fb50026005c7dc84b901c63a2400980171f7205d40328fb5023e06540198fa102163eb40588f9b00d2093c013802d02124c546f88f331f4a22c40438813102a092c3b28125029e0212043c10b1f5a37c400b8fb900ca3ed40ca84b9006a24d40894017802601947da8027002e3e7407e8fa5010e3ec40858fad00663e8408f824f0212045a07ec10b1f5a00cc7d080651f6a004c013802d0212340c7998aa91f61004e0ca80331f42042c7d680b11f36093c07e81271f7217ac0098fa905620adc7d28fa30faa4a747d887b1102a3aac4ff8faf08de3eaa07ec0e1032a00cc7d080651f6a042c7d680b11f36041c05b80ef0f1a3ec47d2810505660ab40ad8fb91f461e2c2f580fc824f06540198fa101623e6c1278107057e0ae47d48fa3038a0bf47784033824e00cc1578fa50f1a02c47cd82bb1f52071478e403381623e6c0328fb502163eb40c78127055e3e943c680b11f360aec7d481c5056a3e8c04b824f020e00cc2364127832a049c0858fad01623e6c083803302123ccc21283210bae100c4089185047a0bd48f5857a832b01947da810b1f5a02c47cd818f8a2e16647d9412780ca3ed4013802d1a063ec208fc027005a01ec07280ef01c612ac7d84065806601947d0811f057616240328fa1023e0aec0588f9b038e042c7d6851b049e041c0c792ed012e049a0c7c0330329047e0328fa100663ea408f818f0f1a3e94157819585fe175c11f418f9f52042c7d6810701623e6c08f88ab24f201947d081c70a3601a412792ed1d863e8c15a8174823f01947d083151f4a1e3417a80b11f36071c01982411e3a08f2032c0b11f36019417e81951f51019608f8fa502163eb40328fb90bd6063c0588f9b038e146c127810705fe3bec9764195823e3e940858fad00ca3ee42f5818f0af201ec17a8fa7073a0e249848338831f042c7d680b11f36041c15682b11f463ea417e818f1155019608f8fa501623e6c0e3810b1f5a146c127810700f60acc1db817525da0bd403241758066025c406411f8f1a02c47cd81c702163eb428d824f002338fc6e880110809005e0858fad01623e6c034824f012a06fc08f8fa1076a3e94166878d0bae005c7da851b09421df440a94cd0809005e1da82cd023e02c40ba907f02163eb400b849b1f5e28fc3034017802e3ee40ca8fa90e5e0ed47d2830f00f60ff417a838a87fb025408f8fa101623e6c0df83b51f4a1e3416685d7049e0bea0cac3b51f4a047c7d080b11f360bf40ca43b5802e3ee4013802d00f60acc1db83b5002e3ee40588f9b037e02540858fad00d2093c24884b3097212b43be8faf1f6a3ec440a83fc859b005c7dc80b11f3606fc04a810b1f5a01a41278fa50f1a109c3be8815059a12cc25c84ad1f5e3ed47d883fd8766146c6f883fc859b042c7d680b11f3601ec00b8fb91f4a0c3c166811f1f420bf47d484431f6a146c016802701c61e340df824f012a01a4213877d0f0e00d491487190b16155c0894443805a009c90580e2884f02c47cd811f1f420b3417e8fa91f4a0c3c00b8fb902163eb4013802d00f6124425080e324163ed2166cfa5032b0c3c3c682cd02163eb4013802d00f60652187c78d002e3ee408f8fa101623e6c0858fad006a038415f8fa905fa0bdc1664017823e3e840588f9b037e042c7d6824f0bd6128c00b84271f4a1e3426582fd061e3ea2213c01702163eb408f8fa10bd602c47cd82ad05623e8c7d481f51dea0bf4260851709963ed47d980ef0b2e3ec200bc10b1f5a) (ReplayFast.packedGroup 6 0x5c0848f33010e3e6c0e38fb5000a1664747400581fa3eb400480051f42005c0438f9b038a3ea403d807509e23e8c14d878d01061d6c3b1924324e64a741658d390bae09847cf91fb03f5020e0588fb101fa3eb40848f3300121e3406080851f56105c45d401781623ec404180fd1f5a00240028fa105360424799878d002e3eac02184310172249404c8184802f03bc7d1809f010603f47d68075001200147d0829b02123ccc3c6806700f60ee400b92a701323ebc25780e305723ee405b85d7124a105c31040b7800a3e8441c8958802f03f47d680b7231602dc04180fd1f5a00240028fa10f1a12bc7d780990822175c00b8a7b1f5103be0588fb1010603f47d68009000a3e8414d81091e661e34033807b012e07d460f8eb3254e175c3dd877b0ebe03047d583b9016e393c908840f1f5e3ee407086251e3e095432a838d06b2226c7d440b782123ccc00480051f4202c47d8875f01823eac07e8fad082e111405b40c1808610c467540b1810603f47d68075001200147d0829b02123ccc3c6806700f612a40588fb70456038c15c8fa3012e03049538c1f0ebe175c678915f1f55030605880fd1f5a01d4254807b1f6e08ac07182bf03a502c606080fd1f5a041c0588faf1f7203f47d684a900f601d408b80ef09e23e8c31280051f42020c004829b239d045e0588faf013203f47d684a9010601d400480051f420a6c3c6807b022e307c00b8234822f03f47d680c1020f175ca744017810600240028fa105361e34009807b002e0bea077c0ef1f5103067dc80fd1f5a12a40418009000a3e8414d81091e661e3403d8417089202dc1ff8fb70f9e21fc2ef84550eea195c1b08fa8816303f48cd8fac810703f47d68075001200147d0829b02123ccc3c6807b0922021c05880831d1e3ea42788fa301823ec408381171f72457c7d5804300fa1d6c7db92430bbe4a72060c0c11f6a00240028fa105361e340848f33010e02c40418fa901fa3eb403a849909263ee47d780a112d5045e03d80fd1f5a01d40838fb9093e3ebc2488009000a3e8414d878d02123ccc04380b101063ea42788fa30bae4a7431092430eb604e2083c0c11f6a00240028fa105361e340848f33010e02c40418fa901fa3eb403a8ec912d5030600480051f420a6c3c681091e66021c05880831f5203f47d6807500f6125c252849d1f623ee47d782bf24b902c607e8fad00ea01ec3ae8fb901623ed424b849d1f623ebc224925d0cbe393a058c75d1f72030407e8fad00121e346ed8fab01623ec4224880b1d3502c60848f33018203f47d68009000a3e8424984311f5e02c490d40fd820e030407e411385ea004c03d814f05f1042e009807b02a21132083c0051f4238fc0848f3300120a6c3c681751f6d03f607e8fb1001200147d0829b02123ccc3c681070bae3edc0ba84a11e21041e07e8fb1001200147d081091e663edc2f18959105a3c4207ec009000a3e8414d81091e661e3421284951c7e1d2a03bc0670fe64a9c05c88b10eb64c04003808502a608c200bc2fd0899001600282bd00124bf40028009002e0a5c15a8fa305763ea420b878d02123ccc009807701fa1d6c0428fa70b46057c74740fd812e1e340848f3300ce1fcc077c1c91e2101de15e8fb9094a3c4200bc005056a3e8c15e8fb900121e340848f331f6e005c7cf88431db218943e78faf0ebe11bc6788faa802f00240028fb702123ccc14b80e100e61e3400981fd002e3f647d58cf10ec649cc165826123f64f3a00bc1fd001204247998005056a3e8c15e8fb9052e0384069807300263ebc312801719e23eac030803907723eb42158bce800b01cc03d80051f6249747d780ef00ee3eb2077c0051f6201cc03d84a901dd01de0028fb100e601ec03b8fb5095603be76480e280ef00147d880731f6e00240848f3300f608ac07184ad1f72177414f850302f90016039800905860424799807b1f6e08ac21e80e300ee045c7d681df1f72047c25c84b3048a3ed47d782f502263a1c28d82a3126a001440a8765006501de7db8009097a0b0c03b83711f5901de2eb849102123ccc21e800903be3ee42598faf04a64a844158e0880133e940048fb680cb18943de403ba9a24cdc1494033884a33aa014c1f1008233ac10e87770ec500260848f33002601ec11580090bae00a47d080fd1d5e05647cf804100663eb42ee842b1f72020425984b90eb63ebc7da9237126a3e9c28d8e7b1da900ce0848f33020e0472014c009045601ec2ef85e31f723eb4159828e801300244ab800900ea01cc03889c300521b6419480d900f637ec6fb8f5080533e9c004802900ea01cc30280d900f621841ce9179071100a60848f3300e63e8403a8fad00e201947d482a7010605d424a85a31f6100260a58fb904560424799807b02ee00a47d086050552056c9a280e31f4600241588097253a3ea498092430eb600cc04280871f363a3c0e282fd0eba0622019c1091e6610dc21f8fab1f66376c3ae8ea71f6900a60bb814b1f7208ac0848f33002601ec9a5849100523eb44b4803b1f62129c25583af1f5e3ed401993371f3e063c0b380648067042479983b3006620449d7809908560abc03d8dfb1bee0bd4089836d00ca0c7c03b86e680770424799842b0456004c6fd8df701de063c7cf933703fa1b647398fab024e010c40a876519d5)))) (q (q (ReplayFast.packedGroup 6 0x10ec7b940818102440a14cc13d02763782092d179024a1cda14bc60d1ad90a3e3478346850f190c18c427f86ae092a139c23f1d5e16cc2e7425b8cea19cc99b94dd0c09095e16c86412a15095632d8f7084a7190c16a8169257d093e22f88a508b9092e1738f168487150428542378ad605ec2ae42358ada38ca0a6c151029a48ca119c6b524a508c6256800c845f190c8c742278c1e16a431d918129cd04be2b7812f0eaa24aa10ec6b71cb108362c781eb1c010206040911e81070d340414209826a529a0b3d3d302cd081e0528571229609ca102c6d7064a53e419441f5a9d60a2a0efc4c90a8d074e6c1853b15a1071e0e2853128b107160e285350a7635020e2caab0a5a2ab20e1d5110cf506fe6e58f4a835b054c082419b8da6538a0cac32706520aec0ca418f82f60d5c7878de929ad06362a0916c8313119c8cf8628827304e43754185a39a0c120bec6c1268105de31e821910be477ca9085c482eb4e3c7074171801e180a0b4c2250452190c9cb415f89a61afc75d415b8a6a275a0acc6ad05d60ba4859925a82af04b40998b2e82ab16a43648690829f1b542c686650dd9052e30686bd25bd04e61d593150de1049e1e2918a824b0aec50240cd819a2892091c20d02460f3c5e5412387aa083208fc9b9026a04b455f411d81ea02ca08bc8850dd5044e1ab83651a2d042e15383d682131d3434285c2820f18ac7728344820b04b40b8878f1ded03f62598e8081df0f2423940c38c860b5433d40c18c8619ea05ec6bf17c502ee01a8023027d02de38983aa8163411c80a81691ed1021e85f80871ffa05bc7a4408782da05ac79d40858d421abc193408385aa0eaa040c41f08623e0203ec2a1183d01ee17086350432540c124905d03320bc203cc56f026a48d427e40778d56496a033c6450ba5010e1b282e702a614d414340338a5a004a00bc5770a16113ca78401389a60f542b684f480230b7c91c88972281003e356869f0649003615f8ea0801301bc2299462800f1dc43ec835d06ca2a32002c1fd1d5e0894a02902a8007000c00281011f4a0a747d482991f460a7c7dc829b1f42030c0438f9b02123ccc0038fad00121d6c2bf80bb044d002600281011f4a001c7d68003053a3ea414d8fa11bae3b32003c003053a3ea414c8fa3053e3ee414d8fa1190a1c7a001c0050192000c75a8e888007000c7d0800d1f4e0c4443e4003801a3e9c1cf81091e6601ec0018f9f03e2001407280cd001a001c3ad924304620bd400480171f4a0b1c7d18233010e3e6c0218e67045e06fc7ce400980063e7c0f880070eb6490c1188fa7001a001407281091e66019c08987f3073e003a003c0031f3e04247998041010e001407280cf00fa3a3c74480c1006600447d54003800a03240848f330026000c74480770eb603047d580070f624c0412588150012025c04c8fa32a2e3eba004c1091e6600140438f9b1d1203047d58e8f01ca019c95391f702163ed46ed8fad084a22bc0194007800a021c7cd81091e66000c74480770eb603047d58061000e04047d2800d1d1e039411982310bae044c0a980091f6e3eb412d8105088a48447dc400782123ccc0608fab000a0324063801303de001c01c803307723eb203bc00d02123ccc0438f9b00063e9c1cf800501ca019c0098dfb1bee490c00787f3022606fc118819b1f3a07bc7d1818d04ae1ccc0d6827f0e2d003e04b8095001e3e8c7ce88c30461000e00280e5002e3e94040838d27b6001407281091e6601f403c800300ed020600b8fa5001a021c7cd8005019a0424799807b008601dc0e38fb51d1201e43ad924301023eb45548fb90e5e0e1a040c0051d12033c06480c7002602040918faa810301841dc803903de08cc2eb88a480f300140438f9b1d12071c7da80e502123ccca2980851f5637c421d8fad1bb63eca03bc0171f4a021c7cd800501ca033c0848f3300ce1fcc95392591cee1d6c9808007010a08cc20b83f70bae104c7d64043810e3e6c00280e502123ccc04b8095017a3e8c7ce88c3189500466e48fac801b00141df800501ca04247998067010e3e6c7d481c500224a9c98087f30eb6033c0218fab001a3e8417e927d05f6049403b85d700f200cc4528fac801b00340848f33010201047cf81fd000a033411e4081810e3e6c7d481c502123ccc033800501ca00443f9875b01023a22021c00502123ccc0608e88802300340438f9b1f5200447d082fd125d004638e800d9f5200140088fa10086020c7d58e890026025c7d1820501323ebc00280c91fb23e7c006800305ea021c7cd81c501ca033c0848f3301623a3c040875b0f0637247d688ab02ad02060848f33000a039412180808163055449393de810700141df804301323ebc04b8fa3000a0394041876324e60b2c1308dee810704241554043810e3e6c0e2800501ca042479980670fe61d6c03b80170086070c7d240779d120012021c0871f3607140848f33000a039406480c7002637ec6fb8fa7061a0c5c0218f9f0082090c05c404383fa39ca00bc101000900460438f9b1f52071400280e502123ccc93e82f5010e3e6c7d481c5000a039406781091e663a3c74481011f4a00447d58dc91f5a109403b8003001e31c4a5940118086030421880b90eb6003c9218230801300140728010800b03f47d68017000a12d42818fb4800b) (q (ReplayFast.packedGroup 6 0x3aea064d46f0192168c0d940c992c20324a37451b85c2052a064c0c90a5214fc4a3856d24c604cc46645178c7604c2248c34d04650d6e0998f2682b714ec97540d9825a4ab206bc5732a5101d60a982df107d01be4e9800b13ae01d4038806f004e006c0a28087026616641ad407fa9c6150435088f880e7002c4a1807f00e615144b0407381ae002c039922701b101ce06b851712ce035c00581b313c64f5c4ee815b00e601d43028647001624ec248940318c6263228bc00b0c4603660d989dc81af145c8bd896701b2035c28b917b236e1b4c1c4800b127601d4039807103664f5c4c689d706ba054c81d904f0bc6414228bc07f12c1144e16f930a89430d5ca4a913880ff4ddc03f42fd86a20a3209bc637268104c637b944a821718e481f40c980ea01bc22e407fa8de01d4064807f11be14fc08584a30959042e30a80c911ee51bc03f88df07960f7c47681ab11e2489c064946f00fe237c472853f11f6145c6d088d4818b18ec9a0407f819251bc30a893b021604dc094841700e601c4062852911ee239435f8f4709a622843f082fd0af2144c28d807f213a40e203fc8bf00ea01c403f84a1208604c41c9451b81da4a2203fc07f0ebe3a9c1c9451380ea01c40378f490a363d9a17ec5291e8e22843f08895107a1afc29083930262166484e40c591ee0314472413180e601c41aa82fd06462352062c6bf0a5a3d1c45087e100e601c4037928907260b0c1aa80c4821713940648615004e006c085813111ca051429690168263185406488f6821714a408588f68193185403a807100de009c00d80c909ca051404385990262282c099835b9ffa404c28d9018826301c4037801b004e13940a280870a5204cc085c56d24c50326a378417127601d4039807100de009c00d80c9036e051446080870b4602c44f49141112e22848ef87e107260d54191898f1dee054c1ad813120863d240859038836f51bc29f946f036701d4037943e8193187ca37861513ee14fc35b893b0c2a035c064807300e201bc04381ed036e06d450595290c6606cc4cb832306aa26ec50f86f9288106ce06b80c900e201bc0f68087036604a430a88c528de105c49d807500e60b7c77b81530fae410c7a4903920923ef43f18513007a3c5c825835b0b36411c085c4950215187ea378615127601c4037861f13ee28ec29f80870252253c4dd45179276036406b82f506ba0e2428b461f9276187ca3780d901ae01cc038853f0c520bd41c4862b21364122315c0d901ae18a417a8389127614d4038806f141e54cc1ae816d208118a6038806f28de14fc0438129127636844cc894f1311187e039807100de009c00d814513f2021c35d85290dc64a94450898f0fc237b4191451780e2187c820851721a918560a486148c3f01d403980710c3d185637780d901ae3fec1c486151275187e84b904e8c2b3fec03a8073001626344f3835d0c2a1ba43688d9513b9187626486768c3315cc82a46178ae6169230ac07300e253fa2ffc1290a210c861908f932956448a2fec6ad0d461aa43578607280e25a2190ce7f06423e122f6d28901da05ca2f4d2c305de1a243478e368bc3191c8d545d982a61b1a2e2c701218d162e2bb85108a871a7c35085431c2916262d981fd0b9d15fe17091df2652223410885a7290115ee8b585539c9a510a2a4c70b0ce5146604e910689c715cc27145078e1a1692281c0c7011513c6596817b1a19132e104813505e1130604980991f910d1e35f83468963025c04980991fa912be321886e895b14fc255c5730a21129e0e885a489471324a24449d8dd608c42d244939322116202cc0590451000614d80ed0002492a248d13f228a49ea237d39d065911b657e860d15f111562b8856d1671114e2298455151214b454044558a5e14ec656445394fe326429a8ca2889b1bc498a86ea889708640a54449a6d202da1e0c6450782087c85944458d461ab4301418989ae05ec0c4444386a22bf2213c0cf0843037c0f6441f8c1e16a4a73440f8af2455a205c37d0ccd06160c28392880b0d5c39394ac8807478499943ff935e337a0fac0f903e9045e0e7811687fb1c54254875087930e4c9a791d087830f042e643c3a72a2eea1e0ce0d04421752151c17b283e4cca0ccc08505760a8a0c1c19903050efe0738eec833f46cc0cf43b7a43a0ed691a890087670d4438a870f0e121c4ca7281cb0a0d0ebe1d7812d2a250ebe561813514a10e6637c907c871734ec7074371965204d467442f19df20bc21b6c81f10ed082e35686a30d521abc1058756868f1b0435d8cae846b18ec11a4231820608c2190c42312f50b361668736838315bc6f941838382060a121c57304850c0616a830085971b6c16542c78c860b1a06dc1cf02060afc95d80db046208ac78d809d1cd6166c796855724623b04384809b0e0a36ac1489261143a3ac207cc0f91b8d0c7e38292ee862f515477343158c7a4bc2187c6f720c90c16321852a85ff18d448a42fb8c6a3f1a17cc711288d0bde31c941685d318f482e42718c7a09c2166d22728490b2e35d8548858f0d3495f42b7838e349a15ac2e927490ab630992ae85570ee41e1850e81eb03d46e3420180ba0802153c3990e2d0a8e3508f56853f1314320865d08124bca040c081083e10a4210841b1eed0206040829f086a10b47bf429fa202) (ReplayFast.packedGroup 6 0x322c170821909ae08dc64885a928510556a6c80c9160630c460684d7046e30dc2d4860d02aa1b2c29487d88d2316ac12486908fb3225436f477d82f6135c3be47d5828a1adc03985730f2a267c8c887cb0192334c60c8cd519b631a426b821911111f2e8b4820d1ee11ede35b94a88f2b335c3c68b3f1aa21afc1708ab10f0a3caa3c6c1e900e51e0e23384d702f646fc2b046558c7619520aac6bf05c216a430681548aa31344a2b407380e629720cfc6351ae501ce2a885710aa201cc66e812d0f62067a315c8450ac101ce2a8862b0c7601ca3bed19f1e111a46875869080e703243b4889722824b146698d5300e6353a315c551032e1e143ca8cd68aa318ac577855105ea1e0c0a286b70df60fc43be8c3b0f1a355c97d82df12a11df62a88783028a1adc37d83f10aca03243be8535186235543bfc5ab1c2d1df62a882f50f06051435b86fb07e244fc3bf8897112a1fac3f1877d261a30923bec27f227230c41248d548aa31e0c0a286b70df60fc43d4877d18761dec66e8d731ac24ca412487dd1bbe1ecc2a88dd48efb051435b86fb07e21edc3e5877d0f9f14d4669477d8efa1f2ea2682490f96225c8a085691a9d1f2e3f58873244a191c3cc835512651df60a28701133e334c8da82190bb61afc306920f19b204a4166840b0e261df23dbc0c9186230e460c86bf228216ac17088950e8e135c61947a9981a31a43d48219271d1e0e3c287010f0518ae064862b05ea1edc5a18b3f167653643e747b7828a1adc3db87d50c761f2a3eac6b70df60fc43ea85351a2a30ec97d87d70fc609fc66e47d581924e9c61847cb8df60fc417a87cb0faa0324a6d8d568c5703243158b43167e2cec35f87cf8a6a4ae2315c7b70c7618ac64a8c8b0a6a1f3a315c7b7028a1adc37d83f10dae1f6437586f10b1e198c31547d986fa0dfc315c62b0a521f6469f89e48fb3176c2a587628c571f2c3ea862b1aad1f560648f310192414c61d47b7828a1adc37d83f10f0a30d431f87b68f9f0324a6d8c948f97032466e905319a51ede0648d6920a63542125c84d04951ec60bd8d608f5b135ca8d47a9992a29f48a08c8a893b1274376479782f645223cacd69167e354455886bf26b11e3e58f856b19a91e3666e8d1506ae325223bc78d0f1e11f423b8fdc8f1f43742428fde8f1b3f84876848121bd1d261bb8f5f0e911e2e2c786ea8f1330ac0dd477d8b1a1df23c3c3cb0b151e166b48ab10a6a35423c1c0c91ad235446ad86bf28791ca61e593c109e517fe6b08aaf0a6a353a0aac1550e521f341e585ff266501d636680748f031b3c24e93088eff31a49868c188efb15dc9e886a28ef7086461d477983d61cd23bbc13526251dc616c87708eeb190c8b280c28ee3199439a942c8ecb07ac07147638aea193a3b0c6bf2681146607b80b28017002c28c449d80161272100c00b04011136005844c8783002c1e044498016112214cc00b053108c60058230841b002c1064139801604e20e1c00b0385056600581588ebb002c6f0400d801600323adc00b26fd1d5e0058e0c8eab002c9ea4751801653da3a5c00b2a111d2600592e68e7f002c9b4473d80164c4239ac00b1c011cce00594628e63002c7014727801651aa390c00b21651c7e00591628e3b002c9a2470d8016399236ec00b1c0d1aa60058dcc8d47002c6fe454b8016152a333c00b12d5199600591ae81c7002c07144c38016130a01cc00b00711966005913c8caf190c16646558c6e359a329d0c51f0d193e00594448c57509c618461f8e9e4e8c05945db80161b5c701455d8066342a207c12d24c90d0e1248106846b14ec11a428f85be1b2c91140738ad6229c972817b22f21cdc2bc8355051e01ca11bd3f3046d05160a2855d1a8635146a48343081e119c2b48655261115760a285db17920f5431d855c8bb7356c26a85db22f215e48ab8d668bb7356c26a856d1aca359c2d685db081e4c222edc4670c6e03248d3434389ae350214bc60d1799051606481451ab6350c6b0863b0ada1d3441a80331a9d05160a285690c5618ec14b8d4913aa352c23385ab1c4a0924617864f0c860b346a34297852e45e42bc84d507aa18ec2b480c90686119c30f855b13ca212c16687b30c863c2461d43439ae649ac6ba429789aa032432982971ae635bc2d584670c7615a471292b112aa0d0c2ed91548cab191c95842978c76032430f82968ca713541ea863b0ad2032432984670b5606e48b5857b0af221743d286470dda46f43cd86b927d218bc1a187488ca70324a8c8d6c8af7119c2bd464f81924cfa315c569028a03246a28d6909aa359c31b846712aa455c2bc91791aca1af42d688912431051666b8cdd19aa33441ea863b028a35d217dc4d305f518a6233856907aa13548bd8529005620dc41887b3237a510ca00855a8c3f16ac23384d507aa15b475c936312aa429c36e8890846b08d491546158a5a334a2aed32b1ae9139688c910d0aae41ba0dbcd4b07aa35a20d3c219167d0516669852d19a1032637c86f519b501ce2b5855c80e3072c0d381ec80df0e8439f4027847250ea00dce6102c1002e46681b7128e253403780730192002c1978071004e006c272852f028a07a4463892d1ffd01be064854528dd002e00580c90a821852005c0c90dde002c03788da8c2b45b4064452182524ab20d9c67d0d0e))) (q (ReplayFast.packedGroup 6 0x5c432e84ba8abb08ac36e80c0802f1aac14c801689c71adc32c875a80a30f8422f80510a2112ee8bc858481df197420484bb01de180225dc65d081212ea252c7130ce9101e385867a82431c1c20385fb0242138a019c01b02e2196c01980a7094a1664264845d256a05fc8b944a5803605c401980a70cbe197432d84a50b3e1526264878f289d129611584c90d4615742d285290a920b0c9449479094a26c42fb44a5a13212943d4455d8d7636022a4c4af1b7a1ec47078f4717d900ce0b8865b0cbe1b6c19d803305d6472c9c9832280671b6c19d81710cbe197432d86470db208ac192832918ce0cf41aa822b0f1e1a8c294940317da15747a3889717c220cc019417180364bbc32184c90cf248b42a4831f02e208ec37345f795a22b142258a5282e3006c36d833b099219e42a4831f0db2180c007817100dd0aae298853d14c10a2629a853d19a508b622a861303b715b45ec401b8f2a0f0c36d822b03b614a419d822d0c8e196c32e865f0faa1aec635940306b2006c16e877d1e561a8c144401b8cb61f54294864728060d5436c8325064e196c3ea85290c8e500c1aa85f70cba1adc9708015039a006a144cb230afa2c92116c1db0b321b6434b823b0fee1e540ed85290ae645e43ea8e0f112e477c11682dd12d20a2494882aa8fef033c26389f2845b45e436c869704761b6c19d822d039e1b6436d833b0d2e08ec8bc822d039a0c9a116c22b070e038c19384cf035e19e20edc7950fea1fdc0ed865b0fa9076e3ca87f50fee197c32e86470db608b42bc85730e3249c445c91df03b61abc16e92910a15076e64186d906760c9c0ed85908fef1b6434b823b0c020a2426f83b91ca51fd62b986ab0b6a017c1f58e52845b15cc36c822b0f1e169426387f50cbe08c4351822d06760c9c04282eb00be04fc28547f58ae61694263878f0db208ac34b823b01c608b40e7833b064e02144b494dd1ca51fce3028603096a504a02cc28d00b20a423f3c78d03890a2614487e723151a5e30284450c061a9434b85b5024e0a2407087e7819e27ca3cac6db056e151c3ca47d98c262ea23eacbd30c262ffa3e7d2d1008d1ec662c889711321ec45ee87cbaa5604c45a347b18ada1da23d4c63717b91e561f386db0676048c870405f80be142a3c9cc590ed11e3e08084cf0f2653923c6c6130a6e2f623beca8f0c262a5a3bdc2010a1d1b1e32f80e28d2314f46ac45ff955a184c56444a5a3e6498c2b78b331662129452141d383a614b429a8ac48bb315bc9fd4585899207e430c455d95ba36440978b6a8a2b19742048604895312a409344f78afa4792278c14f08161a8a252c4d302661afc7a38897106613e42e0920e8547135c2b582a2890314d42968abc86b72d24525835b164d112e2b78e1c880b15bc2b38b5c82e31b6415882b302e10f269948e5f26cd0e2e37986f51b810bc61ba80e2846f134c09a82f109ed067e2b885691679061616f93be828b010c64a8145168633740398d771ac20d942b5817b108e355a0a2c1e9008634540398d77192a05145a192471569051602180731aee35a464a8cdd06ca0e0c0cf8d15028a2ad419a8ec7050e1dec2ec8d56828b010c6a58c950ada03248828ab4808705141c58185171a0f2402184050d2217fc064863b046d10163e78a8e828b0e2c57740439c1e225c3f58043080a0d94a6b817b08960512202ccd70f1e4d5c66d4043963e29140218b3a85cf18ec381418587160f2417380730226120425281851a1e2cb4064863b046e34320c2c405030a201c75e8515167510160a28404894b330c66b878f0ab9120670788970fd61204a6b92a509e10f260398bd285cf01cc64b8c8f18d22c4c63c8825100218ec2b88ece830b0b9c36083930792201ca198ebd080a0614400860d094a1454414817b0fd61614a79885126024a7230ac7110ce91576064863b10b112069528cc288970d9470788970fd605d498689330422112c619438b83d20e2a225c24706010e2e240861500e6044c225855d07060e2c54e80431a150e2e348838b066a3b1c143877d14de2ab410c86c70a2a506a3bec2e7008630c410c8e0a8d232ac40218d508c2b12042ae8cc3151e1f3c547913f112a1f8c6698153198115760398d1719be2adc89485351ab1112e30a848108961a443be8d09199a1b043718897106615723bec2b707151a463608d4506b62ac230ac48119ae334431d86150d8203247e1444b80e635ac6a6863b089635621adc53b06b512060398c8f0706044c24086b7066a3b1c1f887a8890318ec6448c8b089703244a2423782f615ac11b43ff826a4ab211bc8a725ca205a0a2d2a91ab5044e0a28c79028a044c661414587fe0d5c4d78c9680e70514039820d8d9e538a0aac2e9090218ba039c15519ba35a44f28073028a1adc2b987cb2322355c64a8c3b0f1a2d0c3d88d6105ce1b3406484d70d2235ca0aac7950c761e5403987d502aa08344ed87ca841b05141068c8d05ce0864176814b0fae4b946ae873706aa36b46af420d8d6e15cc8c88c3282ab1f543c681450d6e01cc2b991910f2a05543e5890b12ea27643be89e0834f08348b441558f2a1e343ea81450d6e01cc2b9919129b205543ec81a702f608dc26b8d55043251ea11bc17b05ce032411b8691089635b20d3c0c91676069c5a084d711111f66a6c80c91626) (q (ReplayFast.packedGroup 6 0xf2c17186bb08aa4f9418ec1c50a3d0c36320822b0b9a1a7c3ab8daf0676516a0fac21f03ea1752128c4c7099e088c00d86410d6a09440448281291a4a54338427da806383c62b88a1204e3442128c4c70456088c36e86db0036016c07c93e5021e190410f85930b9e0cec0bcc00f03b20ca2087c01b0c821ad4061834d06e60d8429d87750b46155207cc01b0c820ef410f86b50db608ac36c902b27ee16bc0a0806107f239041dc92211e7209f40bc82511c9203e41488709021e39bc18682b70a8e021c7b590e708560dfa128c01b20560ee479c865d27ee1b649108179045619bc140870d0db2488400a8e6f04660c3418e859f100a021c1bf422380361904111825085b718445c08f4115f1094600d86410db6016ca4383f904a20b6c7248675098e19a406e845505c6111400d835f27dd0b6e00d86db00b6521c22a82e305b611161e581c50889115622a86110ae22be2222c6f30596376423684fd27d6134c09a8b070c722d6216dc01b0db6016ca43841105c64fbc108861b038a151c16d41c5838a18441f4c53117cd0b6e62b8455213217dc9f581350889094632085b30b261a7c3568251065a0b6c94d8e4885b70e7415882db28fe133c8f84223806e008c11183e889fb13f444b86e31c1e1a0c63282028bf33fd47ca905f10a641d2225c44b289d17de35d920e89fb20cc3b484fd27d517b625b944e8b2708fca3693a88b13190411585d50c5a1c822c2c5b3047e003a2c1c6371b11160616586e3112e20cc6de8dd918ca4fac104945f15e5147e28f84cb8d1e135426984cb16a5147e8f484f4890f4a5472444818db2197c11d860288db383c84c88970b264faa225ca790ce5111631f8b0287f3190492d89a70b9d0ede25e8e4886531ab4194438f845617542e783e50ead0dfe5228aad08962aaa1b9d491290a17521b0ca5d0c22299a1afcdcb02c10ca634f8250864f08ac041d4a1018608c4041425186520944193435b855e0e3a171d48b17a509462c4825085b31bd44a24119a35a0462160c6d706fe1e2a0bace0f11421f8444b87eb06b205d4840936685071204a878d7a81e7419c079845e84df09bc6be8535157d09be29d852d159505ce31b84670ecd04ae37a93608083450445087e107260d841af889f0f22225441e889723be14d435e812d1e5604ac0b985ed241e0b8c34780411cf202e41fc85830a3d07e65fd858117dd01462b485ab0505006e00d805104de191c156820f0cc2198c0fc8a6504562ea45fc8bfb0df21af431b82c10d462bda160c5711bb214d45f241f984de006c0288647055a083c33186610db608ac3068c0114ce07e4351846c83f354ac44b914103f10ab615686bb175250cc5dd42ad8d7618345d59433177909be00d80ef00a2132497786790c66190c0d38c730f31069ea4482c3041e36f448681a717522eec5fc8bfb16fe0d6475f41a78c1a2eac5de8c0117020d649b391590492200485a87c1090e09ba028c01b01de13240d385730c3214fc0f58051289e45cc25a88a508bd069e00d822b0582069c07784c9018607a410786bb052e29941ad82ad0a762f62156c5710d761bcc7078dd9112e18fc8ef8c412702307214bc60d052e2f6c533853b0559083e1078bfe858307a47b8801b01de132433c82cb25de36f416c86330186050c05982c117ca46544a2800306b6029462042c18c1a07e4156853514cd0ab636d860d08da299c2b887c6852f183431e8b80841f183460241f98c1a2f9a077c2ad052e0ab45e540278fb22e8200dc027003603bc0f48142804f006c0fc84cf098e0edc112802683f3006c0fc822d041e07a42c2420f8456083c30b422d8456083c30c41f9803607a436c801b01de095411685850c2e1fd40fc865d096a1802116c0bb0ae61adc115853f0c3201440f59199049a04fc393944f2a0a005427085f8824f08ac332950701c503be07781270036095426484cf098e08b43ea4027899e131c1db822b03c6038c332874b06e608ec1608445004e0972116c7e7076e31640f4822d21310ede11594a10cbe05c60f180e281df049c00d81e909c6030c62c825501de1f543f3909881df006c12a83b70bee03bc0b884568bef08ac9cf878f03c6197436345b7845619e40bfc1e30cc903be00d812704aa1b641f383b701de05fca278171881207e2077c0ef02e24e7a1dbc01b04aa049c0618c590a5207a41db84e38ada12ee2b88569168d0ede84c83b682e3197c0b843b797c22fdc1db8bb082e3078c1158764824f17ec00d825502e21f5435d86f30d6e1b6427184c70ae6143c28886a70d561abc26f8529024e4f1430082390cd617dc3db8c590975009e2db802684a70d3412946978a622f922fdc1711166138c00d82550faa1aec37986d9045653742fb8c5903d212ec29487f503c61d2c30045f785aa52841a6864304fa0162271c4e3003605c412a86d90ae607a42c284a70fea1644614865d0c01161600d80c318b209543ea86bb0de614a425d44e38c2e05c4294801b018609543ea86bb0de631640f484bb9bb2067c3098af714ca4d645d44171895a132411594c30036030c1128171041f07ac1d086670cf105c6a65801502e21aac231415d8db20c94193823b02ba07920b8c22b07b20f8439384e3004f08e40138165041d00ce0bd8954803705c432d801b0cba07e200dc01b0066) (ReplayFast.packedGroup 6 0x15c45e786370ae61d349cd91b10d564be4108948082b3010c00086db02b215dc11180ef86a203ba111c04302b2184400086db032a016ca9783e90c22000400281f998022e5c5c08bab03b22ef20acc611000200146008b9715f21bd436086370ae20d8429e8dd88087010c0ac835100021b6c2ba80ef80f203ba0acc00127ca05640648aef004e2f3c16f8637123107162b781352685056602180010db605641a8857500f2065600080ee82b34f9400080050c2214dc5cb86c10dc6225c8ef94af15f101e6a33805a808700040e280010086009c06493e501de4acc10894810b4e13cc2698bc6808700049f280ef000a1b6c3088537170230045d58b9703b22ef40218af90aea54b402d4043975614dc1e78078804f00145c6400183f2010c36d8005032a0ccc2d794f502b2087c11591250cb219146e186b72922011c00086d5029e1ac48c585fc800307e402185af29ea0564322821f29221b6c00281950666009c08983831eca011c13085d7043a0b641409095000242f20cac19503f1081e36d82e283f31b6c11580430eaa016c013822327ee084481583cb000a07e40cf820683f31b6c02d81f8844718fc31b8c38840f032471c41f98192324c6068b130c72081c7a082c3076d010e0138005008505d61ae885882c3197433c402782b2001436d822b02c205e43218573004e40ac9fb821f0446084432c8373066e0c9c12d80470c8e08740fc850505560e0c86a8b8b06fd009e0b0827d0c2605d401383c30d2e44a20fcc7150a1614a418e41f5927e27f47b9842f1efd05860b0902b07961b6c115875500b636f40fa853108722dec7a08af283eb4fdc11587550db6016c1088005068e4acc5748b8926b2295a0b0c613071e05848bc857903f22f920b0c2db0c2600140b0827b03e90586542853d02c10f6e11583bd8daa4c8432d873722f20dec1bc86650a9619e216dc2db071f14c429e85fe85b707a430982db16fe2fec57b86f50c7215c474842db8c2605d215dc0a5026a000a0acc15927ee084415d838f05b62f121c7c00506e90aee0ac82bb27ee0844815822b0eaa1904002838f0a6e14b412d8ccd191617846ac438f800a0aec0ac93f7042240ac11587550c82096c3238005063b0d1c371889522860c741bfd2b317390df62b48c9a86eb4acc5c7435f8d0e13d218ecb8b0e490c36186868f08d90c369348e0e8577065415d42e3866e0c9a16dc53117a90b6699b950704790aeea43815982b208ac166870b00e61e34309800502ea2f64360873722f21b5432d87f3057615e437d8be502461db42b6860b126109f606194a10cbe08ac0f1873c80871b6c0214195864e00149bc4159832a05645e5427ba54a0f0a0facd351b82317467f81d9849224420b0c161197105660ca8005068e05645324195800a1b6c309804282f308ac32b4175800a2e520b0cc6f18fe05d460a41598c261e340ac8bd905be3cba0acc005171a184c5ca412b8ada15a461f412786a208ca00dc34d0ee9001600282c1024208ac36b932101c6133c00d8641020219ea08fd121023e04ac527412186fa198c3cc4115977e2ed416c8bb6821f1a7c35686a50d561ad40ca811502c203740ec858480831af4630400580361904020810f099247c400d86410082001435a822b0782007c43782d722e61b6c26480c30676011c1f88426821f006c320804110de001416b84c9018608ac1e092ef02b21b6c14f833b001a0572002c01b0c820104264932510de46e400d8641008213249778257000a0b6c25b80f922e6048422d83db021d048600d864100824bbc2648257000a0b6c25c84b70a921ad443784b301f245cc2438c870aca14a40f4822b072a372c3ab925b07961602087c01b008219042648257000a07a443783950d6a17542e783cb0d4a112c2948c870aca160207cc64110de132400f83e328121622002c2570c824bbc437822b02b21ad48a986d927ee0a7c09383db06ea475c00292212a0a0c940908c128083006c32086db0456016c07c85731b86088c393810f043e196402080c30cf619cc16b808b06761084023821d1cde51b40bc4041803603e408786410ae6088c36d805b099e490418686b51b86131c13e822b043e19641b082e30b26022c16580390676011c10e81790cea07d4108827b28d2038c15f92cb064612c408a88f90a520c743088aef178e25040208bb2863b4ecc57c41798c8208ac36e828102f2173a186c4c70c8215cc111822b043e19646e187271cde475c91f866f23163ce213ec2d5231e48fc8eb410f8036190413e93250cf603e48dc86410ce619ec2b986b506e6043c16d84b3252a321a16dc64123e1088e00f83e504460e3a13ec6db0036016c25e864101f215cc08782e30de609f41e593ef1b96088a13ec2db15de3d045bb42239b861ad411585cd0d561a9434f877a821f19046e186d920564fdc2d794c481f31b6c00d805b044603e417193e508aa1aec1af8211021e0f2c18e4251899613d2087c22300361904128867b05ae0d7c04482210ce60b0c36d805b01f20b8c9f2810f043e164c18684b70676071400d85cd0db6003c1aa854704f90d7e00d864104a219cc32382230db6016c07c82e327ca043c10f85930baa46848f880df038a52c4a01425184461b6c00d805b01f24f940878641043e164c26382510cea07d41088221061a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f423e849521a2466c8674175800a005c07780c302f20e0c16d86db066601943b982851fb6434c01d865f0cba08f401b93cf02b311f48684065800a005c07780c302f20e0c065864305b61b6c1998ec7043900ee002801701de030c0bc83830196000416d86db0666420c33c8159000a005c07780c302f20e0c36d833300020b6c86990db093219e416b85d7045600ec03292410dba42547ed81bd055207c404980eb105d056616790db2106190ca4c802102b21cec868919b0c09056601083e104be433485685c10c4a2fea07cc3e100ba1442065c0cb002e190c0008005045603bc06181590d6a0f0401a847301f2038406f93fd071200541f8415982b2005c07780c30c86000407c93fd041e4bbc32382ac81f3005c0778175007e032c07c86fb07e103e60ac80f882eb030400b4159819608ac08f81398cba197c351412fa9a208f40fe828c823f03bc9b5801680cb19e400b82cf02f2175c0618261000a534411e803703de4f3c16d838321a6434486d90ad09320192077c4c900010166a7580588197005c00080ef0196033c266855c81df000400b80ef01be131406181ec8077131407086430cba145433c8cbd047a09d401d40ef802e190c000822b023e1bec16680ef025e1ad41e0821f003e00d492081fb099212bc2c791730a92116c29483cb02721c5c2b28017060a084400280270dc6225c419825106e904e611582812902073c34f844c825f005c321822b023e0b3400081250272005c321822b059a065400084af058600140139288824b0b54257411f802e000408f812f000a0d1c32182db25de191c092412f95fe2f845f6812f14d9049636d94030e4a215c54f411f800a081c00b40f98002005c321804281df190c11586dd0e6a19d2021c4c923e1005e02180ef002e000411584c90c3214fc092824f0b1e03ec99d873501c6118c33c86a105621132021c0010086190443780f909924c948dc40f9800203bc021864127fa03e2021c017023e07a4002802702ea0a0c02186e3112e1fac0bf856d02b105fe2b68ce4808705d4141804318b205fa0bacc59000a183413781a70ada05d20d3c04302ff00140138dd882eb339c6c98c9f1a3a076462140438df21bd4998804282b332746c68c41253e346a08fcc59002e047c09cc2230505047e271811e81f3001436d833701f10496264858d0cc20c3438d40f9899208ac07c84490cda16da07cc4c9045605fc33d40f382724c8439f40278d7a009a077c017000203bc079864125de21bc0f4948281e7005c10780f30002132400b82ad0c8e4bbc33c8633034d03ce0f480ef8002005c26480ef0c824bbc8f884b701f21324724864125de47c425b84b3097248a435a94830a9245cc243859f190d03be00b820f01de005c00084c9024a186429f857901e6001436d8333032a201c0ba412581de005c3798001000a1b6c199819502b214a4079817506ba0e4c40088030ffe1e4c3f291430ada04940ee42238c1a09ba077c001002e3164116852901e61bcc00286db044a088c19b829702ea0b8c53280ef0e06280c3e68f14845b00040ac82238992186411581c30e2607ac2b9853f094e08b400286db289e0cdc25a8665075507762b88b4a82b3138c3798158832b2eec3068bbc82eb0654111412586ba49ec2ef93d880f713543cb40178002001403d817506f60dcc8bc873703ba196c36a822b024a0e0430182b1002e19e21bdc00100f605d42bb84c90c3214fc25381e70a7e513c204859082eb000400281750cb61cdc8bc81dd09920f6c33c82b107010de632086b5235105d60ba856500f600041bc8529099216940f48579000a1b6c2298a9f100e074a1bcc37917c22fb41bd801114d90de603d81e905b6383c45087e1112a450c35d8001099205d439286470cf20b0c1c89478853f0cdc1d54175800213240ba865b061a1cda0bac07b0002132411581750c820a7c99286a282eb01ec1bc81e918b2001436d8dbd08a62a7c0ba81d286f700145ce43799b7a056662c815886e708ac37d86d5059a196c39b837b0e160de426186790cca102428a893129f50d8633c93370c090c9e2b8856d16a10c762b692e8861b31cc33c42e38ada15c45a442db800a2f0c0028b8a84b74e149d541bfa846310431c8d8c80f70004115807b29361d5481593f70796419c10881bf09c6096a15dc56d0ae22c5212dc00504b60aec16d93eb2842311216dc2db161e517c58342db85be52bc09a81c50a5a4b0c31b8c4c8577305c6078c110a5a0c3212dc00504b64be43e691b105b60aec57d86f50c721d3216dd3eb17ba1bd4381425b95d20aec5c7407b80f6096c16cc57115cd09f62b88b1884b7096c13e82ab8ae22bda13ec27b0d82159437f82190efe13b425d427b8ae22bea12dc0050ae22ba203dcc5900f6088c3608b7f04f22e0c45382df0b561d1ca158b7c844700145b84195844a00145748b95043202947e64159800a42646ec86c1173903be8ca8143200d01ee03d82790e9a4e9c8d88af71e2a299203dc0ef0dea1c0c3e987c90e9a46c40028ae9172a01ec5c440f38e9e03ca077c0051731010e37c86f51a01009e35f86c11951000602180010db6088c2bb80ef0086088c0ac80010db6065402d952f004e2f3c5bb8bb306c22f1c5d0853503b1042e16f810b09a24e6a111c1590192010c0ca8aef004e) (q (ReplayFast.packedGroup 6 0x5324a95804880971b0400086e1112e217c2b9852905be4ab40948511079645ac02582652a56036652485311489012ea958a4a8053001c0088001009614d429d86c100522d12025c0110a7a14d400386c10a520004370889723be012c06c8f15167503663228394809700042b986c10dc2225c8ef825f1d320f2c9c4851080530b7c06c400780020044003802902161b0437088a10fc222543f188970fd6477c1a8819705be4be477b94c90422012402586b50c8a0cac96b8a91153613bc086c63721f5012e37a8abd09de18dc0be404980921b8444b88730dea16ac71a8e99042a223408683b105a6012a085c6c100021b8444b91df0a521adc77b812911f21a9c1f84029802200a4085411586ae5452085c53b0a6a2f52014c0110a7a1b0400080070dc2225c8ef83510d6e00a4322832b0162044ca8a40b1a7120992014c0110a7a1b6c0588144800f1b6c0088029153e1b6c19a86b704a20fc41c180071d8d00a600886db153e1b6c014857706a202c403c402985be004429e85350d82000436d8029028902c635b825107e2530c1c18e8d002900a669180198dc2225c37a85ab1d3222341e58018802300445cc801114d200a400880010d821b7c44a87e3112e477c0d98ef6805300a405880010d821b7c45087e1112e1fac8ef801125f22e0c2508bac81ef04c45f9402980021b0436f889723be4a2c00886db067200a45ee40b1977e0046008863700021b9444c8131172500a63218351022900662688e628023004400080190d821b7c44a87e3112e477c014952b147900a678a8aeb04fe2bca00cc6c10dbe225c8ef8a5b1e2a2bb2008c6c100021b7c44b91df1c5a004436d80010672055c36086df112e1fac8ef80b10032047c9458b79253e2e8a00cc6db0022000419c81570052016c38c93f7003102c600886db00020ce40ab93f70052016c38c80190d821b7c44b91df112a1bd40fc85ad1dee1b2c2a88641023e16b49fb857500021b0436f88970dea07742f282c50162168c7b693b70ced02c637a86c100021b7c44b857523be3bdc09488a10fc2168c1c9912901620d545b99475030218e423c810a8033000436086df112a20f43f1889d0f5e225c8ef86f514b624e449e8b9f16ea2ef45d98bb725f2084ca6085ad0d960fdc12d84d9003100a69fb864125de21bca808a3302ca00a407b8c2682af1ad476f83f0823f29640ec8a54805316ec20b90f527de421c84f85e5089e3dbc01490f2822b15cc10e8285023e3b5a008c001002204540ab86c10dbe225c8ef88950fc6088c78a9129152d055e0088157022a000436086df05be22543f186f50c6e37640ac830706ae05fa0abc011022a00040ab86c10dbe225c3f58b7f253e2ea20abc6db06720d443218157052e087408fc5e5008d04560088001022a1b0436f889710be4a148b588730c6a22543f187eb23be1bd46ec92fb023e09d452f827f2925055e2bb83510c860a12008c0010d821b7c44b91df0022055c1398aa482af000436086df112e477c00881151dee055c52d41dda3be0b7ca0c4115800204542b281dc822b000431a86f520f9004600086c10dbe225c42f801102290a5e6ee8ed707e104565dd93652509004600086c10dbe22543f186db067204546918aa50022054c16f825106da0c1a08ac5750c860d4400086df112e217c31a916b07960454142c21d0d4e011c2878e6325a100460088d2284ef119c8d28836823f18d489f88950dea1b0416f811f1bb109d60268e350b561bd436082df1dee085427994c9076204343a287430f7613742a6854f28863754a5682a526d909ce78a8b3284df0f4c27c41c9819a1aa208bcc3d253e3382008c0111a3500660a981170a46149426d84d7039200642c3425f96aa3c54564425b8b5a192c1fd85ee84a31bec143424f87ee42e2116c63f1841088e5258b55166609fc59340438992010a105c69b0415053604a84c080d71c24382852a80d301a40a6402580d60092004c0550011087e12d87be841f0abc13942078ad242da0f8c26f15c107be04d875083bb1b9444b91df10be1bd42d5872922d506ce0968b59166a09fc59441a7834e14b429d8a92834f2a4429a8ce0832b14f42988acc82eb000483e81b327c505662b6940a825f15c459b411f8b563a642748746822f054c91d8f1681e3045c37540ef8e9a4d043fd867f0d7e1b042e18ca681d7058c99c84e111f1032e2b8856915e901f62b8856d169901966538535150900ee35f86c1194d005e2b88a4a8003032c00b8643000200ec37d83188077032c00086b7002e001436d80ef01860ccc1c182db1d8e0fc2000c001019603bc00b864300764ff42ae80438b1e186201dc01701de030c01d8643000212bc16b8421008501661ef93ee8077005c07780c30196190c000949902f2175c35b80050db60ccc01d83510aee047c32f82db07063b1c66280588077005c07780c30db6001419980cb0c860004a4c81790bae0b6c1c190d30076019432e865f00b24d547ed92e102b10166869864304c21dcc85e812f00b203c484a81ef05361002032d0d30186105c115867906c2436c16782d726aa4cdc204849901c63f6c84a81bd01d60fb47b2848508fa111c8cd90f88077001400b80ef018605e41c182db0db60ccc0328773050a3f6c86980eb04ee42b401d865d0aba06f42eb8175212a) (ReplayFast.packedGroup 6 0x3da0a0c641043a02d6a3a80148167516c9ce832280c7060c32081410d6a174c35285b300c60d34146918f29d6168433b4063a8ea050436d80270ba616cc12e814300c6007c05a91890a8e095c090916905820c62031c141004e174c35685b300c604841bb823f0671018e0a185d30b6216cc00080b305a602340318039119e23fc8748904828305040c1c34f00ed0506320820902824f9c01380010db6419c136812106ee1b5c0ea82590a8e060a136d067028219049f382d3011e097412bc38d0db6151c12b40ef8d76456c44b883301dd095e0008fd70606403c7a1900b201a03b4136935f170d08ce2b880d981b214f429a8b3a84130d3407a829480f30d3c03c41c799c604cc54a4027804e01dc1a78006826f0cdc84340798aee016403c40778c821ad456c86a52901009e013800127ee01dc9ee81c70576328437a8136838f071c104852904ae001a0e3c209004e071a104c00704120c04123800127ee009c03b93dd0dbe225c43991df1dee293c31b8bdb0b5a18bc2338bd684134fdc013807727ba2bc42b880010dbe225c9f58899046501de104852d0a6e14a403b800704ae322a1c2c1350709082603b93f700024fc410443859e06497c36f42098412225c36f86830d7a071458d4209906608245744257a7ee1904264886f2902095c99286730d3e0e24334874911960e121c7c637161501de03b80010d821b7c44b91df295e20cc9f783cb00562bd203bc52d00ee2bca1c4c4c90bd90e163c5877080ef0004360807686f704d481a42338e9a3b3c37a8ce8804f01642b98007004e0d3432282330d4a173a013c02712b6009c00386410d6a15cc36d8337008e321a013d3f700021b6c19b802720ce0dec72485a321e9009e2b986db066e3cfc0238e47000201242e8802702521aac28485290dbe100c44b902d17110dfe0f1877886fb16343b2437b9fca421c860826b14e50dd62b8848c86e719f4818435f86be1da2059c0b32452187a077c0ef0c7e4fac015863718a90db631b8a74845b18dc1164361814a311a1abc0a51f750d1e04d8fd729750ce636b846f25810cd601780310b710cce320886e8657196c9774081810201ca190c3ad04ce0a4218ccfd729762de45bb854b1fd50c3657e80a517090c1e31b94bc80cb0f3403242a983da040407a828a84274dbc27d41b7855206da0ebc3f7042505960b283850de1075691781d503ae1baa077cde30dbe01f603e856d112e2264077430585821cd216dc6db0d2e1e1216bc6bf0d7a368a169d22925050b3655583d515610abe1fe8412855b177c2ee90a085530f441e78d8e854b260c12489be8537028404d8476852f155c7c64289900a22dc139c28904e610fc21984391eed060e8659077217643fc81981831fed062e0a3818b20410a261398289086a10b47c942899efa10ec8894285a0b63a0c7a7427384e60a1421784311f2d0a167c78437226109fe9708e8d18ed09d65678ad70afa2b92073c573231d02e61eb80b901ce3f82139d117221e10f47bc40839dd2020a12fd0791fa609a484842239f2e0efc7fb4081a316020210ac553250907d60fa8320842744ac88e8625217107e625f8465083211a20eec95d1d364c220eccb8f02a62f52070c0e125c506ce4d2853511b1060669f88e70a6223720bfc19f028a15a42b88b6516a645fc5af417d8ae6144426494c30946129c61441599b4e14d456e41578ae215a459241458ad202f208fce710eba1d6a08bc6bf265904562b6837c82174ca463641098dc2225c44c885f021103be31b87ca8163190c792407785be0ffa032ce3528863754152874080931c543898f0a8033135c36540118dea16ac2e187230e8d001e008800700322a1c29a8caa8033001c00c8011032a2acc56086c100021b8444b91df11323bdc094826515aa145c56d4019802214ec29a80070d8214a400086db1afe03ac370889723be0cd477b816b2099001e00886db000e114c00c8007009200442948a810a6201dc53e4019800e0124542800115021afc00c8a410c6a1bd49a0856b15050066024800700222a1431a86f50a52000400c85691505012600380110db6114c0088007009214f429a852900ee322a024c049002214d4003800118f614d458b857100ca18d437a934110b2009c80083468093004400386db08a6004429480070a6a14f402485770dea00046458e2b025218dc65285692069012600880070a6a1bd4294800100ca18d400c8569194900660779035079604a42c540078d820004370889723be006400386f500221b6c53b863902fa01242778ef68093006452f80070032004400080490a7614d436086e1112e1fac08b4049802214ec5da80198092006400386c10022000437088971132477c05891f90c72042c2988131158d042e0988aae80930064003801100021b04370889918b201240988ad2803300440858001022a0a2400880190a5201de1ef80771ca5042e00c80110a7a14d400086c11a160994094928c803315cc008853d0a6a001c37a801918621dfc6a840198002004429a86c10dc2225c00386f518b200643b485691b35006636082df0031012e1ea857a8053291c2968a48800f001c00880010052012c36086e1112e477c16f92dd1dee084402491950c8a54ac523928109ce491452640498d821b8444b91df1dee4b7444a87e305be))) (q (ReplayFast.packedGroup 6 0x67c0a28521095901f631d800521f636f403e4175802e001a084c1090cfe19f47714173814a119c7f94165957a0f3c558415f87a20b320aec2df0de6080a0add0350cfa1a2495640b78e3602dc937414b8266194a0a0c6c904b501469188050826f150c8f6411185d60572077c6f502e501be2d7832880cf15ac31540598ade08da028c2b100dd00261ec800880930d6c1964017800207a400b80491dd20dfca504049802e01248b485791ee2191c077805904324e445bd8051170501660908255058245a42bc8f710c8e04dc0bb889700b20bfc34182e10dbe069c03381b30221016602c82e1029636a456f8b6d1b6e04b4151405999da01647c14137826e0bfc10a82e108d504de610851b18bd01264658017077a0504077813706aa012410c82f702963002024cb7316e22dec024824b14a9050616f82e1171104de0138c59119603bc00b86db028204dc323821914062dcc5c18b7b0b5606249c841378db604da0a0c71b024f16342c78665094a0a7a088c37d298503de26b820681df009c5bf8ba917f60aac57b82e104922f943c18bee802f000400b40d98a521e1a06bce9900ef225c44a83cb2945005e0f48077002e36f457f863b0ae201f66c0934080ef005c0138bfe80c715b44c3401783d2018c00b82c710e20b5432191d11132225c1a6863b00ee08748c680f708e254ac2338af480ef18ec27190fa80c7005c16388710c860d340138063043a0da45d48bef02f62bda031c2e3232a4d7c54b8b2702b6339202cca990a6a33b200bc01700b2018c002951f170d018e02c8017000a07a4431863b297e2b9a02cc02717fe07a4013801700b2001435d86f30c7e0aac9a04059800a018a00bc001004e01640f4801680c731640f494bf161101665c3951f17fd005e62c91d1112e477c00b8177009329545738f1516e1005e8e8889723be43ec13e801700833c5499e402d84322e02013d3f7005a01242ba80770df6049c013804100021b6c02c827900c627bc03c88ff2681018e32084c90ce61b5c160932102421cc4071833d0676018a016c077004e0b0436b8049024200b4294818100f900b60248077004e1b6c02080010dca225c3f581210aea1bec09382c10676035c017802d291e08fc1028d6305ba0d5449b895f0689035e36b932102421a8a03ec5750e62152c3274077809215d402080010db6190402d807727de0ccc26483df06a20f2c161867323e212e42d2852905964a2436f80d928f2225c03d90e91b321da203cc6bf0d7a281a024c027008201e403e86410d6a1b6c16080d700920d4c077809f055103be36b93210582048407186dd01cf133c724407d81ce01e402c807d008200048e88895228622843f0807900b2039c077823321f503be31b80ef0a62336c68984f71abd03be088814081cf039c00080ef1b7a527c57f40ef859618dc5b78d0526b22b8a073c0ef0d4a01e43208041004e1b6c073821d00930cec02440ef8c82174c073c07900020b2c36f889d0f5e016407780e721f503be03c800100b2190402086db28ea0cec8fe83cb0dbe22843f08895107a22743d3863701de04440b2815f1566336c9ac8b4082cb22843f088251a01057e22083f708f6438a088c82502bd03be0a08d371a26519469740e782fe09ea06cc63f0c6e30b203ec07d0a6a14c455b407d8d222b4203dc07b112e1b7c33e93cc80f720cc1af407989c601e49f1800101ce03bc03e807b09ae160a03dc07d0d7e1b8403d889680fb18dc6bf407b8dfa15fa03cc4e3000201e4296807b01ce1be437a8cec80f714b40af807d0fae1f348de88a10dc21af405e8da900f62d5a03ec63727022d6203cc00100f2036435f86df112e20cc03e892a81b30e6406c407980f2191400081110dca225c44a883302ca1afc26991a30796174c2d394a482cb18dc1c28b5882bf18dc67641418c6e3492088c0d902be043e31b837081df18dc67440d9870a2c8a03cc0010db603640f88ac10d7a1bd431b807881b3138c00080d90e024fac31b863f26a229d2073d3410d7e1af45ab837b1af903660ba807da0fa1bdc37a8b6127c501e6370807d2681018e32094810c5a164c007404180820e8402080270c824fdca40862d0d5a1a7c2c9935c80830ccc013804100c63dc4033c18106fd018e36d805b00ce0b54031806712b6009c2b9851900821ad432093f701de036453980a506de043a033c6db00b6018c03393f70082009c031852914e60364052863f0ae236f42b9864105a6023403c83a500920f2c07384bd226d039e2d281110ced018e36d82b70083009c020806327ee18b41d480e68083010436d805a803f15dc00f813d0f1101069fb804100c60e9c1d08140821f0a9ca40820f001d03be1ce83a30281010603182d500824fba073c3771ee251b40734041a342064c031810107520e841d393e70796522428c802705ea000435a864105a2023c11f8279277203bc94a8e4722c2167c8b490af21aa010412f818720d5039e007948080c74fdc03140798d6a1c5ca3a840c80c71b6c031807900c6043c033c645069a0a5435a80e70d4a03d4033410f804e043c36b816522d23dc40f58599068e0c12087c2cb00021b7c020889d11321ebc0c140498ba2043c02441d58d6a390c2e7404183aa1aec02041d59b7a0b649a0838f045a4d641b641838c7e0b2c6de934102fe) (q (ReplayFast.packedGroup 6 0xf3c070c03d0b4a15d42b2861701ea362c5b1813501c220ec10940f58c2e00f400585a50aea0ebc10885750aca038441d8d1f01db2d3c6a582f30fbe1e840d283610442524414440e18422407a067c1b716d236d46c784d5026a482201ec00b0b4a15d42b287150e22185c323803d00ae06dc0678b691b6a363c26a81351f1613ec7e580a3106e316c14987b3048e45446df40cf8c2e16942ba800b007a015c0db85650e2a1c443238bdf15fa2fd409a84d51f1601f4051830d106e0a4c3d9949d180d015e2d287110cf646dc8b686d306cd00f62d287111c7a185c00585a50aea159438893f70c8e19ec9f785cf079625bc44585a7100a367c5a18d4b1ac235cc09a84fb0c6e09da005c5a50e2221bc2d286170aea002c01e84572336015c0a180330202117c4389173004620741d7818a80af12dc22b403d807a033c2f6403d8b4a1c4443785a501fa15d407a86170286002c01987070a0e0acc080944f0772111c40e803d00ae038c38e8f51024a08ac6138982807b078c0e6833b010e29aa005c5a50aea185c28380e126a60404076806101fa050c133845d096e0ee41f7881d056612dc005814d04ce105c028937d021203440de81e3039a48b405383c106760c8c83f803d000e1bac3b5410980ae038c0928ef281db0384133845e81c31694388886e81bf14cc8ec4035882e08748fe841129d200d40b1828481b3190c17e40218042308a045c819144100de84490c304d63f9a018d3a117f9003601180310df6022c06c8037002a4a5490080e1001a4b5201bc023006a00dc8cd92cd261e07e206cc0230116011c5d08023011600dc06c80df082a1a9434e86fb01da4c5c328929508c20d8c228919b0c4e044c1a086070bc60b540c88249186d03b6011808b0e121bec3828035006200dc33a867b29d611445c68bcf17a62f24124836516ee0d8c148920122fa199c94b880e81bf1c1439d937b04790366011833f01171bec04580cf23fe2a9a06ac70322764d02069c1571179007600e850281730cc4369833a80931a7c35680491ae100f67b290d7215a42547ed90d3054200f424b80b8815319049d68673238a12cc740925a80db2f045d78359181500e6036809909364a9a00fc001049e1b64004c5bb00720d440548009002e0b540308169050e0eb419f40098072002436d833b06a21adc1f886a7008e007c2319188815300e41a88643001215dc35b8e290a1d00e62dd8c59001200e410086f5010215a49c840818212036483e40398b7631648a74009836a04ec09e824f0d6e16ec36d80390a02020419d8009030e0ad411492cd049e175c84380a90416037a054d0f721de127c8588f4503e6547c3de40098db616ec12780390a02020419d86b7027a0f2c09485770cbe3b7c15a8cc528e608a40049087216243047b7826303e603b48a38840801304f48b99189018e0022040c13b027a1adc0bd865f0cba02a201cc24f0aee16ec36d80390a121a9c0408017050e0892040c5770a12137c353813b027a1adc19d819f047208ec11487332306031c068823322e6079456c819305f2196c2cd9347010100e612785bb0db604e40bd833b023e00c406980d5007216648bc411f827a093c09c86db0b7613fc0bd833b030e04ec35b811f05ba14a409491e30dc9061e18f87ce82f705ec00b41398d6e093c09e813b09fe16ec36d865f0cba02a419d865b0cba197c01c8031027100e627f80390b460a6a01cc13b027a1adc14c872700721d6c11c91d715424c6a054c0171da608940c4818704a6475c05482f0849f0614003424b8c760f5474b82110186528418082c7097a191c12380a3244a208424740ef8ad203ba11fc219144508de5c58bc2846717d4a47422d94aa296452b8a631e1a29a210ec4130822033ca7041fb8da61a52059c6d706ee02cc8b4419f8d42067a04fc0d5006207ec115809f146228344f28215049d075e06a803103f608ac050809f147228c450681d713c908561528a38841300740178ee911a508166018c070b5a08120ccc3f7014a3fb20c9c1990325041e1708106840b2fac6058bf5028a301a101c5ad040d080610c8b8283670f5452f41a7843229520cfc6ab0d5e51da055c3e703e9007e055801e81bf48f49c1832481bb037406f866883270e1c04241898402061e01b9196830b07a40974183844a005a0c0d0fd0bd6428a0bfc6f70f59035e06b86e082fb14fc0be417ba94208920bac6c1030a00ca097c00100660844a9140338066009c155817502fe00140bd8761025d05fe0198027282904be002817b21f600cc0138da71b4a1bd445393410f3619fc097417b804e00cc31b817519fa00146d28b6705c21afc956812d15b5055e3f08824828b15f407b407d87aa13ea03bc80110060dcc3b440338c7605d403e80330ad2055c00280bd04f61b8474c85ab00ed00ce31d8175000a09e49a086810d7e2fa45d28af300662f8a03ec4e302ea001431d914f00fa04241ea85bf27c64d04453879b17ba04be34086d7017a119c981915680fb05d4002801702f604bc03e857102ae05140bf8b5b1d3105fe0028ea516dd04be00b817502f600140bf8571025e2cd458e86bb028a3a620bfcdbd0c76001487d8d29268105ee002817b00fa15c42b683271d4a2c820bdc63b063a43ec6678b371a4234f4a938f19270105161e583d105c2) (ReplayFast.packedGroup 6 0x1504059c00f14ca18ec52f81b30bd100e60078a650072188c53340ad801e299431d9120807329841068a6d0b5229a43248038815315a453140a794ae04b4574405b8396016a03ec56d00f9027e2b4809e8017002c9cf40118c6a004204fc6370911005e00b808b17a5005e5d08bc7002e1b140f48bb306b220943ff91430fb615f45e44083870600360068892802f29740458bd301062ecc5778017248e2e3200bc09f178a066c00b409f978e2bbc0418bb301162f4c822883b0fc202a2041caef01062f142b78bc714ba3bfc5d04083813e005c8ea8b8d15de297478a87d725ca1f743d280c9001e188c5e58bcd0b521b2c26880a701062ddc11f83cb1ca6048a041c08b17a6020c180824729e62e82053c00f0ca9020e045808315de005c5e980a7171a0cbc52e8bb3025a253c5d040a7801e2f1c05680a7179a084497c87d701922f2c2d486cb09ae2f22053c017014e188a056cbd301062bbc10880ad0ade2e3452e8513178d02b609a82f323be200400b832f176602a64128ba0814f2f1404fc541002d020e0078225002e3fec5e98aef0dd2020c3698bb3171a491c52e408d8422035200bc08d179e18dc5e88001002e001c013807317962f4c2d586bb010a3a6444b88950796048ca518ba0802f2f4400b808d84222e8499491b1179e18dc0988bc88117003c03940878e9a17a48d883cb27ea0bca042c00523a101e631b8f0480ef08642d5863905c20924994924d0fba0c4c3d9815480df0844019405d8da647b202dc1a90391015e98280b90ddd01261408674808b0f7c2b982650a7e0174076403994da298c0a28a68806f15b47899251079e2f1a00ac59722f5003e00786410d6a00dc2d1859f0cf64c9401c91b905021c5ca9491cb002900e632080370b4619ec2cf86b50742321c00ac0a9002900de00786410d6a00dc2cd8595038619ec33980a1008a321c6628281291d00de01b800f0422190435a80490992131c2d0926d00ae1c2401c8355039e0e6c037864704620afc115807706a2016c1c088ff12961b5c03c80870d7a02146ff89d0810f28644d9856923dd021611586bd0b5a37fc4b9899b05c20d0a03ccc03147216b404640778d6a1c24320839b06aa003c0568037042223ac03b91cb1296021403c8443011626fa03cc22b00f237fa042c99b121220644e44077845623fc04288f500ee0e4a042c22b1306247c51c8173144101be32080490b421ad493680570e1200e41cd800f0f1e19d414088a880af190435a916500ae036c02286748093002c33940398166190438a85a50992131c054878f001e022401c81e903c60e9c041867528fa012446580e3057a372c0b3822d27c2021a024c0831b964f4c0fe946d04121d2a01cc037013e00e4003844314d62e6c5d78bc117ea04b40c740398f1e1ad40548015013e0fc40f681cd037a0344320800f050219d406683b304421c542d284c9011202cc26380ad006e0c8c042806f2582012408880a70eb6173409f83dd010e0adc01c90d4813f1c542d284c90f1e0d4c01b81e100b6252c960871b000e027c39a40b3a51e00de32086b5006e168c2d0916d236e1a7488a80b8806f190401b85cd26ea19ec05a80b32a62070c00540b5a462005425983ba816719042cf867b02024dd400786b5278e321c1408a32806f003c32086a50d3e46dc37485a30b3e19ec99293c705023ab2007c00f29021a943208e3d0b3e1a7c2d1867b0d6a321ca1b8641001e38f42d1867b02021ad4a4086a50b3e321c992937527ee01247228a32801f00dc9c5800e811b191c33486a30dd628e44df821506aa041a024c42703da0b04334400f801e023401b93f70c821ad426484c70cde166c013926d0b9e4fbc02286ab0d3e16cc8af86ed00b6075c066870d035e012412280fc801f4dd401b86b500a2190401b85cf011a4fdc34f86a50566190435a820f0dce003c0e880f101b9023601b864107420e9c02b86730276075201bc0e7011a009c01b408d8c820e7c1d280570cee04ec05a8e4680af1ad432084c70b42015a01bc33301ce07a40f5808d27ee300c32080b3016e19dc2d080470922187c6038c0b170a192401b40b781ce4fdc0598647040902ce0f581e3016e0dfc33186611196464c05940b78df6190435a8677016e16841cd40e78c8219d401393f701d2198433180e712ca1a8a073c0e727ee03a432081ed0b1e073c71d86ea81d30ccc320805b05a603740f6403985ea17e413a8005219644bc7fb8223224e0a7407480388277167c2ca800a82732dc410c8b94823f00c473a411b834e2992089c0011d310426000876081fb300c3b58d9521b100e63af803881eb43240ce40ed828604fc08d850881c308bc11240cf95e204b452f406192fa47d202bcaa70e2d00f609985c522e1002e03080570b4a15d401e86170016050c067400b807a1b6c0058617056d033e000903280c316940058575007a00cca488617019e018414440cf801616942ba803d0066524413940578c2e16942ba800b0eee2ce40968aaa807b015c30b800b019e16ec0db803d042216942ba8565075e18ec72580e100fa1a2c96785c881c34c9c72b8d96819f185c01e8211001616942ba8565019e0ebc01e8211001616942ba85650c2e03b430b85a50016038401e82110aea159407a8b4302860bcc3ef87a1034a028c054814681eb)))) (q (q (ReplayFast.packedGroup 6 0x4c7c2ac40038126025c001855926464c7c7024003805e15d402085450016122c03085a503ce000c03880af029a0f1ca65824d1cc64a62001c5750a8a079c25385a50e2650c4001805b10d206ec011804f0925016e02d8065233609349a6845880cb02640498fef09063fa2001c7130a8a15d404c809327fe331ca6580031fe213bc03f88e102d6485c7df406189920102005c0410122151426481c300150106032804128ba122c2ba856d129202342ba8075133a01843e187fb278e188c4d6841f12b10186049809705d2003c4d64041808201842ba8949011a01d404389a30a662672046c091012a02644bb896d1c321fb43f881290f8a23e44bc86a11bea38bc2bc849d1309021e03a8623133a268c04a809312b20abc1fb8fed036241c203ac095012e377c10c806b801e254a032c5411292010603081330fda25b4007804080c3024c04b88d111ae38643f7831305d2003c47740418126025c09982710fda26b201ad2a300c100be016800d0a8200bc47081e9121e04b43f689a0805f0034294802f006a07a4464403991e600a44774035801a14a401781330fda07a4481402f8ade00bc3cf91b1106a04d4710402f812a024c0e0402d805a28dc71a887b0fa638644de402d801e28b2014c093012e38d471182e8804300bc04d833500d61ac2006d1d5001a023400980210a66005c39c813703d200a4075802d001a004c0108533024a005a016c013044a010408e80cb0fae00b457b8af902fe2bd2016c7df0f421f5c0098153025a06940528b7f170216a400c939106ae2df200cc6f7003100a68ea8b9303d22ba405380288043004c00691d500ea008409481ad172600a69b98b88804302b403a8013001a00b403a8013001a04b47ff815122da47540098075025a2e4c0108261071a0e7c1d49373203a403c14e836b275e1f44164402180ea0234009800d23aa00841628035025a00a43118137172e005c032914c806b4754006807500420b14009802d82a604b47ff402180ea02340f48013001a47540949339004202ec40480350146054c81b802d002e188c01c402d8042202499c801302a640dc05d80350e7200b499c801302a6008439c8241207a02ec09480870bc6177c82b8a7920c5028e8ea81e9001a004c04680752672008405d8809006a04e45b8920d014a3f4201ac1290c4604dc00b841103de00d45b88199172d00d60a9803524263f0203ac1e915ea02342b980a3025207a447e91d515d2004c00684d700ea15e42be878115fd028e03f808da3aa00340f4808d0152004c2718eff15d600348ea81e9011a02a400984e31f0e20ec3e687a300ba050c77b82f30422028c00180a5058e2dc2051c0a3034902b68ea82c48153004c57881d9020a2e3a046c01303d201740a1800d23aa14cc297801703b22e3ca188ef70d9a0b7c5ed87d70fc60c2478b8355011a2f841b28ba2811b2e3c00981d921522f5c26b883d0d9a15e4a6a85271c36179c3654087a0c24ce48194039806a00b60168bf8805308947ff900b02a604e2006c013001a2f540148be517d215b409986f50c6e46dc34f80868053004c0068bd523aa2e445f482df07aa04cc96d8b7b0ada00a4125400d811a15dc8ea8b9105be188c5f38be90072005c0068e4506f22dec5f2860f05ed02368ea8b9100262bcc096800f17ca46dc3678bed0ae218ec0ae40819e3249fa032c41123fa1432026c3ad110e0a5201dc00f07cd00368b691d5073e003201ac15307ee14cc01a9057267240a2014d13510cd006e359801a8023003c01d804d00520044000810d02b100ee007804d0dea00a400880010c6e023401993410d7e00ec16b8a0109e10136014800f00c900a605a80c90dee004400080290d7e0312014c0b5032a013401480c90dee15cc0088529000218ec040863b159a00040198b59042203e409680a905e60f2c2e54081815a020205ac63500520044294800126c60f2c05684aa805300440008abb15821bdc0078283049e18d49a080290d7e14ec5ea40298db6238c87d934103a61a0c35f86bd157207c448c814f08161a8c01440659b4a14d456d404d802614d45e340118ad202d400080bd016e032408986e1112e217c942804d079614a42b28895002216ac4398701002614d44fd951f29460b9423f80648193367429a8ad4816b02dc00080b51b3614d456940b5817a1b8444b91df0aca14a40138211016a416471540b78ad22aea05ac00f05b500f61e9803c816704cc2f4405b80b606a421340ad8252056a054c0ed0a21017609980ce807350d4a1c818c802702a4009803914be0174535852d14c101760078a65007206cc52f863b0bd2003c532863b002614a48bd8a6d0de6229c01c8a5f09ce188c8db8a670da616a43658a568073003c532863b007229ac02e801f14ce183487d8a6d04a2046ca91405d94d6003c0978a648073004c29480388027298400980ad00ba04a40078a6500fe29a452f81b305f5004e056805d0252003c532801314da29a403f8a5f0c52298a009ca610d8a1bcc056805d0252003c532807f14be296400984d305c220c441d87470f9a16f499440ad94d6003c532863b213229b46f282110066046c37d828714be06cc03d81ab02f2299a02ec0ad14d602cc0078a650c7602d43118a67016e005c02e917b14ae057453640b7844e107c344916e816b) (q (ReplayFast.packedGroup 6 0x50c0968071082e2f5c5f7853907a60f9c81240718a8201ea017c07117ea00e45fb86bb00de00ba038d1db00e101ee271801317c62f5c77f8ba680e3003c0388075825e32c4000817480e32fd4006854100ce005c2948071194a2d4c6bc82df001e07141e98d9a80e3004c03a800d00ce005c2948b93001e01c203ac00d0a822f5a038c13309a64a2c28987df080a1ee41374069801e2d72033c5450019014e17a8006809b11d428e403f80d21ad4387870b007e014c1128cfb03fe0c8201fc03f009a01ec35986b7075e1acc7ae403f80d24cec385803f0e1e01c414a804d0d6a1acc033404d80f601a407d803f0d6a1c3c359870b009a060c19d4071875a01a6042807500fe1ad435b83e7002e01c40344075899201d203dc07500f632ec03a408580ea1acc35b81de80ff01d435986b700f6077c6f5407b8d661adc26482b680eb00fc203407382061c7a038c43f086a3c02034cefd086e3ca201fc6b3271600fc0008edc807f1acc35a8069007e00c2034c03f0d6a089403483a90d3101ae77b813880d31ad43598225023d019e0188e1e80cb019c0328041112e01a409080612642003c1a880b10d4501a60348005001e004462c856d0ed201ec1ea941480d30014007885f0e3206fc03487690dee1a146c294e7005901a60ed81770255019e0328041112e138c13c876900660844020889723be4ca408782f280c301a436786d700ca2e6c37d869307e21b3c36b80650daa300c00780611b76367c03386cb0fae52bc57e40698d9e1b5c03286d51806003c0308dbb1b3e00c414786cf0dae0194a178067195a052c00940678d9e2f7c36b80658072001a030c5a90b5a36fa01cc00f030652841a680b106fd00d6a1a8330804b0ab40c040218d7e1492001c00300d1006e0018024802b1c640168417002a00d401093910035008639b8ff900420c44a0e401b97e200545be863d0e3200b400d8e5d10ce1f349948ba6806b00340f585990071006e3078bf0802b005438c801b1ff600b420b85bb066200d439b8311004100d632184170d9e077420b867b29c6256c055401b8df6006a010c6cf22f2196c3f94015802a1c642dd802d041a42a47fd803506620b0418583110242105c36786fb0d660084254865b0c09008636786b3099e4c840718ed31ec6008201ac719006a030c2cd90a8806b00345fb86b30df60e5c1ce80350c86167201acbf7001a0cbc0169391006a01848bc865b0b2e4702030c63b07a2018201ac8670f9a00d2030ce57281e36da02dc00d1d1500f629c803c80b3150400640399e6e1d24854402d97ee00b40078073260e2fd2016c02d03d200cc0c28211001e33cc5ae8d9b05c200e46c2852d00b100e600786fb0d6e15cc070402d811600b401c804f801e33ca01cc02d0df202f400784c9142a00040038db3024218dc9a081db055614fc3b1402d800200b44d5951f2a46306c1088657006633d412881ab07aa338a016c0010df2547c05e86e1112e477c99482110066001c31d802d0dae04842fa93210d4500d697c810a805f0004370889723be4ca4592952b19ed00b662a802d02123122016c5ab025602f406b4029a9c602e40c640238c6e0352005c00f060d0026994919d1e11000e0358029006a225c3fc8003007227d2001c06b005218ec0018001012a025c42f87eb00120f2c2e1868d069626da004c7e900461fe442f806b005218ec001800100160e3400380990126398c4ef841f07a225641ba86d900122472011c029012a02642688023143500a60358003000238d443a8899005d002e0018029001e0004005802d24ee264a005c003030a002a016c00300520214002800f001600b45174041800a00ba016c255002245dc4ac40298016225c00787eb005a00a201cc099012618ec718402d830a000a014ce191359002e00789cb005a241c04a8099139e00a471a897110f2002c14387c5138a374c4e3403580060004017c0110dc900b60018197001e04bc4e54003800600b44944003801e000c10c89528007000c04a8093001e00e409680f48007000c016800f043d00b60018035005a00bc48b8567121d00be2b5856f13d900b6048802d005e1b3c01a85650a8212742bc80030082240c2b589a8808300b40018095013238643f687f102521f1412184d10ac6013c48b4035805a00bc36780030122025404c80350ae6150424e85790082213c2af891713521fb4027c12d11d1010600187a30fa6386404a80930342240a01ac095013201043ce91bd25ca00d470c89a88083000c04a80930082245c0e089ec8083000c04a80930342243c4648133130214bc48940359ba6158426b89ea805f00bc0018921144e025404c80931422135c033402f805e429404a8099012e00d443c87c500b6003c020856b0c6e0c3a020c099012e01045094035805a013c02d800f0069016e04a8099143638bc5044035812a026404b8e350c62284c4ac8dd30da200d2027c02d0006025404c8093012e213c3e287a3001e013c71a8631142625642b586d10346538c8ca404f943628ac2b5863b0edd01062b890a6806b538c4f8402f8006025404c80971206247401786430fde1ecc71a86311236256494082111bbd00be001802f012a025c4818349120d000e0018962804715a42b040038aea000c722800b8132024c04b85590016381401a8e108017) (ReplayFast.packedGroup 6 0x44cc2ab912c808f3e242ab8f90802b00540b2402ba03600ac80891fd2026011c02f8f3b202a03fc047402b807a00ac80a94e9202500ce0f4805d0065018e7cc82971eb1017600981e9025a016404a8075001e000401f807700b9002600492f480c31d64001401787ea005a02fc423002d015e214801680ab10c400b404b887a005a023c42b002d010e21a8016807b10bc00b402b883a005a013c437002d008629c80168033106c00b40158b76057a008c00700e100262b8807a800f00240308007001e000431d80030ad200fc2d584670116004437685790ab6212442587fb106a1eac3d98079002a005c046841f29ce123404f8e57012210e41348179005601a200ac003000e00fc233800900c20044376857904fe4c840078001002a06e402740158992163c003800f0456157433c8665002900460038003007e0024030846701164c8400780010c8e198ca218875106a004411586a3010e01f40274011801e0004025804e8013000c003800f00021bec2b980090c8e198c32d8661012200fc2d48467288621d43fd841f002e530c29f85790e5e1cac10380f7007a1344041802700be1a8c09f40098ae6001c0078001000615a437b80110c8600fc2d58009298615e48ab84d10d1e135c18a80568013001c0088009001e000400185690dee005c00c86d5044e024200cc007001e09fc001803f08ce190c00ac22500620cec8424009800e0044389800926421bc43a480c7296a03ca004cf710022190c003800f1196002400b94c30e5a049a004c0070daa024435c8003007e00042d5841f10ba002400c84d7294a018a008c007007e004400184670ad2001c0078001002a1b5404892ef0041005600180070de200540218c730c39010e04884670ad2011a00ac6f104fe4c840018007001e0cac000801707a2119c37d82250062423472b88bb10ca005484787b507d6027c02a84251eb500460018007007e119c02180110de1010e0018569000e1b5403994c3008618742c680930db901ce0488047801e0004010c017238e3cf2004c07f00ae08640044011839e0084167809524620042010c021012a0cea010c0c1004203ec26484c700e6022414580d910e1008604a80470042030426789b4812b190c1a681e91dd20b5406194a125a6131c26782b902e100060008bfc807b000401e409380022592048c001180500c6000803080db0004036408d800206da045c0011b3d021e00083ae810b00046e240838002283203fc00119dd01ee0008afc80eb0004586406f8002302a034c001188d01960008d0680c7000463a405d80022caa02dc001175d015e0008c4e80a700045f5405180022f02027c00117bd002e000800a8083183c00b403f980e0006000800f007e2fec02088990c6e013a000c00f000100fe127863b007d013e0988002807f000c0208899026100f628584d10d42000c39b86eb0de2300c2bc86470405001e8bd8599000e1b3c3758ffb073e50da003d3090d9e1bac01e917b0a8a005c003803f1e7e07d201fd17b0a8a150401d40078d9e1bec9e18ffb0616001a01ec5a322f500e67a985571ee900ce02e8b10805f005c00780aa805b190c002401589be16d400a4027807e0462011c03f00a1008601f83f0803f00fc1ad4015807e0c6a008c03f0dcd001e01f83c4800b00fc38b4001800e07a40c2803907160004019821125ba32dc13e80228007000c03a8bb8800700140108015043200440098003003e50c400b803d19c647246c4401f8042000c00a82190c7a004c013801f0a8a005c01e940f1b0d007e0098011002a18f410c800300421bcc00f802d0f9a1c0c5eb803d002e50d408a402d80060bcc099924f1935009e43387cd2652071c17940218006005410c863d0022007c0cd80030a82188c017805b19661a842d48243242a04a41e5940d05e5007e03492fa802b2df4001802f0aea003c1c68351000a005400b8f3f115a00a41f3846507a62f5a00ac003286a00541c6805700050056001802f06a215d40088719071a020c456401180062fdc00a8005801e2fba001c02f17ea00145fb802d00ca003c1288027003e1af4308804f142a32c462880410242225c44e889523be1ebc41e8db30b5a0b0400885db0b1a2b4c6cd857901c60fdc08b80df0282136407285f324ea008432681f705da085c001404f803e00140168bf50d7a1844370889710be107a00fc02f000a2fdc5fa806504a200b40278613003e547c629404f804e00bc0028bf717ea0194128800f00ea34ac6588c511b62010439b889711420d548ef87eb0fc20e448558cf2804f2fd403a8052800b01d45fa800700c6013c0318bf50082225c8ef800500ea4ca410880271d4a34aa031c06300fe2fd4020889710be00148b583cb0c6a16ac44a86bb29463a9403d406380fe2fd4020889710be00148b583cb0e321bcc031916700dd01fe03f8bf5000a3a9467b406380c6338a03fc0751a5d01ee03a8bf5154608d45da407583d200ba038c3cb07a201be0be801680d30d743a9402f805e004a022c3d3002d00be0378017005e01c403480330422011403a8b5d0c120102034c07100d201c403d802e80e304bc017c06f002e01c4017805680e301bc016802f1a622d8c096894f19f101be0388bf515ea04b405e853d00de483a03dc00f0bb23612038caf500e200bc0144071801e))) (q (ReplayFast.packedGroup 5 0x2eb40078bfb0016080442d400b8c86008c33a40058c8e1924013802b0016003c5fd80130de600441618bad06b2103c1e49367004a2bec10087e107e60d443218317000a159417340118c8e1924013802b0016003c5fd86750c2a1c14321802d040200441ac8bac8023422c2ef907a8017003c5fd8011001619d4321820110b62eb2005c5d7001e2fec2d4804d175a0b0c36185d70de60d64170936706c62004a28800a805b003c1128643009200b2013c6490079007e38084eb09d20204177401d85ea00aa005c01f00150046188800a8013013c01540018012168c0078009008e00a402985990b3e3cfc0178621003a0f9c013801103960004917401d801200bc00e80331b910076004804700a600bc3108f3f0b32015400e8011039648bc01986a3231616d4240403380ae0582017c0470052014c79f802e803b0274050801d002100ae015800a802b00d4005c039001500460088002801700cc0288f3f00b2005401f803300a2001c0058f650096436201fc007007d01662d180328017002c11b40019c8a000202bc00b28fd0156000800b286d014e982800080a31514000404f8da60002023c6d10001010e0058bba807f002c1c1403d80162efa01dd435000100d60058035000100de29491b70001005600086ef002900660038030802b005487880370032439201bc037007608747b4403b806e0054878804323fa437a01bc001002a188a00cc05700323da4a4290de802b003c01d90df007a00dc00a403b807600f62a08000807305240004037800200dc2a08545001e00e201bc00121e207ec01b90152672411c0b6933b1ed100de0b7816b1ed202fc8234033a2da0002018c02917c2003c5ff83d50ada18ec05980128053002c01480008057002c198400d801e2f62005c001002600ac099800f001a14a4018806707ce048c01b883b0f9a02540f48001001600c40a1800f065e08940359008805700c45ee80010062002c0038be1065e2e3c009800d0a522f543fe800280170004005806703d200c40198143005500e61f3812321bd00c602c8000804f0cfc232803d097d00460088031007200fc01380471ea900fe884855720d900e6025803d007100c6018804b007a3dea018cf91004e4442008c06309ca015402e400b9ff20002004c6230003003c0038001001201b2000c00700de014c000800b00210006003800100ca01fc31d806080230024028400b8d8a034c3ed857d0005002604a800f006600fc018800f000200240089386801300240f4804e8013003c0278095006200cc00380850016002200dc2e50035013e027800700de014402d800b0df2055c4ca405da0e6) (q (ReplayFast.packedGroup 2 0x1e0028029000e2f82002c013001200ac0998037000a1c0401d8041008a49fc43287b900221a3c27c4005802600240038031003a014c09980050d8616a402080450042494441b88310f4a1ebc8a185c70bde17c410d80172686006c3924011808a13e400f93428017010c4a78ba8800b19243238027000a) (ReplayFast.packedGroup 1 0x540008005000e004c0018133004200141da8baa800f00a45ed4005800a001c00c800f002604cc005400780520034002c029000a001c00180ef17b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41330 : (runProg 6 (evenMask 217) (s41330,get4 s41330 0) p41330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7055,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4600 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1789,Z1789⟩,⟨(R Z2660 u116 116),Z6048,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z164 u20 20),Z3822,Z7518,(R Z164 u20 20)⟩,⟨Z1113,(R (R Z4804 u76 76) u107 107),Z1113,Z1113⟩,⟨(R u38 Z1931 38),Z5438,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2940 57),Z6400,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4064,Z7798,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1360,(R Z4923 u93 93),Z1360,Z1360⟩,⟨Z2171,(R (R Z5577 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z6622 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,(R Z4240 u117 117),Z618,Z618⟩,⟨(R Z1600 u93 93),(R (R Z5068 u20 20) u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2417,(R Z5759 u107 107),Z2417,Z2417⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3671,Z7146,(R u65 Z22 65)⟩,⟨Z909,(R Z4644 u109 109),Z909,Z909⟩,⟨Z1823,(R (R Z5231 u93 93) u117 117),Z1823,Z1823⟩,⟨Z2731,Z6120,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,Z7598,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4829 u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5469 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6456 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4119,Z7824,(R u65 Z428 65)⟩,⟨Z1387,(R Z4969 u93 93),Z1387,Z1387⟩,⟨Z2212,Z5616,Z2212,Z2212⟩,⟨Z3231,(R Z6682 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4383 u93 93),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1640 80),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u112 (R u80 Z2495 80) 112),(R (R Z5795 u107 107) u109 109),(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4736 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1839,Z5271,Z1839,Z1839⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6196 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3935,(R (R Z7695 u28 28) u116 116),(R u7 Z315 7)⟩,⟨Z1177,(R (R Z4864 u76 76) u117 117),Z1177,Z1177⟩,⟨(R (R Z2055 u48 48) u56 56),Z5508,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6528 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4141 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z4998 u117 117),Z1461,Z1461⟩,⟨(R u112 Z2280 112),(R Z5663 u107 107),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,Z6743,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),(R Z4418 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R Z5125 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z5859 u117 117),Z2576,Z2576⟩,⟨Z3528,Z6913,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R Z7288 u116 116),(R u65 Z71 65)⟩,⟨Z1076,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z1076,Z1076⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z6264,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4011 u76 76),(R Z7744 u28 28),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4896 u76 76),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2119 121),(R (R Z5542 u93 93) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6566 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4182 u20 20) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1563,(R (R Z5032 u109 109) u117 117),Z1563,Z1563⟩,⟨Z2320,(R Z5685 u109 109),Z2320,Z2320⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4500 u117 117),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1753,(R (R Z5156 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2622,Z6002,Z2622,Z2622⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7087,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4607 u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z6062 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3830,(R Z7530 u28 28),(R Z189 u76 76)⟩,⟨Z1121,(R Z4811 u76 76),Z1121,Z1121⟩,⟨(R u38 Z1945 38),Z5444,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2944 57),(R Z6412 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4072,Z7803,(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z4931,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2183,Z5588,Z2183,Z2183⟩,⟨(R u126 Z3199 126),Z6636,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R Z4314 u93 93),Z625,Z625⟩,⟨Z1604,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1604,Z1604⟩,⟨(R Z2426 u48 48),(R (R Z5764 u109 109) u117 117),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3427,Z6869,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7154,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4648 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z5241,Z1827,Z1827⟩,⟨Z2740,(R Z6132 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z287,Z3874,(R Z7616 u116 116),Z287⟩,⟨(R u7 Z1148 7),(R Z4837 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5476 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),Z6472,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R (R Z4123 u20 20) u84 84),(R Z7830 u116 116),Z440⟩,⟨Z1391,(R (R Z4975 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2242,(R Z5624 u107 107),Z2242,Z2242⟩,⟨(R Z3235 u64 64),(R Z6694 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4391 u93 93) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2509 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z6892,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z7253 u28 28),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z4742 u76 76) u107 107),Z1032,Z1032⟩,⟨Z1849,(R (R Z5277 u107 107) u109 109),Z1849,Z1849⟩,⟨Z2836,Z6212,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R Z3975 u76 76),(R Z7716 u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z4870 u76 76) u107 107),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5515 u93 93),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3032 57),(R Z6538 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4151 u20 20) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z5015,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2297,(R Z5668 u117 117),Z2297,Z2297⟩,⟨Z3325,(R Z6754 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),(R Z4440 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u58 58),Z5960,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3534,Z6926,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7314,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z1082,Z1082⟩,⟨Z1885,(R Z5419 u93 93),Z1885,Z1885⟩,⟨(R Z2877 u117 117),Z6284,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4019 u76 76) u109 109),(R Z7751 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z4906 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2141,(R (R Z5547 u93 93) u117 117),Z2141,Z2141⟩,⟨(R (R Z3118 u116 116) u128 128),Z6580,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z548,(R (R Z4188 u20 20) u84 84),Z548,Z548⟩,⟨Z1571,Z5045,Z1571,Z1571⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5696,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3373,(R Z6843 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R Z4554 u107 107),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2631,Z6012,Z2631,Z2631⟩,⟨Z3589,Z7010,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7129 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R Z4619 u107 107),Z864,Z864⟩,⟨(R Z1815 u107 107),(R Z5213 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,Z6080,Z2674,Z2674⟩⟩,⟨⟨Z194,Z3841,(R Z7568 u28 28),Z194⟩,⟨Z1126,(R (R Z4816 u76 76) u93 93),Z1126,Z1126⟩,⟨Z1977,Z5449,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),Z6428,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z404 1),Z4084,Z7809,(R u1 Z404 1)⟩,⟨Z1372,Z4953,Z1372,Z1372⟩,⟨Z2188,Z5593,Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z6648 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4340 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u109 109),Z5778,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3437,Z6875,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7165 u116 116),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4704,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,(R Z5249 u107 107),Z1831,Z1831⟩,⟨Z2745,Z6152,Z2745,Z2745⟩⟩,⟨⟨(R Z296 u102 102),Z3878,(R (R Z7650 u28 28) u116 116),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R Z4843 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5482 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z6488 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4132 u20 20) u84 84),(R Z7844 u116 116),(R u26 Z454 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4982 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2250,(R Z5630 u109 109),Z2250,Z2250⟩,⟨(R Z3258 u128 128),(R Z6712 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z686,(R Z4402 u93 93),Z686,Z686⟩,⟨(R u1 Z1668 1),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),(R Z5823 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z6896,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R Z7263 u116 116),(R u65 Z63 65)⟩,⟨Z1046,(R Z4749 u76 76),Z1046,Z1046⟩,⟨Z1857,(R Z5286 u109 109),Z1857,Z1857⟩,⟨Z2842,Z6232,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),(R Z3983 u76 76),(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R (R Z4875 u76 76) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2083,(R Z5522 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6550 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z500,(R (R (R Z4160 u20 20) u84 84) u109 109),Z500,Z500⟩,⟨(R u126 Z1546 126),Z5020,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2304,(R Z5674 u107 107),Z2304,Z2304⟩,⟨Z3331,(R Z6762 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4456 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1724 38),(R (R Z5136 u20 20) u84 84),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2610 u116 116),Z5980,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3548,Z6955,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,Z7379,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4774 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5426 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u120 Z2920 120),Z6356,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4030 u76 76),(R Z7759 u28 28),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4911 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2151,(R (R Z5558 u93 93) u107 107),Z2151,Z2151⟩,⟨Z3124,(R Z6596 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4203,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1579,(R (R Z5058 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5701,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3380,Z6849,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4567,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u102 102),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2635,(R Z6022 u116 116),Z2635,Z2635⟩,⟨Z3595,Z7023,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7134 u28 28),(R u1 Z18 1)⟩,⟨(R u26 Z882 26),(R Z4632 u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1819,(R Z5223 u93 93),Z1819,Z1819⟩,⟨(R Z2690 u20 20),Z6100,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5464 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6444 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4092 u109 109),(R Z7815 u116 116),(R u65 Z421 65)⟩,⟨Z1377,Z4960,Z1377,Z1377⟩,⟨Z2200,(R Z5608 u107 107),Z2200,Z2200⟩,⟨Z3211,Z6664,Z3211,Z3211⟩⟩,⟨⟨Z657,Z4366,Z657,Z657⟩,⟨Z1634,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1634,Z1634⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z5785 u117 117),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3447,(R Z6881 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨Z958,(R Z4716 u117 117),Z958,Z958⟩,⟨Z1835,(R Z5254 u117 117),Z1835,Z1835⟩,⟨(R u62 Z2781 62),Z6184,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R Z7671 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z4859 u76 76) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5498,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6508,Z3018,Z3018⟩⟩,⟨⟨Z462,(R (R Z4137 u20 20) u84 84),Z462,Z462⟩,⟨(R (R Z1445 u76 76) u84 84),Z4992,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2257,Z5645,Z2257,Z2257⟩,⟨Z3263,Z6731,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4408 u93 93) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z5831 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7276 u116 116),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1866,(R Z5299 u117 117),Z1866,Z1866⟩,⟨Z2851,Z6252,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3996 u76 76) u93 93),(R (R Z7739 u28 28) u116 116),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R (R Z4882 u76 76) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2097 57),(R Z5527 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),(R Z6558 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,(R (R Z4171 u20 20) u84 84),Z518,Z518⟩,⟨Z1557,(R (R Z5025 u107 107) u117 117),Z1557,Z1557⟩,⟨Z2313,(R Z5679 u107 107),Z2313,Z2313⟩,⟨Z3341,(R Z6777 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R Z4480 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R (R Z5151 u20 20) u84 84),Z1740,Z1740⟩,⟨Z2617,(R Z5992 u28 28),Z2617,Z2617⟩,⟨Z3564,Z6988,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z156,Z3808,(R Z7491 u28 28),Z156⟩,⟨Z1105,(R (R Z4799 u76 76) u93 93),Z1105,Z1105⟩,⟨(R u38 Z1926 38),Z5431,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6368,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4044 u76 76),Z7770,(R u71 Z364 71)⟩,⟨Z1353,(R (R Z4916 u20 20) u84 84),Z1353,Z1353⟩,⟨(R Z2160 u58 58),(R (R Z5564 u93 93) u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6608,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z606,(R Z4223 u109 109),Z606,Z606⟩,⟨Z1588,(R (R Z5063 u20 20) u84 84),Z1588,Z1588⟩,⟨Z2401,(R (R Z5753 u107 107) u109 109),Z2401,Z2401⟩,⟨Z3386,Z6859,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),Z4586,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1779,(R (R Z5178 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2655,Z6031,Z2655,Z2655⟩,⟨Z3610,Z7037,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7083,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4602 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R (R Z5185 u20 20) u84 84),Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6052,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z165 u20 20),Z3823,(R Z7522 u28 28),(R Z165 u20 20)⟩,⟨Z1114,(R (R Z4805 u76 76) u109 109),Z1114,Z1114⟩,⟨(R u38 Z1935 38),(R Z5439 u117 117),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z2941 57),Z6404,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4067 u93 93),Z7799,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,Z4925,Z1361,Z1361⟩,⟨Z2173,(R Z5580 u93 93),Z2173,Z2173⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6628,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨(R Z1601 u93 93),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2418,(R Z5760 u107 107),Z2418,Z2418⟩,⟨Z3422,Z6866,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3672,Z7147,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4645 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,(R Z5234 u93 93),Z1824,Z1824⟩,⟨Z2732,Z6124,Z2732,Z2732⟩⟩,⟨⟨Z247,Z3866,(R Z7603 u116 116),Z247⟩,⟨(R u7 Z1143 7),(R (R Z4830 u76 76) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5471,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4120,(R Z7825 u116 116),(R u65 Z430 65)⟩,⟨Z1388,(R (R Z4970 u93 93) u107 107),Z1388,Z1388⟩,⟨Z2213,(R Z5619 u107 107),Z2213,Z2213⟩,⟨(R Z3232 u64 64),(R Z6684 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4387 u93 93) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1643,Z1643⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z5802 u107 107),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3458,Z6889,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7250 u28 28),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4738 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1845,Z5272,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6200,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3939 u107 107),(R Z7696 u28 28),(R u7 Z316 7)⟩,⟨Z1182,(R Z4866 u76 76),Z1182,Z1182⟩,⟨(R u112 Z2061 112),(R Z5509 u93 93),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3029 57),Z6532,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4142 u20 20) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1464,Z5000,Z1464,Z1464⟩,⟨Z2282,(R Z5664 u109 109),Z2282,Z2282⟩,⟨Z3321,Z6744,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R Z4420 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R (R Z5126 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u58 58),Z5868,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3530,Z6918,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3780,Z7289,Z87⟩,⟨Z1077,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z1077,Z1077⟩,⟨(R u38 Z1873 38),(R Z5308 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2860 120),Z6268,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4012 u76 76),(R Z7748 u28 28),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4900 u76 76) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5543 u93 93) u109 109),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6568 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4183 u20 20) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1564,(R Z5034 u109 109),Z1564,Z1564⟩,⟨Z2321,(R Z5686 u109 109),Z2321,Z2321⟩,⟨Z3357,Z6832,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z4506,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1754,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1754,Z1754⟩,⟨Z2623,Z6004,Z2623,Z2623⟩,⟨Z3572,(R Z6997 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,Z7091,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z4614 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R Z5192 u20 20) u84 84),Z1803,Z1803⟩,⟨Z2665,(R Z6064 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z190 u84 84),Z3833,(R Z7537 u116 116),(R Z190 u84 84)⟩,⟨Z1123,(R Z4812 u76 76),Z1123,Z1123⟩,⟨(R u38 Z1948 38),(R Z5445 u107 107),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4076,Z7804,(R u1 Z392 1)⟩,⟨Z1368,(R Z4933 u117 117),Z1368,Z1368⟩,⟨Z2185,(R Z5589 u107 107),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z6638,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z626,(R Z4316 u93 93),Z626,Z626⟩,⟨(R Z1605 u93 93),(R (R Z5089 u20 20) u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2427,(R Z5766 u109 109),Z2427,Z2427⟩,⟨Z3428,Z6870,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7155,(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z4679 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,Z5242,Z1828,Z1828⟩,⟨Z2741,Z6136,Z2741,Z2741⟩⟩,⟨⟨Z290,Z3875,Z7639,Z290⟩,⟨(R u7 Z1149 7),(R Z4839 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R (R Z5477 u107 107) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6476,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4124 u20 20) u84 84),(R Z7832 u116 116),(R u26 Z446 26)⟩,⟨Z1392,(R Z4977 u93 93),Z1392,Z1392⟩,⟨Z2244,(R Z5626 u109 109),Z2244,Z2244⟩,⟨Z3254,Z6700,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4392 u93 93) u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1654 u128 128),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2512 57),(R Z5809 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z6893,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R Z7254 u28 28),(R u1 Z44 1)⟩,⟨Z1038,(R Z4745 u76 76),Z1038,Z1038⟩,⟨Z1851,(R Z5279 u107 107),Z1851,Z1851⟩,⟨Z2837,Z6216,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z320 71),(R Z3976 u76 76),(R Z7728 u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4871 u76 76) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u112 Z2074 112),(R (R Z5517 u93 93) u117 117),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3033 57),(R Z6542 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4152 u20 20) u84 84),Z493,Z493⟩,⟨(R Z1472 u30 30),Z5016,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2299,Z5670,Z2299,Z2299⟩,⟨Z3326,Z6757,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4447,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,(R (R Z5132 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2586 u58 58),Z5964,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3545,Z6947,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R Z7358 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1088,Z1088⟩,⟨Z1888,(R (R Z5422 u93 93) u107 107),Z1888,Z1888⟩,⟨(R u120 Z2907 120),(R Z6288 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4020 u76 76) u109 109),(R (R Z7752 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2143,(R (R (R Z5551 u93 93) u107 107) u109 109),Z2143,Z2143⟩,⟨(R (R Z3119 u116 116) u128 128),Z6584,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z550,(R Z4197 u93 93),Z550,Z550⟩,⟨Z1574,Z5046,Z1574,Z1574⟩,⟨(R u62 Z2358 62),Z5697,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R Z4555 u107 107),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨(R Z1761 u102 102),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2632,Z6014,Z2632,Z2632⟩,⟨Z3591,Z7012,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7130 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z869 26),(R Z4627 u109 109),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1816 u107 107),(R Z5214 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,Z6084,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z4817 u76 76) u93 93) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R Z5450 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z6432,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4087 u107 107),(R Z7810 u116 116),(R u1 Z405 1)⟩,⟨Z1373,Z4954,Z1373,Z1373⟩,⟨Z2194,(R Z5594 u117 117),Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z6652,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4347,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2482 112),(R Z5779 u117 117),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3443,(R Z6876 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7168 u116 116),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4706,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,(R Z5250 u109 109),Z1832,Z1832⟩,⟨Z2772,Z6160,Z2772,Z2772⟩⟩,⟨⟨(R Z297 u102 102),Z3879,Z7654,(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z4845 u76 76) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5483 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6492,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4133 u20 20) u84 84) u93 93),(R Z7846 u116 116),(R u26 Z456 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z4985,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2251,(R Z5631 u109 109),Z2251,Z2251⟩,⟨(R Z3259 u128 128),Z6713,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4404 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R (R Z5115 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,Z6897,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,Z7268,(R u65 Z64 65)⟩,⟨Z1047,(R Z4750 u76 76),Z1047,Z1047⟩,⟨Z1859,(R Z5287 u109 109),Z1859,Z1859⟩,⟨(R Z2848 u56 56),Z6240,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3984 u76 76),(R Z7736 u28 28),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z4877 u76 76) u109 109),Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R (R Z5523 u93 93) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z6552 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,(R (R Z4167 u20 20) u84 84),Z503,Z503⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5021 u107 107) u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2306,(R Z5675 u107 107),Z2306,Z2306⟩,⟨Z3333,Z6771,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z742 71),Z4474,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5137 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2611,Z5984,Z2611,Z2611⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R Z7390 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4775 u76 76) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5427 u93 93) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6360,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4035 u76 76) u117 117),(R (R Z7761 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2154,(R (R Z5560 u93 93) u109 109),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6600,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4204,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1584,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1584,Z1584⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5703 u117 117),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),Z4570,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1765,Z1765⟩,⟨Z2637,(R Z6024 u116 116),Z2637,Z2637⟩,⟨Z3596,(R Z7025 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R (R Z7135 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u26 Z884 26),(R (R Z4635 u109 109) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1820,(R (R Z5227 u93 93) u109 109),Z1820,Z1820⟩,⟨Z2722,Z6103,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4825 u76 76) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5465 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6448,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4099,Z7819,(R u65 Z422 65)⟩,⟨Z1378,Z4961,Z1378,Z1378⟩,⟨Z2207,Z5611,Z2207,Z2207⟩,⟨Z3228,(R Z6668 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z661,(R Z4372 u93 93),Z661,Z661⟩,⟨(R u80 Z1635 80),(R (R Z5100 u20 20) u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u112 (R u80 Z2489 80) 112),(R (R Z5790 u107 107) u109 109),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3449,Z6884,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7218,Z35⟩,⟨Z961,Z4730,Z961,Z961⟩,⟨Z1836,Z5256,Z1836,Z1836⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6188,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R Z7683 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R Z4860 u76 76) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,(R Z5499 u117 117),Z2024,Z2024⟩,⟨(R u57 Z3019 57),Z6512,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z473,(R (R Z4138 u20 20) u84 84),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4993 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2258,(R Z5648 u117 117),Z2258,Z2258⟩,⟨Z3317,(R Z6738 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z703,(R Z4414 u93 93),Z703,Z703⟩,⟨(R u65 Z1692 65),(R (R Z5121 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R (R Z5833 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7283,(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1867 u116 116),Z5301,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2856 120),(R Z6254 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4002 u76 76),(R Z7740 u28 28),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z4890 u76 76) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R (R Z5528 u93 93) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z6560 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z519,(R (R Z4172 u20 20) u84 84),Z519,Z519⟩,⟨Z1559,(R Z5028 u107 107),Z1559,Z1559⟩,⟨Z2316,(R Z5681 u109 109),Z2316,Z2316⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R Z4484 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5152 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2618,Z5996,Z2618,Z2618⟩,⟨Z3566,(R Z6992 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z159,Z3809,Z7492,Z159⟩,⟨Z1107,(R Z4800 u76 76),Z1107,Z1107⟩,⟨(R u38 Z1927 38),(R Z5434 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6380,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4046 u76 76),Z7777,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1355,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1355,Z1355⟩,⟨(R Z2161 u58 58),(R (R Z5565 u93 93) u109 109),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6610,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z609,(R Z4224 u109 109),Z609,Z609⟩,⟨Z1589,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1589,Z1589⟩,⟨Z2412,(R Z5755 u107 107),Z2412,Z2412⟩,⟨Z3388,Z6860,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4589 u107 107) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1782,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1782,Z1782⟩,⟨Z2656,Z6032,Z2656,Z2656⟩,⟨Z3611,Z7041,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7084,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4603 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5186 u20 20) u84 84),Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6056,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z166 u20 20),Z3824,(R Z7525 u28 28),(R Z166 u20 20)⟩,⟨Z1116,(R Z4807 u76 76),Z1116,Z1116⟩,⟨(R u38 Z1937 38),Z5441,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2942 57),Z6408,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4068 u93 93),Z7800,(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z4927,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,(R (R Z5583 u93 93) u117 117),Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,Z4251,Z621,Z621⟩,⟨(R Z1602 u93 93),(R (R Z5071 u20 20) u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2423 u48 48),(R Z5762 u109 109),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3424,(R Z6867 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,Z7148,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4646 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,Z5235,Z1825,Z1825⟩,⟨Z2735,Z6128,Z2735,Z2735⟩⟩,⟨⟨(R u38 Z267 38),Z3868,Z7613,(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),(R Z4832 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5473 u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4121 u20 20) u84 84),Z7827,(R u65 Z431 65)⟩,⟨Z1389,(R (R Z4971 u93 93) u109 109),Z1389,Z1389⟩,⟨Z2214,(R (R Z5621 u107 107) u117 117),Z2214,Z2214⟩,⟨(R Z3233 u64 64),Z6688,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4388 u93 93) u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z5803 u107 107) u117 117),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3495,Z6890,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7251 u28 28),(R u1 Z40 1)⟩,⟨Z969,(R Z4739 u76 76),Z969,Z969⟩,⟨Z1846,(R Z5273 u117 117),Z1846,Z1846⟩,⟨(R u126 Z2816 126),Z6204,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3967,Z7713,(R u7 Z317 7)⟩,⟨Z1196,(R Z4867 u76 76),Z1196,Z1196⟩,⟨(R u120 Z2062 120),(R (R Z5512 u93 93) u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3030 57),(R Z6534 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4144 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5012 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2285 112),Z5666,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4431,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5128 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u58 58),(R Z5871 u117 117),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3531,Z6920,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3782,Z7308,Z88⟩,⟨Z1079,(R (R (R Z4762 u20 20) u76 76) u84 84),Z1079,Z1079⟩,⟨(R u38 Z1876 38),(R Z5309 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2868,Z6272,Z2868,Z2868⟩⟩,⟨⟨Z334,(R (R Z4014 u76 76) u107 107),(R Z7749 u28 28),Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4903 u76 76),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2136,(R Z5545 u93 93),Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6572,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4184 u20 20) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1566,(R Z5035 u109 109),Z1566,Z1566⟩,⟨Z2348,Z5693,Z2348,Z2348⟩,⟨Z3359,(R Z6839 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z798 80),Z4508,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1758,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1758,Z1758⟩,⟨Z2626,Z6008,Z2626,Z2626⟩,⟨Z3575,(R (R Z6999 u28 28) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7114,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4616 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),Z5210,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z6068,Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3835,Z7540,(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R (R Z4813 u76 76) u93 93),Z1124,Z1124⟩,⟨(R u38 Z1949 38),(R Z5446 u109 109),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2946 57),Z6420,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4082,(R Z7806 u116 116),(R u1 Z396 1)⟩,⟨Z1369,Z4935,Z1369,Z1369⟩,⟨Z2186,(R Z5590 u109 109),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6644,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4322,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,(R (R Z5090 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u112 Z2435 112),(R Z5775 u117 117),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3430,(R Z6872 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7156 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4687,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,(R Z5243 u117 117),Z1829,Z1829⟩,⟨Z2743,Z6144,Z2743,Z2743⟩⟩,⟨⟨Z294,Z3876,(R Z7643 u28 28),Z294⟩,⟨(R u71 Z1158 71),(R (R Z4840 u76 76) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5479 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6480,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4130 u20 20) u84 84),(R Z7835 u116 116),(R u26 Z452 26)⟩,⟨Z1393,Z4979,Z1393,Z1393⟩,⟨Z2245,(R Z5627 u109 109),Z2245,Z2245⟩,⟨Z3256,(R Z6704 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u80 Z682 80),(R Z4399 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1659,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z5810 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z6894,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R Z7255 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1041,(R Z4746 u76 76),Z1041,Z1041⟩,⟨Z1853,(R (R Z5281 u107 107) u117 117),Z1853,Z1853⟩,⟨Z2838,Z6224,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7733 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2075 120),(R Z5519 u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3034 57),(R Z6546 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,(R (R (R Z4154 u20 20) u84 84) u107 107),Z497,Z497⟩,⟨(R u126 Z1541 126),(R Z5017 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2300,Z5671,Z2300,Z2300⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4448,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u38 Z1718 38),(R (R Z5133 u20 20) u84 84),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2607 u116 116),Z5968,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3546,(R Z6949 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,Z7372,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R (R (R Z4767 u20 20) u76 76) u84 84),Z1089,Z1089⟩,⟨Z1897,(R (R Z5423 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u120 Z2908 120),Z6292,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4026 u76 76),(R Z7754 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z4908 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2147,(R (R (R Z5555 u93 93) u107 107) u117 117),Z2147,Z2147⟩,⟨(R Z3120 u128 128),Z6588,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z555,(R Z4199 u93 93),Z555,Z555⟩,⟨Z1577,(R Z5047 u117 117),Z1577,Z1577⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5698 u117 117),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3376,(R Z6845 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4559 u109 109),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1762,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1762,Z1762⟩,⟨Z2633,Z6016,Z2633,Z2633⟩,⟨Z3593,Z7018,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7132 u28 28),(R u1 Z16 1)⟩,⟨(R u26 Z873 26),(R Z4628 u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1817 u107 107),Z5216,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2687 u56 56),Z6092,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R Z7588 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z5452,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6436,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4088 u107 107),Z7812,(R u65 Z415 65)⟩,⟨Z1375,Z4956,Z1375,Z1375⟩,⟨Z2196,Z5596,Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z6656,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4356 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5096 u20 20) u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5781,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3445,Z6878,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7170 u116 116),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4707,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨(R u62 Z2777 62),Z6168,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,Z7655,(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R Z4847 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5487 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7849 u116 116),(R u26 Z459 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4987 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2252,Z5642,Z2252,Z2252⟩,⟨(R Z3260 u128 128),Z6724,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4406 u93 93) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1677 1),(R (R Z5117 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),(R Z5826 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3755,Z7273,(R u65 Z65 65)⟩,⟨Z1049,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1049,Z1049⟩,⟨Z1862,(R (R Z5288 u109 109) u117 117),Z1862,Z1862⟩,⟨(R Z2849 u56 56),Z6244,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3990 u76 76),(R Z7737 u28 28),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),(R (R Z5524 u93 93) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z6554 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z514,(R (R Z4168 u20 20) u84 84),Z514,Z514⟩,⟨Z1553,(R Z5023 u107 107),Z1553,Z1553⟩,⟨Z2308,(R (R Z5676 u107 107) u117 117),Z2308,Z2308⟩,⟨Z3337,Z6774,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z4476,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1729 38),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2612 u116 116),Z5988,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3551,Z6976,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,Z7392,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z4780 u76 76) u117 117),Z1103,Z1103⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5429 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6362 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4036 u76 76) u117 117),(R (R Z7764 u28 28) u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1341,Z1341⟩,⟨(R Z2157 u58 58),(R (R Z5561 u93 93) u109 109),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6602,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,Z4208,Z599,Z599⟩,⟨Z1585,(R (R Z5060 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5704 u117 117),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3384,Z6857,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R Z4575 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1768,Z1768⟩,⟨Z2651,Z6028,Z2651,Z2651⟩,⟨Z3608,Z7031,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7141,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z4636 u109 109) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,(R Z5229 u93 93),Z1821,Z1821⟩,⟨Z2723,Z6104,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4826 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5467,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6452,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4107 u117 117),(R Z7821 u116 116),(R u65 Z424 65)⟩,⟨Z1381,(R Z4966 u93 93),Z1381,Z1381⟩,⟨Z2209,Z5612,Z2209,Z2209⟩,⟨Z3229,Z6672,Z3229,Z3229⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4375 u93 93),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1637,(R (R Z5101 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u112 Z2491 112),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3451,Z6885,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7223,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,(R Z5268 u107 107),Z1837,Z1837⟩,⟨(R u62 Z2790 62),Z6192,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3886,(R Z7688 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z4862 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R (R Z4139 u20 20) u84 84),Z484,Z484⟩,⟨Z1458,(R Z4994 u109 109),Z1458,Z1458⟩,⟨Z2262,(R Z5649 u117 117),Z2262,Z2262⟩,⟨Z3318,Z6740,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4415 u93 93),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z5122 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2564,(R (R Z5834 u109 109) u117 117),Z2564,Z2564⟩,⟨Z3525,(R Z6907 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R Z7285 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1869 u116 116),Z5302,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2857 120),(R Z6256 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4004 u76 76),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨Z1235,(R Z4893 u76 76),Z1235,Z1235⟩,⟨Z2105,(R Z5530 u93 93),Z2105,Z2105⟩,⟨Z3079,(R (R Z6562 u28 28) u116 116),Z3079,Z3079⟩⟩,⟨⟨Z531,(R (R (R Z4174 u20 20) u84 84) u117 117),Z531,Z531⟩,⟨Z1560,(R Z5030 u109 109),Z1560,Z1560⟩,⟨Z2318,(R Z5682 u109 109),Z2318,Z2318⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4494,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1746,Z1746⟩,⟨Z2619,Z5998,Z2619,Z2619⟩,⟨Z3568,(R Z6993 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3818,Z7506,(R Z162 u20 20)⟩,⟨Z1108,(R Z4801 u76 76),Z1108,Z1108⟩,⟨(R u38 Z1928 38),(R Z5435 u109 109),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2938 57),Z6384,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4052 u20 20) u84 84),(R Z7780 u116 116),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z4919 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2162 u58 58),(R (R Z5573 u93 93) u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3181 62),Z6614,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z612,Z4231,Z612,Z612⟩,⟨Z1597,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1597,Z1597⟩,⟨Z2413,(R Z5756 u107 107),Z2413,Z2413⟩,⟨Z3390,(R Z6861 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4590 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5181 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2658,Z6036,Z2658,Z2658⟩,⟨Z3613,(R Z7043 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7085 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4604 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z6060,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3825,(R (R Z7529 u28 28) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R Z4809 u76 76) u117 117),Z1119,Z1119⟩,⟨(R u38 Z1939 38),Z5442,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2943 57),(R Z6410 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,Z4071,(R Z7801 u116 116),Z387⟩,⟨(R Z1364 u28 28),(R Z4928 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R Z5586 u93 93),Z2180,Z2180⟩,⟨(R u126 Z3198 126),Z6634,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z623,Z4252,Z623,Z623⟩,⟨(R Z1603 u93 93),(R (R Z5072 u20 20) u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2425 u48 48),(R Z5763 u109 109),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3425,Z6868,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,Z7153,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4647 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,(R Z5239 u109 109),Z1826,Z1826⟩,⟨Z2738,(R Z6130 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z268,Z3873,Z7614,Z268⟩,⟨(R u7 Z1146 7),(R Z4836 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5475 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6468,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R (R Z4122 u20 20) u84 84),(R Z7828 u116 116),Z436⟩,⟨Z1390,(R Z4973 u93 93),Z1390,Z1390⟩,⟨Z2215,(R Z5623 u107 107),Z2215,Z2215⟩,⟨(R Z3234 u64 64),Z6692,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4390 u93 93) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1646 80),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2507,(R Z5806 u107 107),Z2507,Z2507⟩,⟨Z3498,(R Z6891 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7252 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R Z4741 u76 76),Z1023,Z1023⟩,⟨Z1848,Z5275,Z1848,Z1848⟩,⟨Z2825,Z6208,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z3974 u76 76),Z7714,(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R Z5513 u93 93) u109 109),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z3031 57),(R Z6536 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4150 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),(R Z5013 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5667,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3323,(R Z6746 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R Z4439 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z5956,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3533,Z6921,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,Z7309,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1080,Z1080⟩,⟨(R u38 Z1879 38),(R Z5418 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2869,Z6276,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4016 u76 76) u107 107),(R Z7750 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z4904 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z5546 u93 93),Z2140,Z2140⟩,⟨Z3107,Z6576,Z3107,Z3107⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4186 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1568,(R Z5043 u117 117),Z1568,Z1568⟩,⟨(R u62 Z2354 62),(R Z5694 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z4510,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R Z1759 u102 102),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2629,Z6010,Z2629,Z2629⟩,⟨Z3579,(R Z7000 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7124,(R u1 Z13 1)⟩,⟨Z859,(R Z4618 u107 107),Z859,Z859⟩,⟨Z1814,Z5212,Z1814,Z1814⟩,⟨Z2669,Z6076,Z2669,Z2669⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3839,Z7546,(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R (R Z4814 u76 76) u93 93),Z1125,Z1125⟩,⟨(R u38 Z1950 38),Z5448,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2947 57),Z6424,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4083,Z7808,(R u1 Z398 1)⟩,⟨Z1370,Z4936,Z1370,Z1370⟩,⟨Z2187,Z5592,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6646 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z647 u109 109),Z4330,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5092 u20 20) u84 84),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u112 Z2437 112),Z5777,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,Z6874,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,Z7158,(R u65 Z29 65)⟩,⟨Z935,Z4691,Z935,Z935⟩,⟨Z1830,Z5248,Z1830,Z1830⟩,⟨Z2744,Z6148,Z2744,Z2744⟩⟩,⟨⟨(R Z295 u102 102),Z3877,(R Z7648 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z4841 u76 76) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z5480 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6484,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R Z4131 u20 20) u84 84),(R Z7838 u116 116),Z453⟩,⟨Z1427,Z4981,Z1427,Z1427⟩,⟨Z2246,(R (R Z5628 u109 109) u117 117),Z2246,Z2246⟩,⟨Z3257,Z6708,Z3257,Z3257⟩⟩,⟨⟨Z683,(R Z4400 u93 93),Z683,Z683⟩,⟨(R u1 Z1663 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R (R Z5813 u107 107) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7258,(R u65 Z62 65)⟩,⟨Z1044,(R (R Z4747 u76 76) u117 117),Z1044,Z1044⟩,⟨Z1855,(R Z5283 u107 107),Z1855,Z1855⟩,⟨Z2839,(R Z6228 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R (R Z4874 u76 76) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z5520 u93 93),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3045 121),(R Z6548 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z499,(R (R (R Z4156 u20 20) u84 84) u107 107),Z499,Z499⟩,⟨(R u126 Z1542 126),Z5019,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2302,(R (R Z5672 u107 107) u109 109),Z2302,Z2302⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4455 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u38 Z1723 38),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2608 u116 116),Z5976,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3547,Z6953,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R Z7375 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4772 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5425 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u120 Z2914 120),Z6352,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4027 u76 76),(R (R Z7757 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z4909 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2149,(R (R Z5557 u93 93) u107 107),Z2149,Z2149⟩,⟨(R (R Z3123 u116 116) u128 128),Z6592,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z561,(R Z4200 u93 93),Z561,Z561⟩,⟨Z1578,(R Z5053 u117 117),Z1578,Z1578⟩,⟨(R u62 Z2367 62),Z5700,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R (R Z6846 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z811,(R Z4560 u109 109),Z811,Z811⟩,⟨(R Z1763 u102 102),(R (R (R Z5166 u20 20) u84 84) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2634,Z6020,Z2634,Z2634⟩,⟨Z3594,Z7022,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7133 u28 28),(R u1 Z17 1)⟩,⟨(R u26 Z881 26),(R Z4630 u109 109),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1818,Z5221,Z1818,Z1818⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6096 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7590 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z4820 u76 76) u93 93),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5453,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6440,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4091 u109 109),(R Z7813 u116 116),(R u65 Z418 65)⟩,⟨Z1376,(R Z4957 u107 107),Z1376,Z1376⟩,⟨Z2198,Z5597,Z2198,Z2198⟩,⟨(R (R u126 Z3210 126) u128 128),Z6660,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨Z1633,(R (R Z5097 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u112 Z2485 112),(R Z5784 u117 117),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3446,(R Z6879 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7211,(R u65 Z33 65)⟩,⟨Z943,(R Z4715 u117 117),Z943,Z943⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6172,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7659,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z4848 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5495 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6500,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4990,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R Z5643 u117 117),Z2256,Z2256⟩,⟨(R Z3261 u128 128),(R Z6729 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4407 u93 93) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z6899 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7274,(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1865 u116 116),Z5298,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2850 u56 56),Z6248,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3995 u76 76) u93 93),(R Z7738 u28 28),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R (R Z4881 u76 76) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2095 57),(R Z5526 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z6556 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z515,(R (R Z4170 u20 20) u84 84),Z515,Z515⟩,⟨Z1554,(R Z5024 u107 107),Z1554,Z1554⟩,⟨Z2310,(R Z5678 u107 107),Z2310,Z2310⟩,⟨Z3339,Z6775,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R Z4478 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1736,Z1736⟩,⟨Z2613,(R Z5990 u28 28),Z2613,Z2613⟩,⟨Z3563,Z6978,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3806,(R Z7393 u116 116),Z141⟩,⟨Z1104,(R Z4782 u76 76),Z1104,Z1104⟩,⟨(R u38 Z1925 38),(R Z5430 u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6364 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4042 u76 76),(R (R Z7768 u28 28) u116 116),(R u71 Z363 71)⟩,⟨Z1352,(R (R Z4915 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2159 u58 58),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6604,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z603,(R Z4219 u107 107),Z603,Z603⟩,⟨Z1586,(R (R Z5061 u20 20) u84 84),Z1586,Z1586⟩,⟨(R u126 Z2393 126),Z5707,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6858,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),Z4582,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1773,Z1773⟩,⟨Z2652,Z6030,Z2652,Z2652⟩,⟨Z3609,(R Z7032 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7145,(R u65 Z21 65)⟩,⟨Z897,(R Z4642 u109 109),Z897,Z897⟩,⟨Z1822,(R Z5230 u93 93),Z1822,Z1822⟩,⟨Z2729,Z6114,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4828 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6454 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,Z7823,(R u65 Z427 65)⟩,⟨Z1384,(R Z4967 u93 93),Z1384,Z1384⟩,⟨Z2210,Z5615,Z2210,Z2210⟩,⟨Z3230,Z6680,Z3230,Z3230⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4376 u93 93),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1638 80),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R (R Z5794 u107 107) u109 109),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3454,Z6887,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7232,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4734 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,(R Z5269 u109 109),Z1838,Z1838⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6194 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3895 u76 76),(R Z7693 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z4863 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u38 Z2031 38),(R Z5505 u117 117),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u57 Z3021 57),Z6524,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4140 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1459,Z4996,Z1459,Z1459⟩,⟨(R u112 Z2279 112),Z5652,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,Z6741,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4416 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z5858 u117 117),Z2570,Z2570⟩,⟨Z3527,Z6911,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7287,(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1870 u116 116),(R Z5303 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2858 120),Z6260,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4010 u76 76),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4894 u76 76) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2117 121),(R Z5531 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6564 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1562,(R Z5031 u109 109),Z1562,Z1562⟩,⟨Z2319,(R (R Z5683 u109 109) u117 117),Z2319,Z2319⟩,⟨Z3353,Z6813,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z787 80),(R Z4499 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1752,(R (R Z5155 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2620,Z6000,Z2620,Z2620⟩,⟨Z3569,(R Z6995 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3821,Z7508,Z163⟩,⟨Z1109,(R Z4803 u76 76),Z1109,Z1109⟩,⟨(R u38 Z1929 38),Z5437,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2939 57),Z6392,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4055,(R Z7792 u116 116),(R u71 Z367 71)⟩,⟨Z1359,(R (R Z4920 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2166,(R Z5576 u93 93),Z2166,Z2166⟩,⟨(R u62 Z3182 62),Z6620,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z615,(R Z4239 u117 117),Z615,Z615⟩,⟨Z1598,(R (R Z5067 u20 20) u84 84),Z1598,Z1598⟩,⟨Z2415,(R (R Z5757 u107 107) u117 117),Z2415,Z2415⟩,⟨Z3413,Z6864,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4592 u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5182 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2659,Z6040,Z2659,Z2659⟩,⟨Z3614,Z7049,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41330 ok41330)
