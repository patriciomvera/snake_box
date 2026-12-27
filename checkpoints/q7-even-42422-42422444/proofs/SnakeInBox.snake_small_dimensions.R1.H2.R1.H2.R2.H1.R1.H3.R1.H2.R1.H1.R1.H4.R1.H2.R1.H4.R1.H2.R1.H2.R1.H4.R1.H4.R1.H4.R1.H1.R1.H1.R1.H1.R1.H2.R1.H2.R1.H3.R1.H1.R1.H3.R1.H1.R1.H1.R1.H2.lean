import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918478260535372) (lf 90117) (lf 90117)) (node (lf 101717107957927) (lf 891789696731021320) (lf 101717107957927) (lf 101717107957927)) (lf 1126021967331868826) (lf 3424613)) (node (node (lf 774698310208405636) (lf 1026932872340865100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1597507) (lf 104459510726664) (lf 1597507) (lf 1597507)) (lf 131407277777095) (lf 123156846141536)) (node (node (lf 50031738740763) (lf 138001460477974) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912455614661) (lf 1044949472692011028) (lf 114912455614661) (lf 114912455614661)) (lf 1859763) (lf 83569997676568)) (node (node (lf 125355399856260) (lf 134705745018918) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510223433) (lf 1044949476047454278) (lf 6510223433) (lf 6510223433)) (lf 3211535) (lf 15302393956))) (node (node (node (lf 1204363) (lf 100062672109620) (lf 1204363) (lf 1204363)) (node (lf 136351858475160) (lf 127553281097736) (lf 136351858475160) (lf 136351858475160)) (lf 15101321375) (lf 3359091)) (node (node (lf 1695879) (lf 134700106678280) (lf 1695879) (lf 1695879)) (node (lf 55531042086981) (lf 130857453862920) (lf 55531042086981) (lf 55531042086981)) (lf 136904835899593) (lf 1116992772475125814)) (node (node (lf 6375596059) (lf 1130507970409906202) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 6125057707475405668378) (lf 120410416455883) (lf 120410416455883)) (lf 2023655) (lf 1409076)) (node (node (lf 162730271342600) (lf 138002669437008) (lf 162730271342600) (lf 162730271342600)) (lf 14698586323) (lf 3244321) (lf 125358016593996))) (node (node (node (lf 4630814725) (lf 105565331111990) (lf 4630814725) (lf 4630814725)) (node (lf 9224227823600260169882) (lf 84668301131784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6913040483) (lf 3473791)) (node (node (lf 14161240211) (lf 138001997414408) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 8781316788803793485836) (lf 125908377182341) (lf 125908377182341)) (lf 8523735147) (lf 1117002667811340360)) (node (node (lf 106113677910169) (lf 1130514567882424352) (lf 106113677910169) (lf 106113677910169)) (node (lf 130306155323589) (lf 936838888352776228) (lf 130306155323589) (lf 130306155323589)) (lf 2105589) (lf 14227767348)) (node (node (lf 1062952877763674276) (lf 1130525565414785092) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 134154714497172) (lf 3522869) (lf 14630764634))) (node (node (node (lf 9740205143286557491204) (lf 109964048711752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106115691372703) (lf 101166210138120) (lf 106115691372703) (lf 106115691372703)) (lf 125909316706469) (lf 1409159)) (node (node (lf 1253401) (lf 1130512367516958732) (lf 1253401) (lf 1253401)) (node (lf 15503794375) (lf 738671708655091732) (lf 15503794375) (lf 15503794375)) (lf 974899) (lf 10200973336)) (node (node (lf 12013838499) (lf 1103512761596231716) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 1071947978161979430) (lf 7449731143) (lf 7449731143)) (lf 3227907) (lf 12214681654)) (node (node (lf 12550856883) (lf 138004280197194) (lf 12550856883) (lf 12550856883)) (lf 66526963769369) (lf 3227975) (lf 119858310889524)))) (node (node (node (node (lf 286739) (lf 119858311020634) (lf 286739) (lf 286739)) (node (lf 855785096552530086) (lf 693635708220506120) (lf 855785096552530086) (lf 855785096552530086)) (lf 745549) (lf 3408231)) (node (node (lf 253963) (lf 8486484175180238897236) (lf 253963) (lf 253963)) (node (lf 13356277955) (lf 107758045659144) (lf 13356277955) (lf 13356277955)) (lf 127008828350631) (lf 112155286732807)) (node (node (lf 120409073868947) (lf 134704133701654) (lf 120409073868947) (lf 120409073868947)) (node (lf 114362699792580) (lf 1071984264596013076) (lf 114362699792580) (lf 114362699792580)) (lf 2007269) (lf 954868684320047128)) (node (node (lf 10847144912192639614982) (lf 1130511270018580522) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709085556937) (lf 130857453863000) (lf 123709085556937) (lf 123709085556937)) (lf 3326223) (lf 1572990))) (node (node (node (lf 1597587) (lf 123158187999284) (lf 1597587) (lf 1597587)) (node (lf 34638576115755) (lf 91262015422472) (lf 34638576115755) (lf 34638576115755)) (lf 1843297) (lf 3408249)) (node (node (lf 7600842271574581133446) (lf 137999044263944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111478853827) (lf 6051198665889813790732) (lf 117111478853827) (lf 117111478853827)) (lf 136355080093896) (lf 123158188318816)) (node (node (lf 10805829787) (lf 1130517866014703642) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300426) (lf 127553684307994) (lf 981897982156300426) (lf 981897982156300426)) (lf 25233924214) (lf 14228488276)) (node (node (lf 10994736881380117200906) (lf 1130512370872401982) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1728707) (lf 3309863) (lf 13691240524))) (node (node (node (lf 11074183301) (lf 8412724203990356328502) (lf 11074183301) (lf 11074183301)) (node (lf 105565801365676) (lf 747685501624123400) (lf 105565801365676) (lf 105565801365676)) (lf 15369789635) (lf 819738704125280280)) (node (node (lf 117108257235091) (lf 16442392584) (lf 117108257235091) (lf 117108257235091)) (node (lf 8412670170696942895236) (lf 747678904554274836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523735119) (lf 1035944471588290644)) (node (node (lf 123708011454609) (lf 1103473179177041956) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062963875027697804) (lf 882806693175001126) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007229) (lf 15435874356)) (node (node (lf 1062952877763625100) (lf 1130514570432561222) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16577716423) (lf 3359035) (lf 136354475212896))) (node (node (node (lf 352267) (lf 12885934186) (lf 352267) (lf 352267)) (node (lf 864796144030826654) (lf 91265370996744) (lf 864796144030826654) (lf 864796144030826654)) (lf 130307497435301) (lf 1572871)) (node (node (lf 18143619768329) (lf 1130491477332590612) (lf 18143619768329) (lf 18143619768329)) (node (lf 1646665) (lf 747678907909849108) (lf 1646665) (lf 1646665)) (lf 2056437) (lf 109961363914776)) (node (node (lf 15235080355) (lf 1130507971215212582) (lf 15235080355) (lf 15235080355)) (node (lf 14966989007) (lf 936857586492899398) (lf 14966989007) (lf 14966989007)) (lf 3350935) (lf 116560715481146)) (node (node (lf 12550824083) (lf 134705745363024) (lf 12550824083) (lf 12550824083)) (lf 12691900407449987383320) (lf 3195211) (lf 105565599924282)))) (node (node (node (node (lf 1106053) (lf 126455380787302) (lf 1106053) (lf 1106053)) (node (lf 1107989974287311014) (lf 101165002031112) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1826911) (lf 3441003)) (node (node (lf 1302673) (lf 9150612001129799385178) (lf 1302673) (lf 1302673)) (node (lf 13624729795) (lf 127556636950536) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394278) (lf 136348502523956)) (node (node (lf 981886983751221386) (lf 16443572246) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1663051) (lf 87966836064278) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 8412616101106624823320)) (node (node (lf 1035923583015338118) (lf 138000118513706) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 941365585509941392) (lf 3277079) (lf 123158724870216))) (node (node (node (lf 872488965) (lf 125352782102580) (lf 872488965) (lf 872488965)) (node (lf 105016045559963) (lf 107756703105032) (lf 105016045559963) (lf 105016045559963)) (lf 123710025113761) (lf 3539321)) (node (node (lf 114359947894924) (lf 134701314785288) (lf 114359947894924) (lf 114359947894924)) (node (lf 125908377182403) (lf 7010429357724455305228) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545429098570) (lf 12886007934)) (node (node (lf 14966579355) (lf 1130534358689366042) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 828753601907441700) (lf 44535388921925) (lf 44535388921925)) (lf 1153058410315284712) (lf 1409130)) (node (node (lf 837765199746654346) (lf 138001460691006) (lf 837765199746654346) (lf 837765199746654346)) (lf 46734814781461) (lf 3162411) (lf 126458065109076))) (node (node (node (lf 1105927) (lf 900825491073204282) (lf 1105927) (lf 1105927)) (node (lf 1432179320012849182) (lf 747687700647411720) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1035953273856082082) (lf 954846692946640920)) (node (node (lf 954846693886673028) (lf 16846225416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 56630151028807) (lf 81369766215700) (lf 56630151028807) (lf 56630151028807)) (lf 16040902830) (lf 123154362876000)) (node (node (lf 8265006124671624741008) (lf 1130507971080994852) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436465227) (lf 8781532975879558823974) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414) (lf 12886392886)) (node (node (lf 12819226791) (lf 1130525565549002822) (lf 12819226791) (lf 12819226791)) (lf 16510501062) (lf 3277119) (lf 15301853284))) (node (node (node (lf 1400971) (lf 1035937873914544200) (lf 1400971) (lf 1400971)) (node (lf 141300197744825) (lf 104465953177608) (lf 141300197744825) (lf 141300197744825)) (lf 9003074085041038983332) (lf 14228185172)) (node (node (lf 48930482233365) (lf 137999044263958) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852103) (lf 7305793440084505690132) (lf 48933703852103) (lf 48933703852103)) (lf 2056439) (lf 125354526933016)) (node (node (lf 1351717) (lf 1130512369261789222) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 127557308973136) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 126456320278586)) (node (node (lf 1387137825643986964) (lf 134706147213400) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6376087579) (lf 3244369) (lf 109964049088584)))) (node (node (node (node (lf 1597573) (lf 136350985601144) (lf 1597573) (lf 1597573)) (node (lf 136901614297241) (lf 909808493555515400) (lf 136901614297241) (lf 136901614297241)) (lf 12913288357382577569822) (lf 3408241)) (node (node (lf 1433739) (lf 1117019159881777254) (lf 1433739) (lf 1433739)) (node (lf 1613893) (lf 114355115524104) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 954863185621057590)) (node (node (lf 2214846487) (lf 1130493676758532122) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 91265370996758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 9150539907251877609496)) (node (node (lf 319525) (lf 138001461477438) (lf 319525) (lf 319525)) (lf 1728595) (lf 3244315) (lf 13422805064))) (node (node (node (lf 1409392645) (lf 900825490804768822) (lf 1409392645) (lf 1409392645)) (node (lf 9224227824150620029098) (lf 15569436680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 140752589668512) (lf 3359103)) (node (node (lf 10403094675) (lf 138001460477960) (lf 10403094675) (lf 10403094675)) (node (lf 117111478853765) (lf 7674512144379207122956) (lf 117111478853765) (lf 117111478853765)) (lf 15906676909) (lf 1008916276754251848)) (node (node (lf 1297089471455674392) (lf 138001058627616) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 44535388872717) (lf 1044926384021225508) (lf 44535388872717) (lf 44535388872717)) (lf 2056379) (lf 12482723892)) (node (node (lf 130303739125925) (lf 1130534361105285182) (lf 130303739125925) (lf 130303739125925)) (lf 5704818709) (lf 3309867) (lf 123159932829786))) (node (node (node (lf 581639) (lf 1116998273187381306) (lf 581639) (lf 581639)) (node (lf 106115691405495) (lf 936838887815544840) (lf 106115691405495) (lf 106115691405495)) (lf 1603336999258325028) (lf 1026904286984699928)) (node (node (lf 10256524826167014998022) (lf 1130484879725854732) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12027736546106405347334) (lf 6125057704176870785044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 909393) (lf 1117018061242564708)) (node (node (lf 3422904355) (lf 1103496268921569316) (lf 3422904355) (lf 3422904355)) (node (lf 5302214727) (lf 936839987864404006) (lf 5302214727) (lf 5302214727)) (lf 17249018081) (lf 119858981978166)) (node (node (lf 1466419) (lf 1130534361642156102) (lf 1466419) (lf 1466419)) (lf 53332287332377) (lf 3195205) (lf 16643981418))) (node (node (node (lf 1207006482449645572) (lf 8265123241897275113548) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1153027620231151800) (lf 12348751880) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13208400242012121219110) (lf 868363)) (node (node (lf 10738671764) (lf 134701314785302) (lf 10738671764) (lf 10738671764)) (node (lf 44535120437257) (lf 891794095985967124) (lf 44535120437257) (lf 44535120437257)) (lf 2056419) (lf 10201579544)) (node (node (lf 125905692565637) (lf 1130517866820010022) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 7674737355146901635140) (lf 1712209) (lf 1712209)) (lf 3195149) (lf 13691781196)) (node (node (lf 11437512784544503578662) (lf 134706148212846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 52232909840411) (lf 3277151) (lf 1008916279237279816))))) (node (node (node (node (node (lf 155653) (lf 1117004869317623884) (lf 155653) (lf 155653)) (node (lf 105015777091751) (lf 76971719622664) (lf 105015777091751) (lf 105015777091751)) (lf 1126020317460381850) (lf 3457381)) (node (node (lf 918813498284261508) (lf 9150611993433217990732) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4765294659) (lf 127556100014088) (lf 4765294659) (lf 4765294659)) (lf 131407277777063) (lf 11543863402)) (node (node (lf 10404224882845061103626) (lf 138001863180310) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 128106595147973) (lf 999880487445659668) (lf 128106595147973) (lf 128106595147973)) (lf 1728691) (lf 7822239225953552613400)) (node (node (lf 125355869642884) (lf 1130534359494672422) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502292552) (lf 127556637098054) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3244303) (lf 15436611686))) (node (node (node (lf 1335435) (lf 100064014286900) (lf 1335435) (lf 1335435)) (node (lf 1116998273120780440) (lf 84664140349448) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 14967070927) (lf 3391859)) (node (node (lf 1433759) (lf 137998641561608) (lf 1433759) (lf 1433759)) (node (lf 55531042021381) (lf 666609712141336588) (lf 55531042021381) (lf 55531042021381)) (lf 1117020816129425608) (lf 100064618856502)) (node (node (lf 4228112407) (lf 1130511268944838682) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 7305649328194964455450) (lf 120410282221763) (lf 120410282221763)) (lf 16577781943) (lf 1573036)) (node (node (lf 1400875) (lf 138003608961118) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 3277089) (lf 126457528238156))) (node (node (node (lf 10000375941) (lf 7527172402059630149686) (lf 10000375941) (lf 10000375941)) (node (lf 12953559227) (lf 127553683800072) (lf 12953559227) (lf 12953559227)) (lf 7181475939) (lf 83571943604235)) (node (node (lf 945853788618653843) (lf 138002265882632) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8412670172896167502018) (lf 1044926382410612748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960527) (lf 1035940073541779532)) (node (node (lf 123705863954585) (lf 137999447425056) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724033677) (lf 1044949473765752868) (lf 114912724033677) (lf 114912724033677)) (lf 2105581) (lf 14630469684)) (node (node (lf 1062944631225090188) (lf 134705745264708) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1098995421161226388) (lf 3359031) (lf 125359358771296))) (node (node (node (lf 1138699) (lf 1026937276158738516) (lf 1138699) (lf 1138699)) (node (lf 864796144299327662) (lf 882796790993436680) (lf 864796144299327662) (lf 864796144299327662)) (lf 130307766132933) (lf 1409163)) (node (node (lf 18143619768341) (lf 1130525561656688652) (lf 18143619768341) (lf 18143619768341)) (node (lf 15503777987) (lf 7231871355800711905300) (lf 15503777987) (lf 15503777987)) (lf 811059) (lf 100065759117336)) (node (node (lf 15235063971) (lf 1130534359360454692) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 1071984265803972646) (lf 7449862223) (lf 7449862223)) (lf 3252619) (lf 136351656640566)) (node (node (lf 12282388643) (lf 1130534361910591562) (lf 12282388643) (lf 12282388643)) (lf 66526426767385) (lf 3260743) (lf 136350985551924)))) (node (node (node (node (lf 548883) (lf 1117012565899018330) (lf 548883) (lf 548883)) (node (lf 9076653869361651925158) (lf 720657306387382280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 794709) (lf 3424615)) (node (node (lf 1216014782356865030) (lf 981901275455766612) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 13624713411) (lf 909835981346619400) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 123154362794036)) (node (node (lf 837756402512576650) (lf 138002668584982) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1044949476249747652) (lf 891797393312530454) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2007253) (lf 105563317682200)) (node (node (lf 127005338427555) (lf 1130512369530224682) (lf 127005338427555) (lf 127005338427555)) (lf 123709085556881) (lf 3162391) (lf 112163608428616))) (node (node (node (lf 1597603) (lf 125357211287604) (lf 1597603) (lf 1597603)) (node (lf 34638576050203) (lf 93461307113480) (lf 34638576050203) (lf 34638576050203)) (lf 6510338129) (lf 3424633)) (node (node (lf 10805715085) (lf 137999446966280) (lf 10805715085) (lf 10805715085)) (node (lf 125907571876035) (lf 6124985642184786214924) (lf 125907571876035) (lf 125907571876035)) (lf 136355080077512) (lf 125357211574372)) (node (node (lf 12819112095) (lf 137999044771866) (lf 12819112095) (lf 12819112095)) (node (lf 981896882577490058) (lf 6125057710773940551712) (lf 981896882577490058) (lf 981896882577490058)) (lf 206716307161176) (lf 14631141466)) (node (node (lf 102816082665643) (lf 1130514569895690302) (lf 102816082665643) (lf 102816082665643)) (lf 1728659) (lf 3408169) (lf 119860995244116))) (node (node (node (lf 13221666949) (lf 1026920779055136822) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 101165807435784) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 900803497418096664)) (node (node (lf 117108257235077) (lf 16845045768) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670172895966150788) (lf 101165002047508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826438324327) (lf 1117009264881107028)) (node (node (lf 864779649745617040) (lf 1130494776941264932) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1062962225558880396) (lf 7305793449980110340134) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941693) (lf 868404)) (node (node (lf 11745452199) (lf 1103496271203270726) (lf 11745452199) (lf 11745452199)) (lf 135254830104774) (lf 3391803) (lf 15033417824))) (node (node (node (lf 614411) (lf 136352327778424) (lf 614411) (lf 614411)) (node (lf 860289795624386718) (lf 127554489204744) (lf 860289795624386718) (lf 860289795624386718)) (lf 9003074085041039229124) (lf 1572875)) (node (node (lf 48930482233367) (lf 1103473178103300116) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120453701) (lf 8781397857995132813332) (lf 44535120453701) (lf 44535120453701)) (lf 2007267) (lf 116558433779736)) (node (node (lf 12013887651) (lf 1103489671985922086) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 108863999901766) (lf 16040730831) (lf 16040730831)) (lf 3482023) (lf 119859250413626)) (node (node (lf 837769598262853778) (lf 1103512764549021776) (lf 837769598262853778) (lf 837769598262853778)) (lf 103972048137830297449857048) (lf 3293515) (lf 900822191598796858)))) (node (node (node (node (lf 1138821) (lf 126455380951142) (lf 1138821) (lf 1138821)) (node (lf 1107989974220161190) (lf 855765297221763080) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 69825498701915) (lf 3457387)) (node (node (lf 1433745) (lf 1117012562812010586) (lf 1433745) (lf 1433745)) (node (lf 15235342531) (lf 1071965570347876360) (lf 15235342531) (lf 15235342531)) (lf 8781695141208057757862) (lf 136348770959412)) (node (node (lf 8043618172539877081226) (lf 16846225430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 58829979623499) (lf 891802890870751254) (lf 58829979623499) (lf 58829979623499)) (lf 8121147447) (lf 7822338305145354944536)) (node (node (lf 1035927981061849222) (lf 1130525563669954602) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1008921229322190992) (lf 3293463) (lf 125357748158536))) (node (node (node (lf 1409359877) (lf 8456585268) (lf 1409359877) (lf 1409359877)) (node (lf 103916399648923) (lf 108856348950536) (lf 103916399648923) (lf 103916399648923)) (lf 141302345490593) (lf 3187075)) (node (node (lf 1204243) (lf 137999849668616) (lf 1204243) (lf 1204243)) (node (lf 117111747322053) (lf 7231790286609372577804) (lf 117111747322053) (lf 117111747322053)) (lf 1630363545429098538) (lf 918844284206678088)) (node (node (lf 14966841503) (lf 1130493677161185312) (lf 14966841503) (lf 14966841503)) (node (lf 5436448843) (lf 7305658340891777351716) (lf 5436448843) (lf 5436448843)) (lf 1153058410315284664) (lf 16644407416)) (node (node (lf 837764100167843978) (lf 1130525565012131902) (lf 837764100167843978) (lf 837764100167843978)) (lf 5973385285) (lf 3195179) (lf 14227947604))) (node (node (node (lf 73735) (lf 981890284366020666) (lf 73735) (lf 73735)) (node (lf 1432213954964701214) (lf 101166075904008) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 1876069) (lf 981868290710913048)) (node (node (lf 116558232961156) (lf 134706147213320) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027628456416746422278) (lf 6125012668180596998164) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16040706222) (lf 1117015861950873696)) (node (node (lf 1335331) (lf 1103489671851704356) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 7674737338654227218470) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640382) (lf 109963377180726)) (node (node (lf 16040452263) (lf 134705745281094) (lf 16040452263) (lf 16040452263)) (lf 16510599366) (lf 3309887) (lf 15435907174))) (node (node (node (lf 1663115) (lf 109959619362888) (lf 1663115) (lf 1663115)) (node (lf 106115557171361) (lf 107764488110088) (lf 106115557171361) (lf 106115557171361)) (lf 1892455) (lf 15301640199)) (node (node (lf 48929945329673) (lf 137999446966294) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453641) (lf 7453367392674450538516) (lf 44535120453641) (lf 44535120453641)) (lf 2023651) (lf 126454038577176)) (node (node (lf 6778298403) (lf 1103492970520854566) (lf 6778298403) (lf 6778298403)) (node (lf 14966972615) (lf 15570763864) (lf 14966972615) (lf 14966972615)) (lf 3260681) (lf 12483117114)) (node (node (lf 169328347742228) (lf 138004682096728) (lf 169328347742228) (lf 169328347742228)) (lf 6107521051) (lf 3391829) (lf 123158188621920)))) (node (node (node (node (lf 1204359) (lf 918834384642424884) (lf 1204359) (lf 1204359)) (node (lf 136902151184537) (lf 936830091722391560) (lf 136902151184537) (lf 136902151184537)) (lf 15101321435) (lf 3441009)) (node (node (lf 1695883) (lf 136347898544234) (lf 1695883) (lf 1695883)) (node (lf 46734412161093) (lf 127557308121096) (lf 46734412161093) (lf 46734412161093)) (lf 136904835916005) (lf 1008906381149601846)) (node (node (lf 4228128799) (lf 1130494776270176282) (lf 4228128799) (lf 4228128799)) (node (lf 99740291179273090748661770) (lf 93464394285078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130791) (lf 9150620972045170425880)) (node (node (lf 2617548809) (lf 138001998348358) (lf 2617548809) (lf 2617548809)) (lf 5704933443) (lf 3277083) (lf 116561923440716))) (node (node (node (lf 2483134469) (lf 981890284097585206) (lf 2483134469) (lf 2483134469)) (node (lf 9224227824150620029082) (lf 738675003700232200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564843680) (lf 3383707)) (node (node (lf 12013707411) (lf 134703328296968) (lf 12013707411) (lf 12013707411)) (node (lf 125908377247941) (lf 666609716570521612) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 1008916277022687304)) (node (node (lf 158336117121054) (lf 1130507970812559392) (lf 158336117121054) (lf 158336117121054)) (node (lf 114912724082885) (lf 127555698196516) (lf 114912724082885) (lf 114912724082885)) (lf 2105595) (lf 1572916)) (node (node (lf 103915460010125) (lf 1130512371275055172) (lf 103915460010125) (lf 103915460010125)) (lf 12544182333624451366932) (lf 3375413) (lf 125358956118106))) (node (node (node (lf 1368199) (lf 105565599547450) (lf 1368199) (lf 1368199)) (node (lf 106115691405487) (lf 90165859352584) (lf 106115691405487) (lf 106115691405487)) (lf 1603336999258325028) (lf 1035911486239457304)) (node (node (lf 10256632912558071889926) (lf 1103473177566429196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12027736546106338197510) (lf 7305649324896429572116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 24696963152) (lf 1117019160485757030)) (node (node (lf 87650737709102135901454371) (lf 134701180977188) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6375989323) (lf 1044949473899970598) (lf 6375989323) (lf 6375989323)) (lf 17249018049) (lf 123157516910646)) (node (node (lf 3691421747) (lf 1130517869235929162) (lf 3691421747) (lf 3691421747)) (lf 66526426865737) (lf 3227973) (lf 1032298))) (node (node (node (lf 147339658502154) (lf 8486484170782192386124) (lf 147339658502154) (lf 147339658502154)) (node (lf 1153027620231151776) (lf 15570763784) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 13208400238163494748198) (lf 16644104312)) (node (node (lf 12349284500) (lf 137999849668630) (lf 12349284500) (lf 12349284500)) (node (lf 48933166948361) (lf 8191246162823429537812) (lf 48933166948361) (lf 48933166948361)) (lf 2056403) (lf 94568200962072)) (node (node (lf 94569074278532) (lf 134701315194918) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465225) (lf 891820484265033796) (lf 5436465225) (lf 5436465225)) (lf 3244301) (lf 14228652116)) (node (node (lf 11437512784544503578646) (lf 138004683096174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245066907) (lf 3318163) (lf 109962706370632))))) (node (node (node (node (node (lf 155659) (lf 1117009267364134996) (lf 155659) (lf 155659)) (node (lf 135802505339063) (lf 127552744161288) (lf 135802505339063) (lf 135802505339063)) (lf 794715) (lf 3539301)) (node (node (lf 918828891648401546) (lf 9150621000632472748108) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 5033730115) (lf 891820483057057800) (lf 5033730115) (lf 5033730115)) (lf 135805324288199) (lf 136350985707640)) (node (node (lf 10404368998033136959498) (lf 138001997414422) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 128107132035271) (lf 127553281654804) (lf 128107132035271) (lf 128107132035271)) (lf 9224480056518695862450) (lf 819738702179123224)) (node (node (lf 6912532515) (lf 138001058709546) (lf 6912532515) (lf 6912532515)) (node (lf 123709085573325) (lf 1071984267951456326) (lf 123709085573325) (lf 123709085573325)) (lf 3260687) (lf 1572970))) (node (node (node (lf 1597579) (lf 109964048269364) (lf 1597579) (lf 1597579)) (node (lf 136352328261784) (lf 87963077885960) (lf 136352328261784) (lf 136352328261784)) (lf 14967070879) (lf 3252619)) (node (node (lf 1695903) (lf 16441851912) (lf 1695903) (lf 1695903)) (node (lf 97926090784102505085681668) (lf 5682263784414951669772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136355080093924) (lf 105565598990343)) (node (node (lf 6375596055) (lf 1130512368456482842) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 738675007189975066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023607) (lf 13423181896)) (node (node (lf 1342104577679573002) (lf 16443572408) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 14295916691) (lf 3326241) (lf 13691076684))) (node (node (node (lf 11074117765) (lf 900819989488533558) (lf 11074117765) (lf 11074117765)) (node (lf 12685107373) (lf 1071941381091704840) (lf 12685107373) (lf 12685107373)) (lf 7181492323) (lf 100064618266635)) (node (node (lf 1220629) (lf 134704133701640) (lf 1220629) (lf 1220629)) (node (lf 7822338331541218279556) (lf 720657306387398676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523735143) (lf 1117004866834595916)) (node (node (lf 123708011454623) (lf 1130525562998865952) (lf 123708011454623) (lf 123708011454623)) (node (lf 1062963875027697860) (lf 127554355396644) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2105533) (lf 15033172020)) (node (node (lf 1062952877763674252) (lf 1103512763743715396) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 134154714382484) (lf 3408183) (lf 126458870415456))) (node (node (node (lf 106507) (lf 116561118478420) (lf 106507) (lf 106507)) (node (lf 864796144299327646) (lf 891803990382395400) (lf 864796144299327646) (lf 864796144299327646)) (lf 130307766132901) (lf 1105972)) (node (node (lf 13745439023113) (lf 1103512759985618956) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843527) (lf 7305658332095684329492) (lf 15503843527) (lf 15503843527)) (lf 1666396739890462770) (lf 102264782405656)) (node (node (lf 11476983971) (lf 1130496976098770982) (lf 11476983971) (lf 11476983971)) (node (lf 14027448523) (lf 936853188446388286) (lf 14027448523) (lf 14027448523)) (lf 3260675) (lf 12886425658)) (node (node (lf 12282388627) (lf 138002668650576) (lf 12282388627) (lf 12282388627)) (lf 12691792317210304249880) (lf 3342663) (lf 11543756852)))) (node (node (node (node (lf 548899) (lf 1117018063457157220) (lf 548899) (lf 548899)) (node (lf 1107989974287311026) (lf 738671705165299720) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 794701) (lf 3457383)) (node (node (lf 1187979) (lf 116556689129556) (lf 1187979) (lf 1187979)) (node (lf 14161584323) (lf 936857579513495560) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 125353386082356)) (node (node (lf 981871590588432522) (lf 16845045782) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127556839325892) (lf 84668301131798) (lf 127556839325892) (lf 127556839325892)) (lf 2023543) (lf 7527172385566955733016)) (node (node (lf 127005875298467) (lf 1130514568553513002) (lf 127005875298467) (lf 127005875298467)) (lf 123709085524113) (lf 3211543) (lf 116561655005256))) (node (node (node (lf 7158066364012550996100) (lf 12885934132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1414164371814629418) (lf 12348211208) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332287299617) (lf 3449251)) (node (node (lf 14026940557) (lf 134701180551176) (lf 14026940557) (lf 14026940557)) (node (lf 117111747289283) (lf 6272559594774731063308) (lf 117111747289283) (lf 117111747289283)) (lf 61030076801067) (lf 126456723202150)) (node (node (lf 14966595743) (lf 1130525562596212762) (lf 14966595743) (lf 14966595743)) (node (lf 981897982089117834) (lf 7305658338692754096160) (lf 981897982089117834) (lf 981897982089117834)) (lf 25233924184) (lf 15033794656)) (node (node (lf 102815948431523) (lf 1103496270666399806) (lf 102815948431523) (lf 102815948431523)) (lf 14698569923) (lf 3457321) (lf 123159530176596))) (node (node (node (lf 13221798021) (lf 1116992771199942710) (lf 13221798021) (lf 13221798021)) (node (lf 69823216705591) (lf 87966836064264) (lf 69823216705591) (lf 69823216705591)) (lf 15504007363) (lf 900803497686532120)) (node (node (lf 83572884127876) (lf 138003608223752) (lf 83572884127876) (lf 83572884127876)) (node (lf 8412670172896167501956) (lf 855765297221779476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826438324303) (lf 1026943869403299936)) (node (node (lf 1008894837821472912) (lf 1130496975964553252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1062963875027648652) (lf 7674728331454972461094) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1153058959936815292) (lf 16643981364)) (node (node (lf 12819226795) (lf 1130517868967493702) (lf 12819226795) (lf 12819226795)) (lf 14899888326) (lf 3211583) (lf 15301689444))) (node (node (node (lf 1155211) (lf 7822338331533634011208) (lf 1155211) (lf 1155211)) (node (lf 106115691421881) (lf 1071947978161569800) (lf 106115691421881) (lf 106115691421881)) (lf 9003074085041039229092) (lf 1573003)) (node (node (lf 48929945346057) (lf 134705744871444) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166964805) (lf 101165002588180) (lf 48933166964805) (lf 48933166964805)) (lf 2007251) (lf 119856968712216)) (node (node (lf 15235113123) (lf 1130511269750145062) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 127556637884486) (lf 13893198023) (lf 13893198023)) (lf 3383707) (lf 123157785346106)) (node (node (lf 169328347856932) (lf 1130534362313244752) (lf 169328347856932) (lf 169328347856932)) (lf 1794139) (lf 3342667) (lf 102266124976186)))) (node (node (node (node (lf 1204357) (lf 136350985551978) (lf 1204357) (lf 1204357)) (node (lf 106115288719513) (lf 882786895388639240) (lf 106115288719513) (lf 106115288719513)) (lf 69825364451359) (lf 3285391)) (node (node (lf 1695889) (lf 9150612004428334268512) (lf 1695889) (lf 1695889)) (node (lf 15235375299) (lf 111056580591624) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 9060728884)) (node (node (lf 1302559) (lf 138004682096662) (lf 1302559) (lf 1302559)) (node (lf 58829979639883) (lf 90165859352598) (lf 58829979639883) (lf 58829979639883)) (lf 8523800679) (lf 8412670144302153367576)) (node (node (lf 1035927981531652230) (lf 138004279935018) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1008921229322158224) (lf 3326231) (lf 13422641224))) (node (node (node (lf 2483101701) (lf 7379535399074901999670) (lf 2483101701) (lf 2483101701)) (node (lf 103916399583387) (lf 114354578178056) (lf 103916399583387) (lf 103916399583387)) (lf 140752589668560) (lf 3219847)) (node (node (lf 1543675923) (lf 138000118136840) (lf 1543675923) (lf 1543675923)) (node (lf 125907840344261) (lf 7305577262904345001996) (lf 125907840344261) (lf 125907840344261)) (lf 1630363545428901930) (lf 954873081225707592)) (node (node (lf 1318945) (lf 1130494776672829472) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 7674593222366639472676) (lf 44535388921869) (lf 44535388921869)) (lf 1121531563521933496) (lf 1409150)) (node (node (lf 837765199679471754) (lf 134705745215550) (lf 837765199679471754) (lf 837765199679471754)) (lf 5973385237) (lf 3244331) (lf 136353669906516))) (node (node (node (lf 188423) (lf 1008911882130292794) (lf 188423) (lf 188423)) (node (lf 1432213954964668446) (lf 882795691481792520) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 195719848542276) (lf 1008889888475185176)) (node (node (lf 116558434312324) (lf 138004682096648) (lf 116558434312324) (lf 116558434312324)) (node (lf 98531217785703672605851654) (lf 6051252713483388846100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407076245678) (lf 123154363039840)) (node (node (lf 2885984291) (lf 1103490771363348516) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 891803991590617126) (lf 6376005711) (lf 6376005711)) (lf 1720444884563509310) (lf 112162400469046)) (node (node (lf 16040583343) (lf 138004280164422) (lf 16040583343) (lf 16040583343)) (lf 135254830104774) (lf 3350935) (lf 136354877866086))) (node (node (node (lf 1155085) (lf 8486457149184428113996) (lf 1155085) (lf 1155085)) (node (lf 141300197695649) (lf 108863999754248) (lf 141300197695649) (lf 141300197695649)) (lf 61029808136231) (lf 15301927012)) (node (node (lf 48930482233353) (lf 134701180551190) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964745) (lf 7674728321559367811092) (lf 48933166964745) (lf 48933166964745)) (lf 2023635) (lf 10201415704)) (node (node (lf 6778429477) (lf 1130514568285077542) (lf 6778429477) (lf 6778429477)) (node (lf 16040714439) (lf 130857454469230) (lf 16040714439) (lf 16040714439)) (lf 3326217) (lf 136351925076026)) (node (node (lf 1499191) (lf 138004280361054) (lf 1499191) (lf 1499191)) (lf 52232909905995) (lf 3227993) (lf 125357211877476)))) (node (node (node (node (lf 1335431) (lf 954863182198259764) (lf 1335431) (lf 1335431)) (node (lf 105565532897432) (lf 81369766199304) (lf 105565532897432) (lf 105565532897432)) (lf 123710025195727) (lf 3457393)) (node (node (lf 1302663) (lf 134699569741832) (lf 1302663) (lf 1302663)) (node (lf 55530505183301) (lf 1071971067906097160) (lf 55530505183301) (lf 55530505183301)) (lf 128108608659657) (lf 1026920779659116598)) (node (node (lf 2080595991) (lf 1130496975293464602) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 12348751894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040055) (lf 83571340296216)) (node (node (lf 319497) (lf 138002266783818) (lf 319497) (lf 319497)) (lf 5704933395) (lf 3178785) (lf 119860458373196))) (node (node (node (lf 4630618117) (lf 105565330948150) (lf 4630618117) (lf 4630618117)) (node (lf 9224227824150619963546) (lf 891797393312530440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 140752589553824) (lf 3408255)) (node (node (lf 14161191059) (lf 138001863180296) (lf 14161191059) (lf 14161191059)) (node (lf 117111747289221) (lf 8191020978444014092300) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 1026930675263766600)) (node (node (lf 1297089471455674392) (lf 1130511269347491872) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 114912724082829) (lf 7674737337554715590692) (lf 114912724082829) (lf 114912724082829)) (lf 2056429) (lf 13422362676)) (node (node (lf 130303739076749) (lf 1103496271069052996) (lf 130303739076749) (lf 130303739076749)) (lf 117112149942421) (lf 3391797) (lf 14630600794))) (node (node (node (lf 1630343) (lf 981886980462428218) (lf 1630343) (lf 1630343)) (node (lf 106115691405471) (lf 127554354970632) (lf 106115691405471) (lf 106115691405471)) (lf 195719848296484) (lf 1116976279532273688)) (node (node (lf 10256632915856673923078) (lf 1130496974353940492) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13490512067) (lf 7453223277486374420500) (lf 13490512067) (lf 13490512067)) (lf 974947) (lf 136348502573176)) (node (node (lf 11208532131) (lf 1130525563267301412) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 999890383050309670) (lf 7449731147) (lf 7449731147)) (lf 17248821441) (lf 125356540198966)) (node (node (lf 3959857203) (lf 138002265997386) (lf 3959857203) (lf 3959857203)) (lf 48933972287513) (lf 3162439) (lf 16644030584))) (node (node (node (lf 95117487743109) (lf 981896877409255500) (lf 95117487743109) (lf 95117487743109)) (node (lf 1153027620231119008) (lf 882809985133166600) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 128108608643271) (lf 16643981323)) (node (node (lf 12349341849) (lf 138000118136854) (lf 12349341849) (lf 12349341849)) (node (lf 48933703852041) (lf 7674755343157132083220) (lf 48933703852041) (lf 48933703852041)) (lf 2056371) (lf 1026915283241828376)) (node (node (lf 125355869642914) (lf 137999850078246) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436448841) (lf 936856480538820676) (lf 5436448841) (lf 5436448841)) (lf 3260685) (lf 14631305306)) (node (node (lf 11437512780695877238806) (lf 666609712007053320) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122610245001371) (lf 3375461) (lf 1117002670294368328))))) (node (node (node (node (node (lf 548875) (lf 1026940573351444570) (lf 548875) (lf 548875)) (node (lf 135802102669479) (lf 81365337014280) (lf 135802102669479) (lf 135802102669479)) (lf 745557) (lf 3359079)) (node (node (lf 918828891447050372) (lf 1117004866230616140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5033746499) (lf 936856480001851400) (lf 5033746499) (lf 5033746499)) (lf 128108608413863) (lf 109960223064116)) (node (node (lf 85232590957989897410068490) (lf 138002265882646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 128107132035269) (lf 1071938082557329428) (lf 128107132035269) (lf 128107132035269)) (lf 2040053) (lf 837753100688637976)) (node (node (lf 6912663591) (lf 1130507971483648042) (lf 6912663591) (lf 6912663591)) (node (lf 123709085573321) (lf 127557308186704) (lf 123709085573321) (lf 123709085573321)) (lf 3293455) (lf 16644571256))) (node (node (node (lf 1335443) (lf 116561118134324) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 90162369576968) (lf 1531963) (lf 1531963)) (lf 1008928926708908190) (lf 3375481)) (node (node (lf 1695919) (lf 16844505096) (lf 1695919) (lf 1695919)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542600) (lf 109964048785480)) (node (node (lf 6375858207) (lf 1130514567479771162) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 7305658335394219212826) (lf 927853687049044106) (lf 927853687049044106)) (lf 2039929) (lf 13691617356)) (node (node (lf 1342130965958639626) (lf 138004682702958) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1794259) (lf 3359011) (lf 136353133035596))) (node (node (node (lf 13221601413) (lf 8412634131997808754742) (lf 13221601413) (lf 13221601413)) (node (lf 12953559213) (lf 738678302235164680) (lf 12953559213) (lf 12953559213)) (lf 15504023779) (lf 10201653272)) (node (node (lf 46732801155093) (lf 138002668584968) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412634141899923931268) (lf 738671705165316116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927759) (lf 1008922873824018516)) (node (node (lf 123708011454617) (lf 1130534359092019232) (lf 123708011454617) (lf 123708011454617)) (node (lf 936861435992506508) (lf 1071984265669754916) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007277) (lf 15301640244)) (node (node (lf 8707709974640019669132) (lf 1130534361507938372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14967005383) (lf 3424567) (lf 15033253984))) (node (node (node (lf 221195) (lf 119859653361754) (lf 221195) (lf 221195)) (node (lf 864796144299262110) (lf 936839987327189000) (lf 864796144299262110) (lf 864796144299262110)) (lf 128108474179749) (lf 12214919222)) (node (node (lf 48929945346069) (lf 1130488178797658132) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486430125394151096454) (lf 7674593213570546450452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023669) (lf 12886147096)) (node (node (lf 12013854883) (lf 138001058676774) (lf 12013854883) (lf 12013854883)) (node (lf 14027448519) (lf 104465953390654) (lf 14027448519) (lf 14027448519)) (lf 3318163) (lf 109963645616186)) (node (node (lf 12550824099) (lf 1130525566220091472) (lf 12550824099) (lf 12550824099)) (lf 12691900407449987481624) (lf 3457353) (lf 100067101720630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869323364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107986675685277862) (lf 747678904554258440) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 696397) (lf 3391851)) (node (node (lf 1187975) (lf 8486529214475047567450) (lf 1187975) (lf 1187975)) (node (lf 15235326147) (lf 108857557303304) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394310) (lf 126452897726516)) (node (node (lf 981886983952621706) (lf 138003608223766) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 127557309112518) (lf 127553683800086) (lf 127557309112518) (lf 127557309112518)) (lf 8523817079) (lf 7822320290746845429784)) (node (node (lf 819750800901554310) (lf 1130517867088445482) (lf 819750800901554310) (lf 819750800901554310)) (lf 1008921229322191048) (lf 3227927) (lf 119860189937736))) (node (node (node (lf 1089541) (lf 918844280247222324) (lf 1089541) (lf 1089541)) (node (lf 1414164371814629402) (lf 104457765568520) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 141302345490641) (lf 3473785)) (node (node (lf 14027071633) (lf 137999715434504) (lf 14027071633) (lf 14027071633)) (node (lf 125907840311491) (lf 828743704692031500) (lf 125907840311491) (lf 125907840311491)) (lf 61030076604459) (lf 136352327852152)) (node (node (lf 12819095707) (lf 138004279803930) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 1044926383752790048) (lf 1679437) (lf 1679437)) (lf 141303956185273) (lf 15302230116)) (node (node (lf 783720904639398026) (lf 1130517868430622782) (lf 783720904639398026) (lf 783720904639398026)) (lf 1744981) (lf 3522857) (lf 125358553464916))) (node (node (node (lf 882795696851353733) (lf 100064014712886) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 69823216672799) (lf 127554086502408) (lf 69823216672799) (lf 69823216672799)) (lf 15504007331) (lf 918817895927611416)) (node (node (lf 116558434312338) (lf 16443572232) (lf 116558434312338) (lf 116558434312338)) (node (lf 1630279) (lf 891794094777614356) (lf 1630279) (lf 1630279)) (lf 16040902862) (lf 1035951068658057312)) (node (node (lf 1008911880453079184) (lf 138001058660388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1695823) (lf 882796792335859750) (lf 1695823) (lf 1695823)) (lf 69826438225983) (lf 1032244)) (node (node (lf 16040452267) (lf 138001997561926) (lf 16040452267) (lf 16040452267)) (lf 16510599378) (lf 3244351) (lf 136354743648356))) (node (node (node (lf 1269899) (lf 1035937872572366920) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 891806189405683720) (lf 106115691389089) (lf 106115691389089)) (lf 9003074083391570215076) (lf 13422362631)) (node (node (lf 18143619751945) (lf 138004279754772) (lf 18143619751945) (lf 18143619751945)) (node (lf 40136939708425) (lf 855765298966937620) (lf 40136939708425) (lf 40136939708425)) (lf 2007219) (lf 123155503644696)) (node (node (lf 8338730055520019054755) (lf 1103490771497566246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 114361558040656) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 125356808634426)) (node (node (lf 169328347856916) (lf 16443572312) (lf 169328347856916) (lf 169328347856916)) (lf 6376087627) (lf 3178833) (lf 102266125140026)))) (node (node (node (node (lf 1335429) (lf 11543756906) (lf 1335429) (lf 1335429)) (node (lf 136902151184567) (lf 891794094777597960) (lf 136902151184567) (lf 136902151184567)) (lf 12913153249393756454942) (lf 3375473)) (node (node (lf 1302667) (lf 1117019159479009382) (lf 1302667) (lf 1302667)) (node (lf 8338874188302428700867) (lf 127556905418760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266164902) (lf 900819990092513334)) (node (node (lf 2214846491) (lf 1130491477735243802) (lf 2214846491) (lf 2214846491)) (node (lf 58829979607107) (lf 127554354970646) (lf 58829979607107) (lf 58829979607107)) (lf 8523800631) (lf 954846691000483864)) (node (node (lf 8486322024707295297670) (lf 1130534359763107882) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1008921229187940496) (lf 3195163) (lf 136352864600136))) (node (node (node (lf 4630585349) (lf 8043618185729653817398) (lf 4630585349) (lf 4630585349)) (node (lf 105015911211163) (lf 5905760264) (lf 105015911211163) (lf 105015911211163)) (lf 123709957996704) (lf 3416479)) (node (node (lf 1812127763) (lf 16845832200) (lf 1812127763) (lf 1812127763)) (node (lf 125908377215173) (lf 7453151215494289850380) (lf 125908377215173) (lf 125908377215173)) (lf 15906676941) (lf 981894678989979720)) (node (node (lf 158331889238040) (lf 1130496975696117792) (lf 158331889238040) (lf 158331889238040)) (node (lf 42336231399437) (lf 747687704002871332) (lf 42336231399437) (lf 42336231399437)) (lf 2056411) (lf 12214255668)) (node (node (lf 95119232770189) (lf 138004280098878) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 3260715) (lf 14228111444))) (node (node (node (lf 319495) (lf 105565599383610) (lf 319495) (lf 319495)) (node (lf 11732696719070832541726) (lf 891802890870751240) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 195719848542244) (lf 1008889888743620632)) (node (node (lf 84022336846697872777953286) (lf 1103463281961631756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736542807803314182) (lf 720657310145576980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 131407076245678) (lf 1035953267681312868)) (node (node (lf 2886000675) (lf 1130514568150859812) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 1044943976341749798) (lf 7449747535) (lf 7449747535)) (lf 1720444884026638398) (lf 116560447045686)) (node (node (lf 1071961176664260774) (lf 1103512763877933126) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332287332425) (lf 3547567) (lf 15436071014))) (node (node (node (lf 147335430619140) (lf 954875279644983372) (lf 147335430619140) (lf 147335430619140)) (node (lf 869299194305118368) (lf 114361557975048) (lf 869299194305118368) (lf 869299194305118368)) (lf 13208400242012121219142) (lf 15435874315)) (node (node (lf 101715631349909) (lf 137999715434518) (lf 101715631349909) (lf 101715631349909)) (node (lf 48933703852101) (lf 7674737328758622568468) (lf 48933703852101) (lf 48933703852101)) (lf 2023603) (lf 136349643374616)) (node (node (lf 125905692565667) (lf 1103496269055787046) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1071984267414585406) (lf 16040845519) (lf 16040845519)) (lf 3178765) (lf 13423345736)) (node (node (lf 34638307581975) (lf 1130534363252768862) (lf 34638307581975) (lf 34638307581975)) (lf 52232909905947) (lf 3342681) (lf 136352328155256)))) (node (node (node (node (lf 1597575) (lf 1026920777309929524) (lf 1597575) (lf 1597575)) (node (lf 136352328261814) (lf 999880487445102600) (lf 136352328261814) (lf 136352328261814)) (lf 15101321423) (lf 3482023)) (node (node (lf 1433735) (lf 137998104625160) (lf 1433735) (lf 1433735)) (node (lf 55531042054213) (lf 15569977352) (lf 55531042054213) (lf 55531042054213)) (lf 136904835915977) (lf 1116992772206690358)) (node (node (lf 4228112411) (lf 138001058578458) (lf 4228112411) (lf 4228112411)) (node (lf 113813212455107) (lf 104459510726678) (lf 113813212455107) (lf 113813212455107)) (lf 16712130743) (lf 1116976278928293912)) (node (node (lf 303113) (lf 134704134553680) (lf 303113) (lf 303113)) (lf 1745107) (lf 3211553) (lf 123158993305676))) (node (node (node (lf 4630683653) (lf 1116998272918945846) (lf 4630683653) (lf 4630683653)) (node (lf 9224218816401005428890) (lf 909811792090447880) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859683) (lf 3441023)) (node (node (lf 12013756563) (lf 134703462531080) (lf 12013756563) (lf 12013756563)) (node (lf 125907840311429) (lf 1044916486805815308) (lf 125907840311429) (lf 125907840311429)) (lf 7449960551) (lf 1035937874518523976)) (node (node (lf 158336117121048) (lf 1130512368859136032) (lf 158336117121048) (lf 158336117121048)) (node (lf 112713566560397) (lf 891802892078989348) (lf 112713566560397) (lf 112713566560397)) (lf 2056381) (lf 13690830900)) (node (node (lf 846771849111306380) (lf 138001863344196) (lf 846771849111306380) (lf 846771849111306380)) (lf 134154714497220) (lf 3473717) (lf 136354072559706))) (node (node (node (lf 4899151881) (lf 981886981804605498) (lf 4899151881) (lf 4899151881)) (node (lf 106115691372719) (lf 1071946878649925640) (lf 106115691372719) (lf 106115691372719)) (lf 130307497681093) (lf 83571944439832)) (node (node (lf 10256632915856606773254) (lf 1130507969470382092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13893181639) (lf 7674584206371291693076) (lf 13893181639) (lf 13893181639)) (lf 974931) (lf 11543969816)) (node (node (lf 11476967587) (lf 134705745002532) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 127554489614374) (lf 6375989319) (lf 6375989319)) (lf 3219847) (lf 126456051843126)) (node (node (lf 3959873587) (lf 1130525565817438282) (lf 3959873587) (lf 3959873587)) (lf 66526963769417) (lf 3211591) (lf 12886310964))) (node (node (node (lf 112711552868493) (lf 1008918473831350348) (lf 112711552868493) (lf 112711552868493)) (node (lf 1153027620096901280) (lf 891817184522125320) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 128108608643239) (lf 1032203)) (node (node (lf 1269787) (lf 16845832214) (lf 1269787) (lf 1269787)) (node (lf 12101460473106039078920) (lf 936830092259754004) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1859795) (lf 954846689523826712)) (node (node (lf 1026915284114751620) (lf 1130525563401519142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223437) (lf 936857580050448454) (lf 6510223437) (lf 6510223437)) (lf 3162383) (lf 15033958496)) (node (node (lf 105015777091763) (lf 101164465094664) (lf 105015777091763) (lf 105015777091763)) (lf 1126021967331868874) (lf 3391845) (lf 109962706534472))))))
set_option maxRecDepth 524288 in
private def p19990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf44e64c4783da2fbc2944c45825e043a621c119023a245a2dec5bd03d9310629c84fd09e204ac607820f04d530fe4ba8475139115e631a8578987b2e4c2fe4c2d8c6a16ca408cc2d102130ee08b8c39811601e42bf86330aed30c626087d6985b1304409493986ca24e2615c35d06c227222b4c5e5011615a42c44bbb8ac626862c1808a933b022c16a8583130b18942f0496380ae01644b8493980da14dc5dd48ff8a7e14ec29c84fd09e2083c13f826291ef0a1c16d468397fe073401381b486272f444e841538626305c60482ab02a61a0c4c248198b1e035a341c2ab0626054c0e8853f0a7614e4034868304fe098c13381f5022a04cc09789388d070aac1898153182e074429c812b04d607d447f805b1032047405b805500d21a0c47b80a9069e037a47bc0af09b22682341c0730d0612bc4ce4819821e247a402c07306ca02a20a9cc171812074402d85390a6e080c135818f012e029408a8133025e00ac0a9815d065a201402a8819185601546168956903314dc48e898d1032264a402c0971812258c47e431383a2016c47b815d18620744155853f0a7614e41898115026604bc095827f04c607d44024c37986e022a617cc2f0115268e312858e900b01b440289a2986f163c3128582934724cc49cc8ff116e015449c891f134603a405b8c2f8b0a164406b431383a20c4c036880500b614e413580a903ea043c4998c2f123e0d3c47f8055016e037e04585830ac6163c06f4c3589b2231a617c8ff023a247a613c11d0242243a499c06700d2247247bc8f71265307648e811d11f9253e319858a9267074429c826b0406253a47bcc2703a201b4402805b05560454099812f025630bc03488f7031e080c60e48f791ee2464499895d06c6303407488ae981b01546064bfd81162ff42b749a391fe268c02a8363011530ce0e8805b1863080c0c74c2f83a2016c0c782031309309e29f853d03a201b440281c1002e309c0488080985b067c4618c2b80d20d742578c29834e16cc2af85810115309e29f853d03a201b440281c10a7209ac10183130101253e4a78c1d833e22da4b1c027134e00ac29b80a502660cb44788907121e12bc1fc8808862714fc29d8539012202ac18948058a72309a155c53f0a7a14e41558c1d00da20144b181d10382309e0b281b4984b0c041634c2388e60b6a5fcc20304c5258e40289631306066c46a4805900a016c0e8815d17f2063a610c11d01ad307e0e8820e983b305c1554c1b8c6a165a60cc3f90209305e29f853d0a7207140e48071039a057c0da45dd8c66177260ac35300b20484609c08b0b06158c2f082d29823167409c4c0f8a7204ac1378266981b02dc605c08b0b06301e2b1858f01b127ce0ce8982934f04bc5ff42ab934e27cc155853902fa258c0cc8983180e080c1354c07855607444c1819902fa258a4f9c53709f613c4099812f13ee27cc6034c098a72060e038818297770cf419445a980e62eea2b3c5670b51301e4f18c0597a20f52601c63d0c1f18dc3074183839a06c20bec17d002e060a087c5390a6e01bc0874bfd8c6615fa4f9c9310a6e20661fc872a902b14dc1af835b101727645e889e285570aac0e888059306067446a42ab8556200e29c826b0fe304cc3f847fd8ad6258a3f8c4fb17551876048809304d5185e02d81d10ad705740c745578ad61872189c27f04cd0aae4fd831317fa0aac5f5849b0fe227cc2ab89ed05e20bdc4ec89c700ba0a245fd455793e614f427c84e90aae276402e8ba317f611bc2b6c019005605ea2abc2f511a90c4e5fe881904960aac27d84f10626136c30b856d0c72155c342c411079d0c4e3fe89f305fa2352155c53718020aac2508805080e202a155c53d0a7614dc27c84f109d211ac29882b505562054405868510060cac18989e2980313ec27482b7077d2ffe29c8537022701bc0894bfd84961cd45cac50f17292fee27d84f105ce0dcc1e74bf98406269a132c4fb09e20f42131c2650146098a5fbc50b05660efa5fac22f0b9215b4313852897c72f8c2e4416982ce05a42824bf38a0e127c2984bf18a1e15525f7c62917db18dc2de4beb8a3e141c2ad82170a652fa6287852a97cf058c0164be58a2e15522e1c63b0b852f8e31d85ba97c3076c0f74bdf83b6061c0fc4bdd8a0a2f6e013802908a12f660e581ae872f12dc15d8344871f0e3c04a839697af14241df4bd5802a00a41624bd382c2057c5e54bd180e60db4148832c979f11f42824bcd819a009c0c0423f8a72091411f4bcb8a7208fa5e4c51d0a692f1e123854c978b0bc45484bc380ba148417345918c2a16425e0c05d06da2efe173848588fa1214282416382c2058c28243cd8a420f3402e836d05cd2ef603988cd17770dbc1964bb98a3a14c25dbc37701512ed627984ff079d2ece28d8534976303dc06a4baf811e02740a74bad88620da41ca4bab89e20f3a1e9c3d309ea0f325d4c53b087910be217854c974f230c1fc88cc829b04b40a5814d0aba15325d2c3cf079a14845d14b9f80e60a2c5cf4ba386ce0174180828905cd2e86096843106d2109a5cfc33b06ca0c925cec52908ae2e6e31485ff8c6e17fa5ccc4fb09da0e3625d854c870f0e1c1c680a8972f143c24c84bd172b14a42a98627172718ec31c4b91818204325c7c5130a552e361d183a500592e2e0b281cb032d) (ReplayFast.packedGroup 6 0x160c31285e1122625d4257894d89a6260a489c19d0fda029404b80530a6e2f44196897105020a2c16982ef12d91fb629b87ec907b0294051883d11ef0d8c2698814907b23dc2f086250b060454029883d00d6022a482c9230ad6253247bc8f71079065e05280a3013a025c29b89ab17a20cb44d4802b0502308c0cb483d83ea04c405280a3013a025c29b84f109f6063c0ca802b065a20f44f048f7924607d407f8101014602740298905095e06544ca8473090e23dc4c5456b814602742b5490583ea24123fec1f5014602743fe490581460274029819508e623dc48289d9090e27ea482c48b17f22752481c19d01fe0404098811500a623ec4878923175623f4034808b0b0618942f08c3303ea240c48384af122a2fe44894903814a028c04e809700a614dc5e8832d120a00ac140828b032e240c2398c4b85de0b52619c131121e2eac0978901033a23ec49188fd022a014c034808b0b0a18542e882551226153c48a8bf9814a028c24184d697eb0d8c40a4be392822f4449f4bb18c2a1742479c115012e014c29b853901d223cc06b4bab8a6e0d6c1af890717a22412410c821036916e62fd85b8933324c411589968bb718942ed494382be07122f2c5d50bc924ae02281b702be05ea408c115021e2042494c53917f1248e038884e8e030394380491f82ba30ca48cc05300ee0184486c5710af523c605b80d68b7b01a40d244e98c6e16f2080c10117c613a2427c539109d13a608084e9174e03e23b9c0c501f113a608088f1025e1dcc27448f381660442478c10f0201172e31b85ca91cf014c08c813701ae268c2d0470b8c2a16da380c0ef11e513a63f3870a8203040429f853b121a13a448b88a9033a247c48d820304f623c4074870a89d322a438088e709d213ec0cf819d123e2464497891b009205740c08467077e2ec2486c70111ce243407b891e921b040438088e701c207d4478881100aa03742c586330ade22a40cf819d123224bc48d804902ba24ac0c0890d08ce00dc491490d925e018417e82f505f624a44928923090e2e8a380c1010e02247c10a8784911b051c21e47018e02031427484fb07821722380c70111e2039c495484f82ca072c0da4761833a246a37ac74b0b931bd406387b2820317240808761049a1f6a426c42706e60f42342c685021d16b630f85ac907b121c1ea4821804e04423f3c7e71007200c47980f5114d200e07680eb11551f9e486894301d2232a38ec1dd0e3a07ba3b9c53f0a7609ea38ec5c10bae18c44194705833e2462342c4fb02622eaa080c1010b9314e43b941018d0a17240b881011041172638285390d0a172438e812f04d6073429f853d03821f9a38ec80303aa1c7403145c98d0a208434281dd045e172431d8627107a312c426483d9066213a382c9990d0a20844808685107a213c0ee822f0b9218ec2dd862703de20cc426821b0e0a039c4d848338a1e14a238ec19d11511a1638e868517ca18f431b85cb12951c760ef871d1136144c5fa471d83be21a429c822f0b9218ec2dd871d1332247c097826b03a220cc4b3819903d91c7627484fb043620cc38e81ef018a031c1e0888c98b3144c294468589e213ec342462b8c5a18aa2c3c587011517ce31b85f2989713a4278853b0a6531160ee81ee988714e442b8c1d907a09344344c0f83ba07b2604c9ab06ba26e25f8c12f04d52f8e094810e974f01bc29b8539017204424a5c1df049a08ba40bc1d50fe30dac26946398c7618e45f84415923a12bc4934089882a054c0448967033a22da20ac08909fa13c429c81d5082a09ac3f8820e90132e9c45447f183aa134427884fb09160f542dac37709a510560ea808909e213ec05281330256135c2da88fe8113022403181d5082a303c3f8820311f624d445980e90dbd1fc6044806303aa14e40d8c1b104d51fb61af835b189516d624583d48b63067c4a5456183aa134a20ac08900c6075429c8560811302240ea8539082a15863f8826b042a099a20ac08903aa303c0ce88ab114e1b7c07588ca83630294269417f869e134a080c1dd17c502260d88089022a015c60485370a7216c440487ed102e06744d38101082a22d446888a902ae2ffc0d38027002a00a405980b90b6a05fc5de88a30c4a119c4618561117a0a1401f800e8b6306c408a85b110222ffc013801502f6269a408cc4311e2045c47945b183620aac6048c0f0132029c2d88c45183916c6257819d022a14dc45388c3023a0cb4454802917fd157e31985b083630aac031819d03620d741b0856283630aac031819d00ae054c0d888b500d2022c2c0855f0b6631640ab80690a6e13e427881a7095e230c2b18bd108ea12644084c5982ae01a460b81a7095e230c49c8c34836314e403881cd0362305c0db89a698af14dc4c68bd11315315629b832911c20cbc628c03100f1269e0cc819d115d1a0e2d085718c4a15c22b1c53711862f44460406382a6018c155853711f6158c08c8125126a25fc5d084d912f1018e29c806300ce01a448d8965025e1a0a2b1c15311f6269c02a82ab189a14e404585830ac6163c628893504de098c629c1f501bd314662880eb12f931464d38c4f80aa0362626c53706ba0d84625c97517a225c206fc05501bd269e05980b7134d2f8e0f68be3045d269e4d3891a9893029413548e18a6e01cc5e8832911c2)) (q (ReplayFast.packedGroup 6 0x15fc31985ef0b0618942f089130aee10a462a89cf05fa0e0a489c05305a6166617a82ef137d0366473822b023e019c02980d9120e277405b80ed0b311c1e0e9891281b316c447380d904560d4418a853702220d3c213824b0a7e14dc29d853910ae09ec0a38ba10e0e242c07689e49243092c29f85370a7614e44e68ba104f6215a06cc11f00ce014c04585830c4a163c1f98907016e036407689dc91c7047c03388e291cf047c2d880670a6e239c0398bd1124224cc427870510760d844f9493380e614dc1b7832d0516044421383290622092c29f853b18ae26241a982ef131e2e841c4827b0eed248629b836f00e60cb4145828117a2014c490884f0e0a022c2c186250bc227cc41d805305a60b6c177847512d9248629b836f00e60cb4140831100a6315c2b4893291cf16c448788e712420d8420a8071109e24f60ce8c4c9243047c03380530116160c312858f1242248c47ec8fd016e036407689909267014c16982f513212486033811f00a6022c2c186250b1e24541f988e3120d245602988fb016e0364076897c91cf16c44878537132e278c038884f130624841a889ed122a2e8405b81f711ce251a490c99700e2213c4c1811f00ce238c48a490f86ee243c48bc1d309a5243e1bb89058b9e21a231bc35906a6263431b89da91ef0ddc08f80670b9e259447e88e3816e07dc06f45b18b620fc448288e31366067447b48e380ce047c4fb853717a227441b0807300a6022c2bf86330aee13644f3893906ca0c5c471490587e20fcc4ef48f782a625fa18bc31718a123ce03189668ffb1ff41964815855626e22d8c5b1102a23cc1b884d2902b16c447987f10b622054479c1d311e306744bf4815902a134a40cc35100a60a1c40c48dd80a6206617982d4902b16c44f3837513a2309c17985b113be0a1c1a88053102a277c1a8806700a615a240ac2d508e613422d8c5b1102a074c053809907f20484033853710322f44194833b065a0a0426784731076014c1af8bbb00a6178416a82ef033a25b2434c19d12c920660e988188b6320540e980a701320fe429b881917a20cb414085b110cf06744bc45b18b6220ee0ce8970903306744ba481589a6202e27884fb06ea0f523fec01f01511c1629c8071039e06d4015853706e20cb231bc36b0b9f073c26945b180ce0bcc60a45898a722634038884f039e06d44ba815f0336255a2b5c99311ba263c1fc8939131913262c4808a8833243c1fc8906882b315c1ae899686c714dc405431d8a9e106218bc32f0651095602980e901b1040608084151261094e257831c832f08ac005800d020e0c5c0d44111814a028c26984c9022216c44918933022a014c0a981970b62248c0a984c9022224cc08a80530a7e14ec29c863704aa022c1298583122e24dc13d86250456216c42b85e1095e173a12ac35d06c5094e09684c90b62248c31b811112660454029808b0b0a18542e882530a9e20ec4c9822b04a207d42b5819f12b9094e08885b1124624cc08a80530116161430a85d104aa07d41298705033e2412382c1110b6208ac2b587048c6f04442d88923126604540298947133204b44fb88150116161430a85d104a2067c3fe45cf86c6029404b80530a6e153c26585cf025a25045e8832d127e0a0414582d505de24f22e7c0a5012e014c29b89df17a20cb44e88281051623ca1b1c53710ce0d8c1b0812d0625065e31b8921136623dc480808b016e160431a85971832045447b808b0b0618942f08c53032d13262d880a50146134c0a9853b0a7e04d413d8923022214f429c8869099224c44cb87e9038205742d8892302222664498811501460274029818f03ea094448a85cf01d202dc3128818899304442d889231266045402984c9011615fc319859d026a1f9c09b4869822216c44918933022a014c49089b9099223c404544c98986132443448f1833e160c4a886250ad624042c781f501d223c2496cc2b13b20d644f149038afe022a3f4c22b0fd123de29b835b06be26ac5e889a886270c4c4ef48f3989627022d8c5b1033a23ea433c53706ba0d845f145b1833a16c231bc12d026624ea311c6370c46139241dc92d025a245a2d8c0a3014a16c44a648218a6e14e441d8867049a214a2d8c821126a04b44bf80a3188225a42788111123614dc29c84fb0a9e16c44b2822b10be0fe460289748b63028c04b85390b61239e07488e6904320840ce8135014a028c47f84d300c523a61158250904306744108968907b029405184d29043044448d80e9022a028c04b80530a72208411589650b6306d40af85b0904302dc03385998206301c2cc470188e6135a088c0a3012e14dc29c8131033a0444410897e822304c405280a3124623cc38088f702211c0629b84f109f601a40358c0513190446481812902221c0407488e8822320f44818115012e014c29b8539022202cc61749458b0a022a474cba711d123ce491883d120604a4098811500a625144c9806913aa022c2c186250b1e23ca4eac131014a028c29b89d513be2f444e8836109a627da4eac0a501460d641ae89d113ee244e24584d6907b20f409881f5033a25fc491899301fe040405280a3013a025c29b818f13ea00ac5fc832d13ee12bc4ef483d833a028c04b85370a7220f4410c91310422592489c19d0fda03fc0808115014a028c02980690116) (q (ReplayFast.packedGroup 6 0xdac08f80670a7e14dc29d853904f604444b2893504561a9442b8853062a0fe4045897f0afe109c31984290b3a04ea088c53b0a7e09ec0d280570222094c11580090a6e14e442b8853062a238c45342538a6e0dac21384290a7614fc13d8539126e094c1948857062a23da194c11f00ce13f4278813b0b4618542c2808b062a084c60e411180ae14ec29f827b023e019c29c832906c608ac20a8857062a022c2c286150ba2044447444158a7614fc13d825389fa13c4129436380ea14ec29f827b06f213f4278856b04a50ca629f853d0a7207143f4853713260fe43be4317801214dc29c88b5101208ac42941a5823e019c00488b3118e22d402b83510456055c04585810c6a16cc0d24313801222a216cc00903ee229a0cbc00911a905fe1b480a882230fe420c81f712fd043e27e84f10426002429b85391166229c45c8809032d041e00488b481b30ddc48b40098a6e00245e88264801b0dc448b4009801a002449180d9020d003600689170013044408780090ec1041e004810081b3044408740638bba15ba006c37710150026004800d00c60aac0a9893c80c70034004834f0ac1003600480630a7e14dc29d8539001a05fc5fa810701b208ac42e885f099a27dc5d0827b10a50366004817f17ea036429b8c09102a26cc5e88361065105fe00482d903a605fa16cc8e10626018c29f853709fa13c429d82d911e200240ce87ec86270034004834f01b2018c29b84fd09e214e44d78917045625e448581f7042620da16ccba104f6094e1098820801b002406c80630a7e14dc27e84f10a7600345fa810704a60d841ae841500e2213c16c8ba1065209ec5e88213104226aa16cc5370625094e4cb8071109e27ca083c00917ea036429b89ed13ce0d841ae832917a2276a006c009001a261c0838c5706b6243c4c9410786be18dc4998992801b0d3c2e74009801200340a98106801b00240ea80d9022214e413587f103ea019c48580b7023a037a004c0d900c6019c029853704aa022c2c086350b2e16cc2f4836305b2002418b881513522f444d584af04a600340d3431784aa1662004c2d906c6036412a806700a6022c2c086350bd215fc319857700c614dc00489af102a200c4d5807312720d9418b88de80130b6406c825500ce014c04585810c6a16cc2cb806300110b6606c825500ce014c16c89230116160c312858f11b90d8e06c825500ce014c16c808b0b0218d42d9859703a60d8c38089af06d6135c24189b68b33019c004436383a6248c4c7836b09ae120c4ca42d981b2095403380530116160c312858f033a245212ac11f022e244c2d840098456002206cc0630a6e13f4278853901b20d3c1a9835706a20b641b1893f0ac216645e889ab12ea0954487459986a620ea12ac213120e065e11581f7106d041e0ce88f281b3136406c81971246019c0298599023e022c2c086350b66165c07f8106832f136406c89f2820f265c4cc810681b303640888539032e07541358255122e080c433425584aa15820cbc0d900c6019c02985b51246245c1bb837106ea16c44e489a91316022c2c086350b2e16cc2f4819706660c622dac5b511c2019c029808b0b0218d42d985970bc21c0611581068bc30364482825586ea20ea06cc0d911fe036412a89231201095606c87eb00ce014c12a88ff011509562c186250bc2095206cc7eb0ac21fac48b80d9023e239a06cc06700a6036404585810c6a165c2d981070456238206cc7eb00ce014c04588690e0a073c38080d88fd71fac47f88fd12461fac480c06700a6022c2c086350b2e16cc480810704561662083c06300ce002608380090349240626c899691ff047c2cc48fd91fa13644f948fd86ee23f409088f091fb019c053837100a6022c2c186250bc21344239819d103225d22a7c5370a7208ac2a7885e8b17022c2c5858091bb014c47e486786ea266a401c28704a51fae27d84f1059e0ddc1ea45b5823e047448045b1823e04844d940d98b0618942f085810c6a165c40c88dd01b226aa194c537069e04442138063125a27340398329173e0e244dd89cf05f61e3a2c5c6350bd11626039832884ab014c179825485b314dc1aa83510625095616782d305b20a0414387ef187e278a06cc11f00c6019c0058287020e08ac2c440638b62018c12a81d10b6a054a031c9210a6e16c406c84bd04aa219c5d088ff033a018a06cc7eb01b220542b082558b6203643f585370222109c4908429135e26c44898ba11006045c48080b704aa162c3198c1092431fac06c8921122e20541ab81531275248606c89210b3124ee06c806700a624044d880b7023a03b460549218fd6158406c88e0922714dc4d78ba11275239e26981d511c306744b447ef8a6e0cb6039832c8fd703642d8837706d21fac4d7815310cd1fae2d8837701b2166626c881481b316c429f85370a7a14e447381a3045603641888bd106de244c2cc87eb127e238448b892100ea0d8c26681c50fdd24fe1ab891706c51fae29b8bd11075166648985b101b20dbc473822b06c20d4c49f891700e614dc1b7832d0516044421383290456068c29f853d0a72219c49c8389038a16643f5493f80e614dc2d8836f065a0a2c0888427065214e44e389ed05de0e243b3491381b201cc29b85b106de0cb41458bd10222109c194832f0502019c08f80530116) (ReplayFast.packedGroup 6 0x14244cbc4b90a992656123899380da01c40e281bf097225f24c8c5d90b7d0fce29083f2931f076c623498d849a2e524c5c099012e01cc13580d89313033446a498780e601bc1d084029307004c011817a92ff111c282497d802625e6011818092eb110c22b4971872a0d22486c3a7080518360188061121a18324b6c51d0a6525a628e855b0a65259e0e58165032105b60b5816d0a09161e034858692cb05740c84815851220524aec12f046e042a4abc5150aa504ae09580a88c7318e43134951973614a24a6c3a907920a4c282445b8886116a401c04d1005251e19a8331156525062ab862e927f2aec0768aa2927b01741e9493b815e02ac55c43f987f20c6249bc04901a10c6e257831a8207047405b8102926b01c40e680a8926707440c7492f80aa302a496c04d08ce0602490c04d005905560aa85bc923311342918504922f025404984d291e30db44784915823230dc06e49138966092c0d18238921f09640f082389217110422b490788f224162ea85fc9207156c2a640d58172042a067c0d5002a033a480c4c10aa523fe2ac860291fb128430148fb877e13fc23548f787422fda479c1cd04d123c614882e6859b12ec161c2c300320b32474c047067e0a2c16248e787420f0a471c3a1078123861d088df85760f0a46ec55d086923561cf83c091a30aec237420d8a4a083225ac4c10969233614c83be919714941e744198a121062463c3a1077d230e2258449005923061d083fe917b0e9c20048b980d601a425a48b7848a153245ac2b7077d22ce3158610915f073411b8bf0915701ac1ae85d6915301b405580a8914f00540bd48a3808e020a44fc589065a0a2c1a64869809206020bfc12d015e05fa433c5090301217e2c3827d04a1018e01b82ef05aa018c030442388460e9c1ff485d89760d2a42dc3fb0b9d215e1d3841b07fd2156094810a90a700f419c8078909f029c1c8484188a2141241dc0a3029520de1b382e690430e7c1df481586060b9a405c25d01511fb609987ec90130e7c5fb4803851e0b22385c3770e151fb60ea8bb6838715bc4a781c28fd70b1c0158180837b058c0c0400f8b22003a0ddc1bd037615323f4c2710a991d8601582c68e17075426a470785060b520e1c11d016e313a0dfc1c30a9606fa380c28906060b22352c5ef070518ee23382c88c6f0a2416446358af6268c627428f851e0a3428245ed81d217b2108c5250425082610484f7042116de2db8bb104a118ce0328c388c5b01745df43cd879a0f3a312c2911781188603289188c3f01745fd46158a0e2f22309c049179918360328c508c170bf45e246078a6e2ef2030c05300c1040e0338102834f01a40d3410580ce041216bc05905ad0b5602c82d480ef019403b431b80d60c6a169c05905a50b6e02c82da8313015c0c440db80aa036a06ec05501b9035e02a80d6863301ac18c407980ca01e203dc06500f506a603481a88c07141c5dc46018c5a182a2e3c62d0b8d17ee31686008beb18942fa45d78c66240a2e0c5d70b8116be2eb85ae8bf3187c30945f78c3e18322f3c61f0bcd176630f860289cb18ec272415b8c76056a2eac63b0c0d169e2ea85f68b4718542d145658c6a1762272c62109c9056e2d3815a801f159400745ed816e015461045e98a362fca2f0c07117b1174e2838bb28ba302bc5d6432580e60c92043c06d010d11b6284846c831f016c0c7432780e60c9a195c0730655064e02d81928323016c0c8419580b606520dac071036906be03881ae836701c40d9423b8a7208ea298c5070a610f0628583c0880314dc20044038a6e100a1ffc53707fd0b9e02e82e6810701b4041408180da0202042c06d010911ae284846a88e31424238446f8a1211ba1e2c50b07890efe28583be8787142c1e145358a0e14d2299c5070a65090629c8240847b14e411e42398a7208e22e7c06f17210436037810c821701bc08545638012158a2dac05b171516ce00488cc8b37002446545998012231a2cbc0091181163e00488bc8b0b00244594583801222ba2c0c009115515fe00488a68ad70024451454f8012227a266c00911a1106625b854c882f0d0c1c84415897607021c6c55d048e0e321b1c427074e100a18ec70b0b3509f62fd85d284ef09f42a28276862b17542f641a580ca00ec03b411180520b2a087c009116d036634280d88203015402b88fa81b3043c49180d90202074c2688483125d036612980d9021e248c08880090a6e23541b1831c82230c5413240d9801222e429d853f04f6043c4918539034a2634115885b10ae044406c84c113c5069629d853f04f60694087431782ba06020d2c923062e03640d244138012230a1f9c2e107a1022e04585850c2a17e420b436b86b60d744fb431586ea1c1a087c313021e094e00488b8821f043c1298537062a2e84194819686c72e84194c00918690c7600488b51012153c46643158012230c08780091166065c02b835d023e019c0048809119a022c2c286150bf20c72129c10f0a7e13f4278853b04f6094c4ba89e30426241c62181f709822102129c53b0a7e09ec27e84f104260fcc41041a5801214e446a88b5095e08ac42b410f821e01c40e78539036a057c00489a71165043e41e8009021e230a088c5370a72214c42d853b13be104c21c8854821f069408881070a6e2e840874111834a)))) (q (q (ReplayFast.packedGroup 6 0xb14197806716de2804474834315162a341a88c0c96df00e403c4b6b97221b4a5b4c0c511aa19c25afc05d14662d5e0738a1f818a287a365c6c707be1b2a118c09d003608c25a9c05d1466027400d8123023a29fc51e82318462042a59fc4ff078525064a084da87ab14841ea4b3d898a11da539c2f505da29ca0cdc19b1667104449e4b1997de07ba53bc05d14ee2c6417a82f316dd2c665b582fd16d12be636d8a9f05e22a6a36dc2f505e62e1a0cdc19b15f20bd4177805b0db606745a746db83362be417a805b0db606745af4b03833a2c6236dc6db03362be417a805b003a2c0c34f819f166d2c0e0ce819a9603264422e4af98336017457c805b033a2d5257cc19b15f2017402d8aff833a2d5a57cc19b05f62be402e805b033a2d2a57cc6db0336007434f8a91833a2cca0cdc6db00ba00740cd8b01151e2be45468a9105ee2a1434f8afe960300745808a99153e0bac544869f14b6016c0cc8a689603016c00e82f105da299c54d8a870d3e2b3e0cc8a588c7318e44194a7780ba29d453c82f114ed066e17480a1011e066c1c8455588362e7a0cdc6db0336006c008882101a5066e36d819b0036004400e88690576034a0cdc6db033624f419d85550862027400d8011019a2b3c20d810c959f0384567805d00b6299457fc19914ad2b3e51c8a4f152e290c08c806b06b23032348c05d04c917ce12381c88aab1b6c174855505762fc45d684a28aab006c00880d289bf00f431943bb8036004428580d08733007c00882c9096e0b120cdcb0303361a445c886d305d2028404786c707b62b3c1cc8a8905d62fea1ccc05b0d222e4436986c707b62b3c5348a3700ba0a6429686290c4e17cc5c983bb0732137c1e886d50a4a2bfc2aa4acf8d222e4436986c707b6066c17480a1011e0bcc5678bc90142023c02d863b16012b3e17782f305d20284047839516f9066e3488b910da60ba4050808f00ba066c56786c707b62a3c5bd82f917c52c1617484aa959f20840cdc6910db6066c581837917221b4c02e801d0d8e0f6c5678af883371b6c050808f05d20e540cd4b038d222e443698ba70d161b5429288330d362bee3148bed17c1066e02e805b003a2d4c0cd8a8c959f2a3c0cdca210d3e066c5674af980ba016c5aa8bb916a52b3e59f82fd167928865c082fd17051b6e36d805d142e288457b82fd15f1194e46a86510836101c3294a2180ba1b6c57d8bc700ba285c5678af901da10c450fc0f90c8d1b6e36d82f5160a1b6c1748a1f13ea0bbc1798a2115e92bfe0fb869a944328844fb8ade9443016c0cd8ae6943f1b6c17a82f316062bfc2188ad115ae03e407486468db7287c36d8b910a3a156450e853105e20bb450d8bc114291b6e3488a1f14422f6417489f50db52f6660380f89443287417882ed1436288450a8bc10caa0f8c3694bc185d2014400f8011083623546038b9f0c760b145058a19141a0cbc1a18bc100d60d644fe8bd9141130262728626980f10c436dca1d05e2286a2f1c5e3130a16444d08005189d1a46214869107020ba4050808f00ba1b6c1ca8a8c8b5b16fc2d681a097f70e5454c46db8d220ba4050808f072a1b6a5fcc44708d92f6601d8c3a979b13fc27983d0953b066453546db87022e44050809f00b6299c54c83df17f21b6c23a84d515392e2e25584a9088e11ba5a0c44108a92c061ca86dd16b11a4634882f505de2f34580838105d20284047805b003a0e545ac8b7d0d3e1b760cd8b408d3f119c434469197222fec5ec83df07ae1b6c3658ba70d221b7428685250d3e2f845c585ba97b30e041748bd897f70e041748b9117b22fe61ef83d70d962fc62908ba697b30284047805d17c52f361c08bcd17b12f8e1ca8b7e97b30ba4050808f00ba0e545c04bcd85ea0e0417480a1011e2f261ca8b8696030e0417480a1011e2f241ca8b00892f2fb40f94493892e13cc2494bc987020ba4050808f00ba2f241ca8af697930e0417482ef13ea2bd45e48b9109552f2602d8ae708ce066c56f4b6d96e60bd45b64bc785d227d231dc01f002218ea4fdc19d13f527de23389f6978b143c2a845698ad20b6a5e0c09d003604325dfc4e90c512ef623182c695e30bcc17c8af09777285c1758a14932f265c0c040638506018a599c05d00b629940cf8b329773017402d82f105fa29925dbc69d030e1b5a5d9c99103d92e6e050809d00ba2e6a5d6c51d174d2eae02d8bab145203cc5644bab80b603b40738a0e974f0174364c39f07a11a6636481870d312e6e1e883a7084d2e4649e80a1013a0174213851d074e0f4245bc539116d2e2e5c98b2f898a15424eac9d50c8d27ee02d8a61033e2cc234bc697030e1afa4fbc011003a06024fac0a1011e0e524f9c11b04a127b6122823a93cf0a0c17682d293cb0dd417349e3890e25924f0c19d165d0fee1fd811293bf05a40c7442381560202190c32108452776160804908dd243e121890e8de31d1c37880c70f5d276e0a380f893ab1994063867093a3016c0c880230151273e31485ff08a9273629c82430a9927261cf89c78a4a14124e0c55d178d26fe2218454937712c46018550935f111c4d749b98a4a0f2a4dbc4bf088a12c2088c015022126ce02380869363111c1708494935f127423549ab86fa136a4d4c14704fd266e1c4843c932b2654331452b83de1704318852a9333) (ReplayFast.packedGroup 6 0x2f6620287bc974f14e45d34bc98a46113c28248959122101444a4bc78f9210143df4bc1853608e25dfcbcb047607340d74bb98e8a10143a14baf8efa10143bf4ba783c218825c8c3a1077e238c5c1c28b1703012c1634b6f818a2f8222dc299018a2bfc22d4b6d8f4e10343e44b6996ba2f825afc7c3081a1e825aec0c511c52d5e206877896a71f2c20687a896931d14206873e967b0e84444c04d00920f0a43ac889081221d2445c4cb1522300c4ab48779116102443b47ad8f5610143d6424183c209024a8c951137d2cce203840b0f7121f6203840f10f92cbe02682c8965b068c4874b0388161d6a272c1db0a32139257fc99103e526e61d389b892ff14944bf4afb818e1ba2525ca4b171d0f2e29082e107952be62888528810f01140434acf828e10e2549c1db03d92a4622284cb09612a2e12181e104b208ea53fca7f0f3610343d64a7f881e102c3cf4a77808a020a53ac365086929ce29c81e1123129be148836d064d292e0ed8bbe946b111c519c5210a09288619683650699287e05282689407091c43945fb8c2217ec4df4a0181720332360c01f0d811a9e00f86a693ff2e2c23849fb83b607c24fbc3a900590a5614a832c93eb157443849e78a42126201fc4450a2200fa4f2c9310db71b6c31f49cf875600b24d7c2b5135d272605783949317183c30cc61909b524c628a8b2e924f110c2e349259216066423c491d8a3a0f2a48dc5bb03d91be606386f8922b00b40f4890787561412481c24b0c7123a606386e6916700640c048738a0e240a438c389086921be5c986d290b72bec5c74705857e1b760bc846e8db718ac41946d3898a255a365c05512291a1e00f86868d6b22cc25a4677803e1ad2329c165039606d2328c15f0301193e28785131045191e28a8b3c8c43142c4e44587806218820b3c1670b0d09d609882748c8b02b404146078012181a23ac0670a6e01ac4938bd1124a01a448e892312361c1449884f909e211d21fdc13107f5190e2ac896c8c77086c4b446358262216a305c539131517c62c4832707420a2c1e1447588ea126433b45e1893614c2105c1e10415171e0ba84568b1b009c00a81808b0f08040c9456782ba064a16bc28305ad1596099842689af012406944d1880e103c3ce44cf899e21c425f8872899f1314260886e886710cc54d860b153d10ce36d8a2087f703041fd44018742100220bc13101a90f5e282828f0733113c01642d184d609a41218bca854b12044f2429b82ca178213ac36f07fa109a118c72102ea1cba0d4c521091d066e26780a709a1062626285530c7e171c30081f909c611e20a8c44112161314483414f85ee0ce401e83530506279c2ef89850aca17c415283d9070503e62888441139e14a201fcc090a51007e02d801f0312066c01f82f5160500fe0628a3705e228d401f893d146e031421880f9144a03c4323411d818a235203cc5bd0b72161a00fc189003e0bcc17a807900b606745ac407980f2066c00f80e5018a053c07c8b330ca604720a7c56700f104760c482f500b606745ae407985d2028404783950336007c0c482f305de0bd406282e915f22df408e805d07a6028404e8078823b016c5ac863b0db901e64718426803f062400f82ed05e201e45438af903360314174805b14ce235431d8ace80f3066c00f80c516ae159c01fc8d517221b2c1eb83db0da5007e0cd80b5031203141748151003e293407c8119023a0d4c16883591532196c6278a9517e2163450f86510af22a2414d803f0c9e01e419e8a02823b05440cd80c5003e03e43218a4d023202d4497401f82a206240cd88e915320bac1a98a89003e053c091811d1501053e05a8051185e01940358a03152a0cfc519411d85d206244748a9905d62a240a7819b018a047452082310351007e04e81f5003e066c05a815111d22a640c4835304ea027c02d8a6903ee09a4540414f803e06244748a99033602d40a88353013a023c0a7827580b629a4028826f150207dc0918c2f0c86085432241518312066c174809d011e03840718a4d04ea2a241758a990732159c0a84399818a27d41e284d684eb0ba40cd80c5003e038c52688c90b36105c13a82730732153220bc19b01c2038c526809d011e052a0d4c1a9073323541cc41a99192166c0d4854c803f066c00f841701ca039c53c4417831228b417a8b1c803f29dc2198189003e29cc53c40398232313a00fc2e90142023c1ca801f065e066c21982e9082e27fc01c8a2d016a159c52581190c6a01e200fc19b018a0ba400f80111401105e050808f082d10ce0c482ef00b610cc0ce8b48886710cc4fb89fa886701745b64257816a313a0c4c25708660622519c08f0022020a219c05d00b610cc57f4a1f803e004419d8b9f11c60b12500c8d5058910ce4fb8a9084af095c0c4805d086623a65e38567886224f226bc14713a910ce21982fd05f62de2219cb7b05f22dfa12bc18904ae017402d819d1659095e0c4819b01de287a11ac8570219062602e819b14ea2a3c02e8a3305d2039c5b483af076e2a145af839900ba22fc2cb81890a9a09d45d781a9886624f20c4c05d146602d402d8a650142027c04e801b16a6313c2c68593185a09f42b388e9147a042c1188227046a29fc53781f704ae055c0d48189099611cc26b8a9291d3017451980b5189e16342bc801f0022)) (q (ReplayFast.packedGroup 6 0x10a409f85a10ae21afc2aa85f50b3a01941d783eb146e015436646d1885204fc2d085710d7e1b3c2fa813511aa1b4437480fd04361e5a368c6e9018a03f410a87530e7a1e4c289855d0852142c1d785290d8e18a42318bed139a31143b346cf885204fc2d085f50ae204d42ae843d075e0ba418386bf0d8d1b3651b8a8f152a04641ac85d68d8f0f9454f45558aba04d421c855508791b1643e80cc8d87058c43446b3806201da34fc04b0199028608c80e9014112461f6810c88bf0ba41a08369009610a436186bd00aa046409e859d0d661a7c1448bc317460b1c4ef846308be134c24846b386820da435984d3147e22ac522469f80960ba436286c705ea118c36682c700561a7a362c6c5033a247c59346c385d21b0c1448bbd161d1af635e8a4101d22c32366ca41033e2c92363cb2905ea290a362ca3d033e2c8a361ca23161a0bd458546c18d0a0c4a35fc03100c11af607a80eb144502765208b0d00620464074809d02791ae604880a507211ace1b28c148d530c441ff469d8aba10f234dc10b0bf300542fc422f83be08ba098c131021517e601482c68b6f05940e5818e89930e7c1e744b3851630ca23bc05500ae07f2007c1fd06320154007445783a6065220ec41d14ea0ffa1fac3f509ba2eca1facbe30a510cce28884cb0aa10c660fc81fd0246313a18ac50309ee0f3a13bcb95049609e2130cb8d077d05060a0826104ed08a62fb864082b30eac1e8403f8982143c2228833172a1b6c314862f024e183c2fb8557117226dc259847708f2302c1ad8059050e061c2648159062a00fc1fa83330631056611481590b6e16f204fc4430bb217e404f84568d1b1304568827a8d17262c25845a98b523012343c5590a611a0e0b481928d03121c40a467181d22c5232ac57300c114ae0ee852a826f147435740f996de0f0a050c137013b1a0c03040518caa027428e80510d82202420686c4813b19542908051003e027435f8809081a1b0a04ec4f50a42195433883bf003e027402880a1081a1aca050c299003e0aec07c86bc813b1494050809d127a235421380c5118e0a6415b868103b62c6457c468181f21a72338c0a1013a1a3c49e8427118e0a6434382b701f21a3232ac051081619c221fc5ff0c1e242c04fcc4302e2068c0e0405180a2028404f84d280a301445b54209888218f431f85ff0c022492028c6a9087e1b3c36a85110a52189c5c9862f0bee18a43078bed003e1ae402d89310da6049c125868100a2093434d8209042a1a2c32a8c45181e031c062817102ea1b1c36682b70972124e59f846e80a3014436884c50a2226dc22284b306b62f0423c443f80ba016c36a89e70a1e007c35c805b00ba124c24e86cd087e2e7436884c1033e06645364b33856e231a42cc48b10b1054628a81508f5b2ccc3d6470589761c12468c4b711a131a625c8c688a67147c2ac853293b314dc4ec82ab18df2f4406c4c2f80aa30ba42fc11b10bd178e02a85e28bc3146c2f04b1d85f200dc0304aed80960b1253ccaed14f2039458e4c6d84b209ea1a5c06d00e60d2a483c3d118b60f3a35dcc55120d195e46585030419030e27a84f70185193622482b108d50f8632b83df07c2193232bc65707c61aea635c52507a10e961d083a5022531a6225817708d930e62928c38917b106c45e4c6785620e8c1e14c6580de01c45e54a4d80e6293256bc53715ad2c4604480d895af31544e3c3a7138d2b461258b94914f009c4534a4d851600b2195c32b08920a2c23740ef81de2b5c50e80e915a103be5268a3701de2c42526c0e301ca2932631c1cd0369188e3f780d887ef172c31183f7045d31865cd893c98bf2f141068c5d83a2064262dc37305cd2bbe6198402913f227c5774b318a4631542824a6180660182529ca6114a606745984c5782660f4a483c525120d31560f181e5005921660e98190907f2164126883e94c3067c0cc8a6098a714941d581e50a092f16292820e913f2c7c0728a8090fb02ec05e85048db71b6c5e2480b84b6202a43bc87d10ed0c7e1a4889f063e16a21d9c3b312a1314658081ec84d3024c0488268989b110c25847fd86e21ff230cc5ff0c312fce28283d1129a11f441b438b8a3615645f9438587160e1405442ad855a0efa5d9cbb308ad312e2908505073311341cc4c47855a0f0a2fdc5fb18852f060ab8078841707845e0820a8ffb01cc3fe445b9042116c46a4c43888612ca620c175188114ce10c853298832a4c4c88974987f111428c84bf1877061c23c484d909a0f3a61cc3a90a0930de1888299068923ce5e588f3047530d626085170aa130ce1b783268353111c0d44c2b85c20c3a613c215041906a617081a89847130426d4c21802e00ac162497f8a1225fa0c4c517031125c60368073011a026c4b8464b803e192a417c1e904710dfe1bf8381105d307611d823d00e207a260cc06f00e208f20f4c1e703d200b2510ca210695305614583268a57143c2954c1189822f124abc5090a72079c2258504928325045f44913888a132c4898956981b126c29a43ef898218a4313860f172612d41f78bc49817131426d49af896e26ba604c171188d301e0b1817a8f8f1f1c20587b287af14e401681e707ad300e3e3840d0f492fee15d83be97e30a2c195491d873e24725f7c2bb10412f8e5ce862909c613a25d9c4e11765) (q (ReplayFast.packedGroup 6 0x2afa059c0ff01860564000ca7514be00a42ca82e70002123455c40019546049455e800102462ac426c870b1581000601489fd127e2a8c0598c4f000216441ab857315822c7455989a5157d0496551812506aa27f4000c0290b2a0b9c1748aa3016624fc627892f0b22000432a4595954602cc1a7837306da2af455b812500d61654497448d860a2afa06fc0b3004e037c0fa819289131224246850482cb236446b898f157a2aec5608165155a01a41ab8a890d022acc4fe8053154624fc0928bfd16392a2656082df13fa0bf42674a75940a2aaa16ac03705060d84176847305aa17942ba893f00c1178e2f182d294bf121c55f40dd93fa03740ce8aaa948b05b40da4a43890e064206ec0dd0b2b24fc4fe42db86c22b0206ec0a313fa03744b289e081bb2a8c55f84831582121c55a836101ba27f4051818f02ba278206ecab508e604540fa80dd0b2a179416d8007001630ba520c125154528fe5528227021528f603489a092430a3c4904a3389b22ae2515c2f11575288e1018aae940b06744fe49e1833e2aa24e4c4d9158126d624e84b91715269618182a4932b03541e042f3932a2a241798b7c932b0bac1778a98931f0f1c1e48168907f20fc435498b971e212a07ac0ed01e603d456248b9848a22e24b8cc5504191b7e36f8729018e1c824a3c94715e925764ae8afd066e2ae24aec33906622ada18bc509062d19c602385090a160a2c3384925816a27ba48bc2250419244649785e300160b4a45cc23f025e08e20a1c143086d1d2637987b1018e1d2201dc03b140922be4f08a4e8df31be43a748ab817e042a434c39f1465209e25b82bb06951fae15b88208fcf14243b9c4b913811db625b8971056a0d2a3b4c1e118c91d86038806f03c208fa37fc07100de1bfa38cc07100de091411e46ff848608f22d6c5ad03e103ee06480fa8dbb0aec59f88d08dab1db42058768875b00a41d68131880604c41ff46cf8f121b4c3c146cd8f6a102c3e446b388161eba2d3c2450b4e06b441745a7805a042460e459d89720b0436e43b5889605dc4684257919e27a417989d2816b169c06280b501f5036e16f83d0816b02d406d850909ce141c27686b307a102d636685a7076a038428388cf122200cc05a40db8d76233c01985a70d9a141c36783b501c2244405ac0b500c215bc4a7825701b626d40fa826f043d0ed61da86cd09ce13b417483d1079e0dcc2ce88cf05fa27244f446cf8a12141c25589a48b3b14242838b04876b1b342d381470a12142c1da88630b4e1b340a386cf076a1b541fa83b50b391b56284850b02ea218a368c513131d1b3e36685a7028e142c1da88268d9b1dcc2d346c78a12141c25246bd860a12aa35dc5090a0e12aa359c2e10949169e2d380f301ce22922d3c5a70a0e142c1da87188b4f142c2d383b50dfd169e1f285090a160ed438a4365867a02b41b283908b4b169c2d24671867e0b2a2bbc30d061e15dc2d1c3431145095e09182568b3f142428586368b3b141c28587b48afb1ed4063874c8aef02b4187457185ca0f4a2afc5230425155628c8c3a88e317542dd445f8806105c1ff4439835a08fa1f5c0170ec10f960ba83f484ff12e42f94237897211b211ac6bb005908b61168a9d14b908b60ce819f1671081629f853d03822c420e7c15d10d106961cf8c6a82ab14dc2a6413f873e232a09dc8d5026b012c1df411b849a077c116408986ee158203bc4b708e101d60e781b480770674561400391aa000c09a87e701c210a42858089138212e401d861300e900ee01d80770aee15f42af85a30276045408d811702321af405c80d5044e055409f80f5163608dc58f413f945e257451540898112000c09a855d087a04fc0d280750e4a067c1838a38834b235400180e10096040a09fc8d5000603840258429023204ec2cf8579034a01d4081c8a70199022646a80030a16022409a88d5000603842ae8439087a012c2148b9f07da0ff435e8117027603342cf80b318360412044c2e90aba04d421c843d085202242a5834104f60f940998075034a15f42d1813b022e1af405c823480eb01d407a86708113038402589cd082e033435e81170276167c2bc81a500be229c03aca5b01d6289a001c0750aaa000c06c807b982e0222001c0030a1615744e0813511aa10a409f859f0af2155421c89cd082e0ef4201807a80cb009c0664039960207c2001c00300ca1b3c214813f0b3e15e409a855d11aa10f421c854b068209fc13d803904b2096c1f281a506820da41c882270a7a306c1de850b040a22bc22f8103162a289c17a8b1287cb012c23487ea840b15e403a81bf122e01dc39887350062130452f4113804a0b1a01cc55d0872152c21e827b04fe0ef41a0836900720e4203dc07b013b10243954039812604cc135820507a1000e0018429027e167c2bc86b2800726542ae813511aa10e421e86cf05120da45e18429027e167c2bc85a113460ef42858003016602ec01c857f17e628e2001c09d0232000a04ec28900ba012c0168369178615fc0b181a5144d000e627800300ed01963678429027e16842fa89a30ae204d42ae88d5087a10e41b483bd0096142c1d786bf00ca01741448bc31746108420d83e5146e046462780b3016e027403783d702250196214813f0b4215c435f86cf0bea0ebc368845300ca149c25586c680cb) (ReplayFast.packedGroup 6 0x1eda38ec4090f5115f601080cc83af1edc20387c081d703ac50340b383ae151429f8549048e09142be80b311aa03143b287870e3a1e220ffcc5b1799075e123873a8167208446a8495073e147447f8643175a2724059830305120f3c62d84210936121c23e882d0b2221f40ff80cd0ad203dc0f5843d004605b40eb83848afb0c84123857c92e3026424a88d51042069407b828918aa25c2380c04d08ce1c02455c76511561e224b8c525183e25c2455c24d0ea120b61cf886908fa195219ac33506a218ca414c39f174a0efa376c6ed080e1baa3bfc7bf080e1ed237bc743080e1d022bec77d0a57101c3bd44358afa1bda190c545048a0c8420d8857086a29bc1e94321848e1e2419082470f0e091c1ff8247048a1d945ae877f048e14ac1ef8b5710121dda295c2470a561cea3bfc2470efd20961d383ce86430c8428e845b874e106c1e74321848a0c842a28a7f0a3a0e9c41088d50c0626944e4845f0b220db41708814864314742a283210a61109620587448643091c12289cd0a9214fc2a289d109360e9c28e83ad06420f3421288ab121a0c4421a845b0e9620b4412882910560e0426084430d1522ae45589a088b71e143c0817508b60ffa1e6c3a7079927464e68321075a14741d382e707a11f2e3db840b0f9527362a2843510120ffe3bd840b0efd0f361e683fe886b0eb442b841b086a0e241e649c98a3a0f424e3c8a3037d0f361d383cc89ef13dc1e849a58fd60e9c28e882111aa180c158845f09360f3462d83d083ff07fc131410b8d72042a21dc8bd0836215421d49a18c5a0f424c8c855086d263e1268be492db0324065802c8273045c09c44cb8a2a132a434c50b10d10eb619183ac90e31574567431d84320c720a0c215028115862ac8870892b0e7c09d437589e213e40cd849506ea14dc5e8856101b1168e05685a292cb091c636493f8a6e271a49dc1e3179124be05588a291b30e7c1ff810c867f01245f342f3808e0a2c19f82c68317062c17982f505e20bb4543418b8316236417d82f7151923665bc82fd1509062e0c58b7a91af12dc1c482b5068907460e88194916b0a24612489b88a6129225ec4bd0db5226606582b90785225e31a83d0831b06340b7487b8a2a21be26282091261218615483be90bf111c468483b897622da2aac4410aa917b61cf85ed077d062e0c58b7e8ba7127c2e948058982131444b4707913212fc44d46558a420f42265c445099611e2114c441126208a43234619898218644df464580d230a230bc3a10836215c14583cc8bdb2e9421a459582ea2bfc2e3459390de17f22c8c39f11aa0efc02582c70ae70a241e8420d84b207841064569843225b228fc0c70ef507760ee8c5088af120c22b44f5856a01da042c35d01091236049883a88ff15744e644598982310a1fcc24d10c10d6e1ad83f887fb02f44fb40fb85ba14941cf850b05720c0c62a84cd01f62f140b4802c871b010c322437781560d5e0218082867b139c278838c864b0c940cf819914910c96523819d16550c7628f85348637264422c42db87520b8c1e842d580be29ea149c29b0abd09f6207887a84eb00a400c80cc840f150c2a5827884030e241a641cb94f2072c56580f31459072e07680e71421062e17982f9151d022604482aa82cb12e4237412b89ea22d2082c11b1296069c18e810481bf067c17f40dd815a020206bc50b0a9901460288c6081870d5409385d68183075409540bf867e2fc2047c0b902190216142831a80cf12ec1a64005867a0212000c00114ea27f44f0815d017e024c0c88abf13c6120c16d8ab4800300045028aab144627f430b89e0800300044fe819f033a0014554815d1555001605f809313fa06740c78aaa80032ac45028aab011e019c5528069155a00140fa8aa3024602fc4fe800101ba030c49d8aa701d2035c2c9827d0181030e55f80df12cd023e0fa8aa3024602fc04989fd00a626844c289a30186023c559819f157e2aa44f18965156a11cc07f40c3954602fc4fe80530002037449d8aa70bda28fc42f408f93fa02fc047808d0002236446b8aaf0402081c4f0815d124102fe53a80c303a62b0451980c303a62b044fe8165033e2aa455f8aaf060a0c1c55a8abb15660b5405f4165957e236446b8165156a121c41b82930316159c61c8167155d062e4f089fc82cb27f40b280c303a62b040cf8aa9017e2aba0b2c0c303a62b040c589fd033e2aa44968ab305aa2aea061c05b13fa014c06e80c31572201455b806b02ca2ad41ac8287033e2aa45578965123e11cc5588aa3024615a20b2c0c31572016c06e83670152009455f8487060a20da061cabf0186037e24189c88187030c55a80dd09b2037c4e840c3890e030c24380dd06ea2742092c391071a0e52060c0c1021503fe1a982eb0e0d037e5608371156e0ddc55e8a2b050e01ac02c834f1482304a061c1651485030611389f2817f0d8405f8aad00d229d455d82f5123e2ac4551893f0246244205fc96714e902ce14489a480030374010801b0052000455a80b3154a02fc1a7836106be0d641a98ac1157a2adc55c83fd064a09d41c281d314e902fe53a80c301662a9406080bf11b2235c29080fe8187030c55181d11562048c0e58aad00d2037a061c0b3154a030401480150036008401388d911ae063c0c880c3166103fe28280c388fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1e72224c4470891050e21081428c970e8c62345a78a7e14f40e445918a72196222fc51d0b210e961d2899486df1c642d343279832192a06ac45f064e029406a836e8d370a7c14e8712877b029434d428f8a0a0a3c1de8aec89330b8c24c47a58f7a10243d2441d918e23dc1d0841d11620aa4193488d8aba22321e5c3a708360f2a3e2c55d028e266a3d8c7b108161f1247cc4050f3d1e463c887b08fe31d04207873e8f671ecc20787a4835306a447c81d30fe125c62ae88c290c30f04430866692db055c2578644926b24d43d749579236292c5a447b78a420b8436447a98f6e103c3d4494b8ef6103c3bc493d96061d5a49ac40f0f41248631a83d292371d54206875a922b1d5c207875491f314844d846b38d661f0a461c41b0bd91fb63f681c08d2b088408740ab815607120fdc8210c2e07ea25acc11096a104434a48b188be238a06bc4bb01ad19ee2238521073e125441082b10cf522a621085ec8cc3142c33048a58cce2352437c7bb08121e8238ac3e307b61c52436c96703811096212874090a30eac40546d785621b5a1f8c85714de0fc235fc1370d7d1aa654884110d51213e42b841d064d211623082349073024c45143938126029c1c947e984da1fa236bc44705821b5a417c0930105202e29289068fdb29dc0e247a387ae1882224c44903fd1e4620787a28f1f05b40e0436f88020dbc22f478b8276033234dc8e70d36100222fc3a108bd1d9e0488095084d0a4e0f082590526243a386c50b0a6e0e842824707827600b236bc50b026e1972226c44f09fe113435fc66707811ade0e084b103891ab620487aa8d57125416388208d2b0c44460418983121a5405443f1883626e2117c4070f7507ee355878e81a30344402886c83bf076c604410597da2dbc46a40b78f2e1d9c3a98799049a077c28986ad0c7218a431385cb1726170c08d894b03f607e409080b702ae18e4117851312020fc408246b18aba26a204fc4c1013d007600e878c8d5b14a4419851310890fe641c83f910a119861cf86608d5710243c546a38f2210343c546998126213a0a5c095014a052a34bcb9111811a560a4843c8023004451143c380220f0a11ac01104691a4600889fc8d1f00444e7467b8022255a33bc011139919d60088970867f004419f4667802225b2332c0110e0d03ee00880fa87fb00441fe439980220e62330c0111895197e00889208183004406045a78022169a32ec0111661196e00888c28cb3004448a426180220982325c011105d19260088a4c89df004456b44e58022202a1c2c01107090f5e0088c5483d300440f443bb802230721c5c01107ad0e1e0088934842f0044454417f802205fa0e5c0110fd902a600880a8831300441c3402d802200b209bc011171903a6150870c81a3103c3c5405b82e225d2028c1750882076c272891a803f12ec501401d880e1e3a00dc4a908d90046028805b127a106c00f8bad01d206241dd81cb002204dc02d863b00362eb406880510c86085c00e855b071623f434c868f0dae031c0ba8a0d158e03b457041898776016c028893d082204dc32182170ab611cc0c381890d4623f428a886f176d0eee0e58011026e016c31d801b175a03444ea86ac8397016c028893d082204dc32182170c76156c32586490cbe0e2c47e85170cb621bc32c4189803e04dc02d82170d2d007609b805b0ab60072074c6ab0ced038e0cc88b080bb061c0c4401d8022007434a817a80b701443308667026e072c10a855d0d22017402d86950cca270427784e709d614241dd8213049609bc192822d094a038c32e8b970cbd038e02d80e311f2067445240e381d2038c4504665897219ec33a83e50cc91a5609b82470d22004400e8867132d199e33381cb03ea1a54208822110e204da34ac1cb03ea04dc11089db018a19ec62c86290c4e2fb45c986b117c21a52358cc3517c21d2a25eca3703ee2a020e5c6b10d6e072c49e865f0822279425e865a8d6f1ac432e81cb8022072c00d80cd0d6304dc357c14701f91ab602d8bab15d11aae20386b681eb28a40cc8a2681d703ac07a44bd80ba24f45e68411097903d607a8a2501ce282a318c1db0c6117a625d81c88387070c35f41378d6217a402e893d179a10445cd8a2d026d1a9e0cf8a688bd31a9c02e893d179a104451686af11fe15642f484a10d5a21ec3554a2d897a279435644bd80ba016c25e89e694570e842e748fb882e2dda261c4a1056e14c42a188fa86f7130c1bd84da86630cc426d49578a1214e44ab89149447142c43e83bd067d284e225815d08d9244632981be8bc70b2416284b717f1001e48880070bc52846122823887872e341e14a058506267211acc390469267602c8361133927f64b683c2939f0fcc1d489ce93ef0adc0c0408981120362258c0450301069e0ab81a6872b0244052839486630cc425849f3848608e20ffc1ff176923ce28e84a4900b103c3c647b58f6a103c3d3470784c607a44794417900a1c1a1fdc3fb082e0f020eec17503b9278e5fd84ff11a10c862208594816702cc1908247175d27861cf83bf034a04fc4e8c28918b527361cf88d5034a25b414483be8227004c08949c988121e7a318c1ef0b8218c462c49a585f60bb450b49a18842232a416ca1301da2b32075c0f501e203aa32bc06d037d099e13386568ecb259c0df46f98df2) (ReplayFast.packedGroup 6 0x5ac293801b034a0e9453788b08037050410a853903c22a2c00d8a2b12fd007653f808d007605ac1f8801d01a105ae10a86ae82cb14e40f0824304b2082c279862081bf0b041588523088e0f5c3868bf116221b5c0b58182807702341fe84470a1200ec25c8247038207240b289931146011c49785a301be0ac40c6c3d70a461c3434e8767027d037e61082c5093a0a34539403b80761a8c2968c0316a618bc260855713560d5a01dc0df007620820aac7a711cd00ee04683fd02aa157406f82931366063429f803a831b0234223816b030606320aac08d07fa0a4c06f815502d620840468447030614f40c6c6d7130e02720aac44708de0ac4160818d04da09cc0aa418d8aba14242a6871f06562c420aac2150aba09ec29f87a30042262206fca7f011a037c2a5827f019e05520c1c1e3031905ae0c1829b036605ac2af40df8aba02341fe8447052611bc5ea80df0be10bfe25c824703820ddc17f84f3095208da1fec08d13c2195a1d2c39f0a4a21321c8c21506fb23541cf82751015081e12c8c628037090c12c820b040e13cc00d4377895227fc634849c85ff12e4121825903c221b4109427f842a1ac20aac6df143a067c570410b851a15ca06fc8bd021610ea046c08d04fe0c8c06f855d0a121ca412384b902aa1ab213fc0df0646142420784d10a6e1dcc39342778aba149c34684c101f3051c110827681bf29fc046c08d1236144c06f82b7118e0234294862917da2d2404e816509fe03e2135c92f06ee124a06fc08d1236037c046826b04fe1e7a135c5130a5218a45f68391011a2da41da40df8a5a18bc2f3826b09720c8c123852713fe07042db8299011a0e3c06f86a307020bfc0cf819d1669037e06f852d0c4e2e4c314860f04d612e419182470382068c046887f0e5612d45a940df811a246c04686a30a4e09ac1c884b913fe14b4314862f0bce2fb414c8a9306fa037a1c8c08d169109ae046826a84ff0f7c351426b87fa1cb2046c7eb0646118c438888d06d20e44056827f0646118c446887106d20e4404687a90cf60c8c2318871082222341b4839111aa1ae404680930c9e032c064865b028e15741d2826b04f6152c3c8840308dd193e3a5864f0a52189c5c98c110fc91ea61918463111a21c41b483910126149c25481950459118e1918527044214243d787a90f22231c471846308fe1e9a3d7cb3b033e29ea3d4c9a912e20c8a3d3c27501a91e4647c87128e57272443c442b8856136a2f9c71317c226a21abc3fd100106d60e08357012606d224ec5f3107206d20d4c49d035230aa38fc55d02a91c462ae884e8caf1e443d4803f0f650e3623e8bcc870b01c432b4025804600942284217870a0e3410b843c8b9f173c1e7470f939e2a0a2fcc163108110363df84090f4d0e5e470839687fb103439343bd962e03b452e438d870a0d22098c3bd0bf204c214ac377071a10f204ac3fd079d010e510804301ba02041a28095052917c626886ac84fb21d4203827c8473136c1bc87ae835f1ca4203872a825f028c0d78239025e2f2a074c70f01d21c42259c323033620fc25143bd97e212cc1de85f08e371c6c262871e91f7029c50f44d58126025426a44a3894623ea1e6c41b0799282e52281be937312ac26641b1937206c2501c1190afd0f6e5e883d0803b0f6c00e49fd8a422f3c1e849e585122f0a4edc1870de50bbe5788af505de2bda4aecbbb1435251e4ae894715e508166318204833328340cc8a0e93ab00a416449cf947207dc53549cd94ca0bb453149b99372299c17d8b4c93730bf417b8a62915f24cc13d46a78d4e06640ce8a5a8d4f1a9c59b427980960b220d8ca69169e0be45ac407b94d22d3c1778b54806707540d84031806600c4000403b80f609e2001c8af000600ea4d7c5990b1e0bac2cb4995897e30c248cc0a7189122e662e820e90cb149422d401d8dd60f8c00e43c38cb61e8a1cbc3970db90ed620684090f710e5e41382bb096e319c510804507860ed40408095015a0cb41cb46ad8d5a1e6a04ec09d0e4d1de64dc87788f5f17fc30789bf186e3132117c22f0f5d100e1d084010516100a431c1e1075a0f5a1ccc91907321972191c3230ea10f5620d8857074e0f52415c8270dba234406480cb0cb51b4e12686d28f3b01c403681c486470c8c3c2466986461f3428985290c522fb43ce46178dba0aec1da8179078517de038806d038d0c8e1918722877320241d9c61710410c8e4ca83b317de0ffc28985290c5e189c2fb855717260ee43bd8669080e1e24223877d12021c1442b824b11560c8c1b743b9935e22e21d9c995097602cc28985290c5e20ac3c0895110c60ecc1dc885b0e75218e4328862932b26544a543d594de0f524cac8d5018a26524dcc4090ef926c629384a893531cfc204874283cf091463281e70ccd266e26089aa90cb027c4324997848a079a4cac5130a5218a45f68be10e7522e661f878283cf079c0d68bcb1172023a200c3a115de1002415c5130a5218a45f685ff1042235414c80c5137e2f8441546ef8dde0f7c37448f98a26041429448e9835a0c9a3cec74b0eab05d45494709888e21a2130c2b104c1041608286288a3f23a428f87088d9f05d43ef466987fe10a43bd86690cd61ddc3c486cf080e0dec608824f01151c6657d873c891b123410b47138eaa10243ac465991f2)) (q (ReplayFast.packedGroup 6 0x2961ff8a7f014a1b343d68537003e0b12052ca7f096e1f2c042893d017e1eb43e380c1084a1b4441981710c5211bc30784ff088e02943d840c18f5a29fc3e58085127a030412686d504960abc15f836f05890306042893d0f96145c05f89010f8d02fe042893d0c7e18ac62c40a58d520cca042c0750d9a029403a86cd017e021435940bf94fe1eb4284876d088e0b143828863127d02963e587b1007e1f1a042c3e5084901d616287ad0a6e29fc00f83fe80ab1c643c6400d899a14dc29c832f09720034329805502ee119c0db8c6300ea21741a6831117a20de42b189630b1e1b042a7819706c200f412a863280ab003434284750a7e13f427c84f109f612e414082b5055e1b040e485390ca6161402b80710a6e0cbc05f807f06860364209859906a213640cb82a50396165c2d9828706b604842c5400d8a7e105429f84b9038a119c29b832f00aa003449c8ba101b2163c3608107082616cc40b8153050a0d6c15585850bd612bc0d3400d80aa01fc25c846706960d14194800d0a6e2f444b183110d82041c2cc85630b0a065c1a9815706e20304129822b023e01e202ac8110972015403f8085014a14dc233834517a20c44194800d12c61b0408382530b32158c2c2822b06a62f02006c00d032d02962338345014a0ca415540a58a6e07543fe40859272036436081070b02104c40b8117032e054c257835d079a161202ac4b908ce1a1423a8537065e029408a81010052188c1968133068a205c2c781070afe16cc2098197010a01545fa858a820312e4233834b02ee0a9c1898265022a028c27c84fb12720a5c06c8413020e0b3c5218133102e0dac4ec810112da1612132c467068a0a4413243138a7e12e40e2429b82d609144f6829b07750b662528b7485031424237853d0a09019600b806483a72214498888680b320340ba87e28067043c14080190a7200a4015805905b2066c1ba8033090203642cb864903a50b6602c8585032e015c140853900560b6406c841304c6318c137835d020e16040ab84af1406191216cc019005200ac18886490ac6074e2c782ed0b35016614080190a6e00a40158933031e094c06c80a3014e074c1888bd10c922ffc2c481970ac626bc2c78313065e01641b08365023e137c2a742818a7e14dc29d8539050200a401584cd05b2248c0c984571266063c243810708e6065c12980a30b2e01a426c83f917fe16644ce88af06262e842d842d98a7200a4015858508f600cc03a883d04a6041c5ff831304560b6441a447b89f213c40cb8499099d11c628d8c0c88c70e7c28e88210562241a153c17902ee00b2141c2eb0af6176c4c2828301fe0a9c239889a88a71b3c3fa444f878e18b2195c32b1261110e13180d8887730fc2388be08857110423d43c987920f1c0b1441d81e60674077c0ed159103ae07580ee881f276c371440b913e20b407980e7145d10162db81be880700544ea412f825e04345df43fd83ca2f7203bc2bb00ed051636e814487c31be42628748879b015c1e643d7894a13320c1c1ad03050f360ab8644876b091c055c0ab0fd90ea629b801e872314941c8426184c21afa1b1c8c7011a00ea04bc3a1012d099e1d489e0812f14dc2858b3d180d01ce15782bf07ad01be299809b0132025c039806f0ad214ec2a283630ed2099a162c2c50e590ea61cf893b0ced0e960ba87e0874705d437d439183ca083a177c2ef12b90dde13a864a86af07140e4815f040d0cc62c98b40865730f45a042ff876a1962162c40b0e510ab61d4802c8537140c09d4239898208e209bc13710c10a3601588b284d705f409841a9875a106c4fa83cc813f027c19141a78b72069a04fc3e50e9e20cc146826b048e18bc0d484bb013d0a361f2874a84d720cc31485ff08a608c44ba873084171d6c202875883bf144c0ef8164835306a40b2817107e906a63a7816502e220cc31485ff08ba0a645f683f504d61fc20b2c16500362d7c0d4801b02ca082c146886510dd0a3646a80c502ca006c145c6310eb909fe3188848836b06d40e442778532231a136c4c50aa909ae1e288c7018a17ca074c69b01d106ce01488508307113c0c1416b87460ab2095c12b098503ee07d81a4826304c40b2c3e5041504c6098816482ab13042158c10826305ac105801b0aba09b40d9826b02620f944374131874210743d3813102a906ce10581b3003606a41f282471066189c5c986290c1e21bc3e68277165a12d2136c55d0366091c0a38871082218e4125827a84d70f9449a420b8e9e082c419862f0aae18a42ff874b088626fc39f860f04b31304198420b80361d1a0d9c01b01be1cba0d4c01b126a06361f287f082d705ac1f28b4882d7006c5af416580361f4206fc3e50e4102362848537130e0e84463893b0dad006e0a2801b01be111c0468ba7003a1de20a2c0df0fd60ff2084c109080505061cf869081bf023453f83f10be1035626287da8037006c3f5801b0352195a01dc39f0562202a00ec8b111c6231c14580d4803700740468527003612e412381c103920bfc5fc807104d6111c4da859d0562228c2d1818c8037007401d808d003605041f08145073e0df406f83be828b14e40f081650e120e420a0c01b011a00740a088d5092a20841be80cd0042037a0a0c55d04860964545827b028a28ac1e0813b1401006e046801d0282) (q (ReplayFast.packedGroup 6 0x70a058c187122902a62b5801e81072fac4b4855b0436033c139807b0ad6141c0dd407b833216d40c98195050e105400b882e80f325a410d80cf04de2fac379875f0fae1dc4126840a80cf009c2c68193033101164b4821b019e00f4015855b11fa14742838243008a020c03382dd05be01ec13786ff05d602c4054810d00f22092054c6ff023e02a4072c14900e902c60968129062a08ea03dc9690436033c07586f280cf2fac4b4807b0486156c301851d0a0e039c08f806704ba03bc0cc406784861474033408392d2156c47e817d0436033c0414079883601d2022cbeb12d201ec10d80cf007a156c01588fd01ca01e4058819904861474022806787a2140c490823a808b090c29c855b0c0623f428e8beb0a0e0c0c182827b008a140c1d383c7020208ea022c28d02e2058c2fc818103b201140f880670b7e29bc2ec89471216220421d8846816300ac2ad8603007a25a410d80cf01ca2fac03d82430a721474283826f04ba096c4c9819901de0c1416f84e5037602c2077c53907a20f4c28183a70c6a2f4c168892d03720c241b4842f0ac9039e44b83d281cb25a42ad88fd02fa020e5f5819900f716d40b381d113e501e64b4821b0dc2089c0678beb00f21d2c0cd84bf160e2bac0c38185103a208c40f83d90a2a21ec10487450aa61044093856104a2206c2e682a1185a16f42fd40798b6a059c0e88a10807b156c01588fd05d225a410d8beb018a00f41e28749014e1bc40c3800708821b7c059807b044e1be41f0805d02a209b443d8197049e05cc30486010c1e186c26d83550dea10fc621825909761a2403c407b92d2086c5f580a70e721be4126805c807b156c01588fd12d2086c5f58299023a1d2405386f107c2065a015c9690436156c5f585070a3a14c401580c5010600f407283c50e92015405381870b0a06c403d8367106e15b437a8125097e13545b08a6d05f62d42072c467094d029e3718757018e1cda01ec9690436147406280a70e922fac04180e50dc6061c2ad851d0a62020c2c2803d016603ba01ec9690436031401e40a7873e0f141e889d1079d020e062896904362fac2da81930ace065400b809301020a1c01ec8d50dbd00ae28e896904362fac01e85b50326159c0ca80170056019404980a705ce0f4446a83a701020a1c0d740818102020c0598414807b156c28e853101ce00f40a6814f04ea0f44022896904361474189856b0ab614c42838503073e07e40ff8273048e037417780eb0dd107fe4b4821b0a3a0c4c2b58872829f25a410d851d062606620a6cbeb12d2086c28e83130ad6156c29885070332053c13a814d12d214745f5821b062607fa0a6c9690436141c0a683d284eb119425341ff81d6103a0a6c2730299053e1898199000215ac1e88503073e07e420780f5033a285450b8a1d029e286a0fcc467100500f628e8969043600f413a80cf18b61322077c999094d00f62b580ef01ce015c2ad896917d6141c0fc80eb04de102c0cc819d143a281c0fb8123007a01140dd8422807b23c450c8a15000200f419b81ff0ada20dc1a38a1b05ee210a0ffc56b0c660cd41a78a1b015e04920fcc0e717d625a410d840e81df156c28e853112d2086c40a809b06e603bc1e7839f0e020662077c06500960252073c51d12d2086c28380e70b0a07e45d1828901de07fc34f40ef92d2086c5078ae915ce0bf407741f992d2086c28e8313141e2ba457282f501df03bc37440e78a3a25a410d80e700f61ba40fc83138d92033a073c0e70dd20c4c62d81f90992033a189c27503f3283c0778ae881cf06c441b827515c6283c17d8ae881cb039c3534007830e076c28c844102ea171c2fe86050b8617542d785c103f207f423c842b034227ec09184c701ca001a175c027002a2f6c2c841ff83fe21f2169c969043609bc353858d126e03aa162c82106061b2215fc58d126d01ee03d89cd05f60bd45a540338066188a084c075118e0a641d088e3130e14dc28588f705520adc1558c0302ca04245af833f0a1a2542021c377008503d605780ea81cf066420e80e701e906660cc819f033a2b62157cad3033a28220e9c7d5055e2d042fe8b9303a610241958892855f220c20488908523052c148410b88d614246298525021600b2052c2bb072e278c02480a4835706ac41942ab87422fdc00e40a5814a0f12153c537125231ba14ec6f1053a0a7c3cd41a78a36069a095c12b08c50a960b880c50dba006a14bc9e300350a46094848c850f159c202406f843201ba056c50b138100160568004850b209c30b428185220db43f7862484cf066c251403b856e00ea0c4c55d031109961d3871084ab14ec13342538b1a043211ec441098a18f431f86410bfe18042ab8b410c8e0bac26d403982ea00e2115c17516021d520eac2251171072e28f873a836f234400d41ab8c4e2e4c317855702a9069e285849b08e2111c2988bd70a76156c16082b10cba087205fc4a1017d065e2aa89051681040e024810282af142451a415387461bf2090c16b0e0d047e12181ab04b608f208bc4c1128104563fb87f504620fd43ef41079476067459041018252173a060c4f5003602fc3f587b4817f147426188ff00e9002e17a80610ade17744a782d30016313a05ec3031041029606780cd017a0efa042c8ef11da153203ac085014a1acc04f80750d99) (ReplayFast.packedGroup 6 0x163432f8140804304fc0d28373002a00e400f8525073e142c40483f305ba17e429d85370c4600f41e04015806200ac00a8165034a2084144839f008e0fcc46a850b0a4a007c01c802506020c0c05984cd01f6188407b80210a8610f45b64047802a00ac01c83eb022619da00ac39f101212ec41083c1057a0052012c06d004a169c2824015816617dc01c801f0a4a0e7c1e888cb051210441b98c5b058e005429d85370c46181c0e081cd0aca04cc10b4015873e142c00a8398808b012c014403b8f1e06d201cc0390fd6003429b853b073e23541df82b117e2036401d8c6b05ca232c01ec565052a305a01dc39f0c3e31aa01cc821003e0e7c0ab803a8063000400f8525073e142c015856900de0864107853b02d219da015c8d5073e04ec4108029802a0332010c4510bf21e3a00fc49503ca078c05988d5019a264c33b40158756079400a8021004e149400f802902b20fcc01883030056268447f80390aba033c15987eb052a16340c4813104be084c42c876500b22d1c5a283bd0e3500e6014852502b20c0c01588ff07560fcc00f81e5004e14940ea8916805700a400a8027003e00ac4fb80ce805700a42928159059e0eac1f983cf0822007c06782b3056e00ac3c0878904521e0a015c16500022db2014c02b036614940108015004e02540ac83730b3e00a400f80cf03ca00e4103858d114e11a415d83630e1202cc1da83570aca14ec2d1843c80530eac0f280290a4a188c0ab86c28073007c015852502b206cc00a859f019e0eac01c80210b1a069c112402b803e00a400a8021004e1494015827902b202541b9803d0a7214f429f86230fde318c35b8b10807b14940f2850b02b20eac1be8489090a08b201cc3ab03ca0e4408784888057142400f801503ca00a429280cf057605641be844914de0a3c01582371621007e01480150042009c2928667007a2f542018039003e025201cc0150042009c01c800d114d00f61d581e5002a00840138525079e036c0ac8301060600f402283910422163443380f708d21184085893f17521592022c021004e005434781e5008a31746134045807a14940ac80450a12118462982a7021d01160138015030200f6292815906060c741d580db079e008401380150d1e00a433380b9007a08540608111008a080c0c889670126090404089110229011606081e5004e08440998115016612ec0e486b700fe0e1a00fc52502b20dcc1d581e5005200540108027080606cc2cf84490bc6007c4bf403d83ca0e440148015004e0084333852502b202541b9868118be0b842f140398a1201cc422403185be056415683d08017148416d400982ba12c2000c0010012011400588d512d2086c01e8beb014e1b84018805f0ab6146c29883d1090e00e42ad851b0a62126c53482d3097900e64b4821b00721b82022c00b11aa0e9c37b403d92d2086c370803100be002c46a8a1d00730f743a040318ab6146c298849f0e79002e4b4821b0a360b6c2ad85310936127c28380cf0d92184c23e80cf092a00aa004c0010012156c28d85310936127c4b4821b05b6141c1c6800b073e0f4446a8613026a00ae03282e5073e033401080bb10fa007e2c88281040a188a005c55b0a3614c424d807508b608ba004c9690436000428d855b0a62126c24f85070012002c067802b00aa1b7c00f8031053a0ea407586ec80630004015855b0a3614c424d8beb12d2086c2838009001608ac053401f8ab6146c298849b093e2fac4b4821b05b6141c004800b014e076c36f80b300622cbc0ba826f003e13a453e8a310b5607dc0d0401f92d2156c28d85310936127c10d82db0012141c00586df016600c41378b2f00aa0a74072801f0ba215c43118124803f25a428d82db04de062c1728623003d00c64b4821b02ea1b7c02a850714b600c401e8a5505ee00e40578a58807b0b0c16480470bd100c636f805502ea156c2838a4701e200c401c81dd14aa1b9441d82c28073160c17b82ed14b2295c1b381248063291c07880cf00620b2452a83b70dd500c603e804f059a0722015c001005625a410d85070a36156c298849b0012002c067856b02ea283400f817c805700244b4821b0a0e146c2ad8531093e126c00580cf05b605d45068b2f142a05f42b58a1d01a203a417b89a514360b9407a8124801705d446a86c90c26121c528839f11aa1b24309813b08fa269c3624009801225a410d851b0ab614c424f8507001600ac46a8969043605d402a803103e216fc2ec89270f2900c627185948057033c364839f08fa21f43c5400b8012156c28d85310a0e002c1cf88d513fa03140ec88cd0071002e4b4821b17d6017c0ba800b08ba18142e08a930dc5002e02f829f0e06310438b40018056156c28e8603058a0002002c0570bad00060228beb12d2086c067803d0ab600ac30188fd05d2149c002800b050e00040758587081e283a005c9690436033c2b5855b0a0e06ec0598beb00f5001607582e902fa054c5068ae115aa2b1c08c8031000a2b7c21683e90b4a04f2002c30501ba001456d802f15ba0d64005403195aa0ba401880a0808b00ac01e8beb12d2156c47e821b019e1474283856b008a05f40cc819302d20e9c0d74045808a2fac4b4802b0ab623f401e821b019e019c42a807904e60ba403d8567055e020c00080a901622ba45648a0f01da)))) (q (q (ReplayFast.packedGroup 6 0x12044f84041804a00dc495815f10ce0134017807b0a0e231444e88bb09b2214c19c88cf11a60a0c24088be806f002401ac035006e22b201ac19f01c500262848507001212944b388cf010614242a4854702ba023a004c009004a121c24589e909b227e2004c0250012233c24188d309b22312004c0250012272c4e9848309b2275a004c0250012120c12b802d061600d4041400988e6009428484eb09ce141c24784ab05d2010402584d9138a03fc2ef857910a6067c472800912c1012e28389eb137a0d84031806701c2267c1108203135a048c4844041806a01040cf8958808313640cf8960806b013418b4025804a00d4020895a806f06744a44035804a018403e807f006e020c183803505d202142b7819f0095021618385dd033e0ba44aa82d712a501fe03e8025010611cc363407d8a0e142446784a500fa018601285090a0e12ac046404b80c203b447a4041833e232201bc041006e142428386bc806f233c4f782e10a9215042a3802d006e01fc02580b50109010601286c7011900d601a88bb008222b2046c8cf0107067c4af4025804a020c28485490a82151c0468305119e025404281cf033a260204ac083011a0c14492408d81060234186408f8d6e05f2046c5070a12129403e808281172324284858d0a1602d426b88a081071aec01688cf006e27ba03fc5090a160c0431b4025809a14242a4850b0a8e05f4146886705960d0c012403785f6270a01ac037006a254a03ec4ed07e501ee2848507094a066c4fc807b132a1f4a03dc4bf01a900b601680010eed01961bf8744805b1e5c01687990f2a20cc3178557085213045ca86db18460d5433780650bde0e0c19781fb100900b639e8797005a1e4c03a80790e4a00543a940798da20a94318402d8f2e00b404f80690c4e2e4c31785570ff61ffc0aa87f8805b00b404f4043896e217c0db882b028a0aec02140738c1e09f4489887680db01b422381e10ec214e4284806b046901c63268667089611ac008846c80db05dc0c1400d801a1f9a034c5290a2220cc0348015102601a4410829911aa031400a852909c21374419806d101e115430285c1002a07bc3f2406d80d220cc5f7808d0f8220cc38e406b82f21c1400d4069906601d4013c86503ad0016013800480cf009c5024065804e030a02cc0270115003e013800e80af009c3654055804e2512027c41b10e1011e294862917da303c3b5403d84a62a2a01dc2a906dd00c63ec84c10fb900b600a80748057033c28586c4804f19e433f802700d601a435a8832804f19ac000867c8047008c00a8bef000e0ecc191840c804700ac1dc84bb1042001c01182f306760c7c5e883d280470054003802b0772235401880270842023c059849502d601b4332829b016e20841a1802d09760c8c41f8267004611341118b6714e20bf45b240238a422354285887d0045009e0158821068605ac1dc88d5000e00541cf8437079e009c18a8521029623ec0f384b280630054016802b097602cc2858349085e20a2016c539088500ae46a8007002a20845c1802b0646215c206402b802a0c8c5b6402985122e02013c3d313ca0f3a011c01501660e7c285852110d207ac0b0878e803f02cc06b80071332117a003c7b7003e0054011809f10420adc00384170336088416c402380462352012c9430391008e410801f056e009440482b90552001c06680b90802008c44a402591aa001c41082b9019a02e445e82b7101221ba011c61302c9007e4108007002a0e7c000851d07a20c0c10e8534800f208400382a9073e2264059802511d2235415588090046059415b8299003e02cc1cf850b07e6009c1e883cf00760c0c20885430c06074a013c8090556059428e840c804b008c15483851149008e00382a9056e0e7c44c80b3004619441934023803e0adc1cf88990a1606f428e88090556005415b840d013e21ba010c02d03d210e2003c809002a008462b8025000e246401440078042009446a880902ca0adc17480150166009c01180710132026c632802b09a61404000893313ce1f5435086d9000e1a4a013c0c905520e7c44c801f002a199c0f481ad0cc2009a015c269138d009e5e681d102dd00961cf83f311aa009c01283070042315c15b839f1132005401580311232098c44684268063265c0c0402b8192009415482b7003e0e7c285898711e60cfa013c02500420adc48e84a4804b0adc010897d004a202418783d301fa05fc2188392804b00841cf88d509ee0aa415b801f0a160e7c2fc851d123e008462b801501ee0c3c2bb83d306d21c2c10f8271004a230c0848417154206745b140258006109a010c2b7073e22644048a6f116a008401282b710120e7c44c88b514de0aa400f80150166142c4bc802b004e0f2446c88c10cca223417f402b873e2182012c385002a202416f802500520e7c44c813710120e7c44c80b306060aa40f48165004e06b40e0823f0a86043430188c316d900a630e88a3070e06fa012c809056e0e7c44c88b514de00860a1813311820bfa00fc0150a72202429b882117e203641318001073e30041f983d6802b0e7c1df839f002a222400f802911a9007e00a8039003e02cc1cf81a5027e0dcc01089e105c6009429e853b0a6e188c2b287ef077e1e7460b81330d56085c1a18675087900960d282e30a4a0e7c285816312fa) (ReplayFast.packedGroup 6 0x16626081db0a2e2f842df85bb0aae2e4c2e1837b1846154c2a884770702093c02c4083804e019c03a8809005a01ac001800d04ee18641c080828007000c3e7408380061f22018c003006101fe00187d480fb000c206407b80061dfa03cc00310d501de00187b480e7000c21a406d8006105a035c003178d019e0018b6c80c7000c1f3406180061cca025c0030f0d00fe0018774804f000c3ee402580061d3200dc0030ec500363ec8003801a006c03a800305fd006e006807517de0092006c03f0e6a006c012800d0646018c01f80268037012c1f8804b004a14dc19187e7003615b41328322809700fc38e802e807f00fc030809d00960094030802f17de14aa030c04b10ca0c8a025c03f0e6220cc3138b930c5e155c6088c2308220de446e403f804a00fc00684b9048e01843d28025097200fc0068833048e0184017855d0d1a02ac0d183ee807f0094191806700da0ebc203894b005e00fc1d684470cda01ac025406d8a4e008c3bd4067804a0c8c036803e80ab080420d88bd086e2374148403f8f0a00fc3c1400380aa009403188090006149404b829680c720240314055804a1fac012805500c700e40014055804a006c59e89870a6e015400188a70ada0f0a02acb33004b019c397802500ce1f42012c0670f9a018c122822700e620cc3138b930c5e155c28785271822308c260890106aa049c02a825103ea00942ae80f90d1901560338bb10ce60152031c07300c600b4419862f0aae019c293899b0f421e044dc804280c7018c123807a80c7018c033876f02ca05c4419862917da019c607874680c720241c4807700c601e203dc0670f01018e29b83cb0836149445e83a700c6264203cc067045d01de25d83230aba018419e804317320c8c1c488dd07b6104448180d880e706ac3e18067813e01cc033818c80e7005406f406787ca019a034c97d0709019e04f80690c521d2c06f862f0976155c11c874e808712ec021400980120952032c009089d018e00483fc80c3002438f405b8012282a02bc0090d85013e004868280970024277404980120e2a023c009116d010e00489c0808300240b440378012277a00cc00902d9005e004894c802700242a64003808e010429380030026005c01b810311a9005e46a8047002e000c08140178a4e008c009c0130006011c0b8804312ad004e00180a50081000e0208bef008e01040168013104211a42338003071e0c8c00b8019086629bc024804b05fa2a5c0048351099a038446a87e901ee1c3c51c8057149d012e2338a9b033a2d6a00cc041008e20842338003071e00645c34049942616dc0c7817b0126091c3f64019808e05c40328a4b1235005e02080471042119c001838f005a29ec5b882fd16e5000e1918041008e208423380130a4e00dc0a380870cc609840ae80028027010400b801300320b040a040478082006c023885f136201da023c0090082006c25b832300ea003423f81a9035d010e01683e30ddd010604f8041004a1d72020c02d0082010c023809f0e2a01243148bed0de22f843ae404997d2262a021c09f0086012c02088d5018a216c3ae40438092012c04f8043008200b41ef88e3018a0ee413f404b8092013c03a4049813e08bc023c09f00822354062828a808709ac04f8043008201d402388f91095011e0238041008601d404f875d005a0f7c0828be8808f01040218075013e23e44244043813e1f44020809f0eba1f340ed88330c52189c5c981df0012172c287855d048e12ec026871f0ede00bc4c6898f049a046c25683f68083027c29384ab008220c441986271726010c3a28871082230443a54043805a0f7c04f85270956010441880470e8a22341bc8042808f00b41c08043822e1d2a020c02d0a4e088416a86e0807b08f44984035853e00b2017c77d00921ee401a803d005e012c02181ae806b011c3de855d005e00d402087bf00d2189c5c986290c1e1f0429c81e10486243c149841903461164489888e808f00f4017803500821efc034862917da1f04287816502e207b402381d90486243c0af88a7025d012e0178807007a00bc02087bf074a0fd201ec7e1005f012c2ae802f009a00f43a1404d801220ea01ec035005e012c2ae820d042a243c54581e10a72091c02087bf00d2189c5c9862917da05940b88965037207cc09480ad007a17240368072805f00bc3a180410f7e012c006816502e21f042878046805f1eec01a80410f7e01a431785570c5217fc3e0802f097608e43de404b80921ee2021c0410f7e1f04287804702e2010c0b2404980821efc3e08429009200b41ef8381022e2f62024c07510120bfa020cbeb006b000401a87be806f05e40bb84b9015a182c1308694806b010401b8035009226a403c871280930a1400680c5177218c4105403580ea003401a4041835e00dc0208bef0e25010601b807917de26a201bc09f0f7500d626887aa805f059402d87a4804b07d43344009805e01ec0048025006a022c2a385490a1205f435b8017038a1634283850b033a25dc4c084ab006e038415f88eb01e625ea01bc2e9130211cc01b896b163a15bc2ee80ff05c225ba01bc50b0e0219c44b789731032034c2f288eb0aea2982017c03702be219c024804d005e24ac03d8009004a141c020819d12ee236c4b588eb1302214c19c82f9050618344b780f309b2)) (q (ReplayFast.packedGroup 5 0xa005c005001601d2008c0bf00050036000821d000d002e47f80028013000439d40078006190c00340018002000a003c075000b000c46a80090a3a00143648007001a00041cf813b043a043c30a84a708fa00aa002c007001a0004004800b000a156422f85ed009a007c20f8263006500161cf80110caa0034005801100d20324065839f0a3a0b8c1e7800507f601244104005873e14741e78001001a002c008806905c6199c17280c9019602cc00380090042098c31180570032004c0028a6f104212ec17981c68027028c048808100b500461cf80070a3a00440b589068023001c006845e801700340be80c9073e038428e8001075e002c21485590d0e190c41088a90bda03dc20f801b07a2124434086a7064a018c2fa85a108a604e4083400b801a08c4006817d0192001c28e8009073e160c0058011002600dc020809902421a62009c0070a3a0e7c1168a530a5e0f3c1e88373002e20841b98007001a0004014833b06820e54009800504660922005c00d02fa00040058a530d4e03dc192842d0fe5002e2c1839f0a3a0024027803700820264005866680230e7c003800d0a3a29640ce83d116862cd424384a6800f14741cf80070c0602f41e840078a76001c006851d02fa0e7c00480110ba6013c52940118a76001c006851d02fa0e7c004852f07e6013c116400d8256003428e85e10936111c00585430a7623544ee846b08da15f4008400d8a3a04ac2f0849b088e150c29d854511aa01c4236879d1305002646a8003104201140068569034a0c7418180088047017c016401d87ba00b200dc41b005d005e00b8064802b14645ef400d8c7601ba002c90d084d000e00680250006008c0304003804a00340018005002a14842648061008600c40444015801a009400283b902d6000c290839f0b510016001802507aa01f2001c061001a009400285390006010c0114003804a0014006807d0742009c03f80150496006c00183bf027600ea001c00300fe00b401e84110d2d006e012800d000a14e400d4015874214e400a800300371f9c0114015919a0cc2002c00d000a007403e4005807e00340138809005a01fc0028003047a1b4c00a801a801b01ec29b8077004a012c0218060800b00145f7806d004a01ec006819b10ae01fc22284a9005a0c44478868b170a0bc45c44005807201fc012832f08520ba446b87c50622003403689b70c221804222868b00f214544dd888b0996191c1af8127000a1a9201cc02517de01ec25b8039056a0e2402a403997de12a4036819b019e01cc5844025810601ac0338075001a009c40483a107da00b446f80c5004a016400d803900c1) (q (ReplayFast.packedGroup 3 0x6c00081f5000e12e40128047005a0172003c007003d0006003801f000a004401080290006006400080cf0046007450e4007800a00840038003001200340638018800f001c014400d86420022003c00903ea0034070844102ea001c028839b073a061c0ba851903b6110415183b113f616b424b85bb00a617143048015063207f400785550856268c091815b06c228f2003c31b1525000e0018006805700140158074800300040e5402f8002147a016c0011155000e10c800280571564001402980021d42013c0010f0500960008788804300043bd401f80021e0200dc0010e45006600086e6802f126c0014013893e) (ReplayFast.packedGroup 1 0x1800b002e0002001c0050016007c0108003006a004c000c001004d000e004801f02ea117430285c1000a05d43aa81f3005e000c01440018056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19990 : (runProg 6 (evenMask 217) (s19990,get4 s19990 0) p19990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h24 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s19990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5261 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1369,(R Z6724 u68 68),Z1369,Z1369⟩,(R Z2344 u110 110),Z3778⟩,⟨⟨(R Z294 u78 78),(R Z5739 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1659,(R (R Z6852 u68 68) u108 108),Z1659,Z1659⟩,Z2645,(R Z4226 u22 22)⟩,⟨⟨Z615,(R Z6200 u75 75),Z615,Z615⟩,⟨Z1845,(R Z7165 u52 52),Z1845,Z1845⟩,(R u121 Z2962 121),(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6442 u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 Z2047 56),(R Z7825 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3384,(R (R (R Z4985 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5323 u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z6746 u52 52) u68 68),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u107 Z2434 107),Z3833⟩,⟨⟨(R u71 Z329 71),(R Z5958 u68 68),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1729,(R (R Z6883 u52 52) u68 68),Z1729,Z1729⟩,Z2706,Z4364⟩,⟨⟨(R u7 Z720 7),Z6260,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,Z7307,Z1899,Z1899⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z4921 u14 14) u22 22) u78 78) u90 90)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z6552 u28 28),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,(R u121 Z2115 121),Z3471,(R (R Z5006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5442 u32 32) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1499,(R (R Z6775 u68 68) u108 108),Z1499,Z1499⟩,(R u57 Z2509 57),Z3884⟩,⟨⟨(R u65 Z431 65),(R Z6004 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,Z6900,Z1758,Z1758⟩,(R u56 Z2827 56),Z4506⟩,⟨⟨Z790,Z6328,Z790,Z790⟩,⟨Z1962,(R Z7557 u108 108),Z1962,Z1962⟩,(R u126 Z3200 126),(R (R (R Z4942 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1124 u88 88),Z6620,(R Z1124 u88 88),(R Z1124 u88 88)⟩,(R (R Z2185 u108 108) u110 110),Z3570,(R (R (R Z5035 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5597 u32 32) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1585,(R (R Z6808 u28 28) u68 68),Z1585,Z1585⟩,Z2596,(R (R (R Z4054 u14 14) u22 22) u78 78)⟩,⟨⟨Z546,Z6076,Z546,Z546⟩,⟨(R u107 Z1799 107),(R Z7091 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z2941 57),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u65 Z845 65),Z6398,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),(R Z7629 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321,(R (R (R Z4962 u14 14) u78 78) u117 117)⟩,⟨⟨(R u121 Z1274 121),(R Z6668 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2261,Z3645,(R (R Z5200 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5288 u22 22) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1388 u75 75),(R Z6732 u68 68),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u62 (R u46 Z2356 46) 62),Z3786⟩,⟨⟨(R u7 Z308 7),Z5763,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1689 65),(R (R Z6859 u68 68) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2655,(R Z4269 u90 90)⟩,⟨⟨Z644,(R Z6214 u75 75),Z644,Z644⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z7172 u52 52),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4828 u32 32)⟩,⟨⟨(R Z943 u23 23),Z6464,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2067,(R (R Z7851 u52 52) u108 108),Z2067,Z2067⟩,Z3390,(R (R (R (R Z4990 u14 14) u32 32) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5345 u32 32) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1458,(R (R Z6751 u68 68) u75 75),Z1458,Z1458⟩,Z2454,Z3859⟩,⟨⟨(R u71 Z333 71),(R Z5968 u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1740,Z6887,Z1740,Z1740⟩,(R (R Z2717 u84 84) u120 120),(R Z4442 u32 32)⟩,⟨⟨(R u71 Z733 71),Z6276,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1921 u117 117),(R (R Z7393 u52 52) u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4927 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z1049 u23 23),Z6576,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u121 (R u107 Z2123 107) 121),Z3505,(R (R (R Z5011 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6780 u68 68),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,(R u121 Z2541 121),Z3990⟩,⟨⟨Z470,(R (R Z6014 u68 68) u108 108),Z470,Z470⟩,⟨Z1762,(R Z7040 u75 75),Z1762,Z1762⟩,(R u56 Z2833 56),Z4570⟩,⟨⟨Z804,Z6350,Z804,Z804⟩,⟨(R Z1974 u110 110),(R Z7589 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3206 126),(R (R (R Z4947 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1128 u88 88),Z6632,(R Z1128 u88 88),(R Z1128 u88 88)⟩,(R u107 Z2232 107),Z3589,(R (R Z5040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1604 u127 127),(R (R Z6814 u68 68) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2605,(R (R (R Z4069 u14 14) u32 32) u78 78)⟩,⟨⟨Z551,Z6112,Z551,Z551⟩,⟨Z1818,(R Z7103 u108 108),Z1818,Z1818⟩,(R u121 Z2950 121),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),Z6416,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2012 71),(R Z7749 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3328,(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),(R Z6682 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2267 u43 43),Z3663,(R (R Z5222 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5303 u22 22) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1392 u75 75),(R (R Z6738 u28 28) u68 68),(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2401,Z3805⟩,⟨⟨(R u71 Z320 71),Z5826,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1698 65),(R (R Z6867 u52 52) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2661,(R Z4306 u90 90)⟩,⟨⟨(R Z650 u78 78),(R (R Z6226 u52 52) u75 75),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1871,(R (R Z7198 u75 75) u108 108),Z1871,Z1871⟩,(R u57 Z3020 57),Z4843⟩,⟨⟨(R Z966 u84 84),(R Z6480 u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2079 u120 120),Z3427,(R (R Z4995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5407 u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1476,(R (R Z6756 u68 68) u75 75),Z1476,Z1476⟩,Z2489,Z3864⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z5978 u68 68),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1746,Z6892,Z1746,Z1746⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4466 u32 32) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6292,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,(R Z7491 u28 28),Z1925,Z1925⟩,(R Z3118 u108 108),(R (R (R (R Z4933 u14 14) u22 22) u78 78) u117 117)⟩,⟨⟨(R Z1073 u117 117),(R Z6588 u108 108),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2145,Z3517,(R (R Z5016 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5509 u32 32),Z88,Z88⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z6793 u68 68),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R Z2556 u117 117),Z4010⟩,⟨⟨(R Z490 u90 90),(R (R Z6024 u52 52) u68 68),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1771,(R (R Z7049 u75 75) u108 108),Z1771,Z1771⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4658 u117 117)⟩,⟨⟨Z809,Z6368,Z809,Z809⟩,⟨(R u7 Z1981 7),Z7611,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4953 u14 14) u32 32) u78 78)⟩,⟨⟨(R u71 Z1172 71),Z6644,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3610,(R (R (R Z5046 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5701 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1639,(R (R Z6839 u28 28) u68 68),Z1639,Z1639⟩,Z2612,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z559,(R Z6172 u75 75),Z559,Z559⟩,⟨Z1823,Z7145,Z1823,Z1823⟩,(R u121 Z2954 121),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z864,Z6424,Z864,Z864⟩,⟨(R u71 Z2019 71),(R (R Z7761 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,(R (R Z4974 u14 14) u78 78)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z6698 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u46 Z2299 46),Z3691,(R (R Z5235 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5312 u22 22) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1430,(R Z6742 u68 68),Z1430,Z1430⟩,(R Z2427 u43 43),Z3827⟩,⟨⟨(R u71 Z325 71),(R Z5868 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1712,(R (R Z6874 u68 68) u108 108),Z1712,Z1712⟩,Z2665,Z4330⟩,⟨⟨(R u7 Z710 7),Z6240,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R (R Z7223 u75 75) u108 108),Z1893,Z1893⟩,(R u57 Z3033 57),Z4866⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R Z6536 u28 28),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,Z2083,Z3445,(R (R (R Z5001 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5431 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1495,(R (R (R Z6762 u52 52) u68 68) u75 75),Z1495,Z1495⟩,(R (R Z2503 u108 108) u110 110),Z3880⟩,⟨⟨(R u65 Z418 65),(R Z5996 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1753,Z6896,Z1753,Z1753⟩,(R u126 Z2816 126),Z4486⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z6312 u28 28),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1937,(R Z7499 u52 52),Z1937,Z1937⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z1109,Z6600,Z1109,Z1109⟩,(R u46 Z2154 46),Z3524,(R (R Z5029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5519 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1580,(R Z6801 u68 68),Z1580,Z1580⟩,(R (R Z2584 u52 52) u58 58),Z4026⟩,⟨⟨(R Z515 u43 43),Z6032,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1790 u43 43),Z7082,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 (R u24 Z2888 24) 56),Z4688⟩,⟨⟨(R u1 Z828 1),Z6382,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1990 7),(R Z7623 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3302 126),(R (R Z4958 u14 14) u78 78)⟩,⟨⟨Z1235,Z6652,Z1235,Z1235⟩,Z2255,Z3633,(R (R (R Z5052 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z5725,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1654 u88 88),(R (R (R Z6844 u28 28) u68 68) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2635 u52 52),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R Z6182 u75 75),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1831,(R Z7154 u108 108),Z1831,Z1831⟩,(R u121 Z2958 121),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨⟨Z909,Z6432,Z909,Z909⟩,⟨Z2030,Z7798,Z2030,Z2030⟩,Z3373,(R (R (R Z4980 u14 14) u32 32) u78 78)⟩,⟨⟨(R Z1363 u28 28),(R Z6710 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2310,Z3754,(R Z5251 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5266 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1372,(R (R Z6727 u68 68) u108 108),Z1372,Z1372⟩,(R Z2346 u110 110),Z3780⟩,⟨⟨(R Z295 u78 78),Z5741,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z6854 u52 52) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2646,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨(R Z620 u14 14),(R Z6204 u75 75),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1847,(R Z7167 u108 108),Z1847,Z1847⟩,(R u121 Z2963 121),Z4803⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6448,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2052 u8 8),(R (R Z7828 u52 52) u108 108),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3385,(R (R (R Z4986 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5326 u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1445 u84 84),(R (R Z6748 u68 68) u75 75),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u107 Z2438 107),Z3835⟩,⟨⟨(R u71 Z330 71),(R Z5960 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1732,(R Z6884 u75 75),Z1732,Z1732⟩,(R Z2713 u120 120),(R Z4366 u127 127)⟩,⟨⟨(R u7 Z722 7),Z6264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z7313,Z1902,Z1902⟩,(R u121 Z3059 121),(R (R (R (R Z4924 u14 14) u22 22) u32 32) u78 78)⟩,⟨⟨Z1023,(R Z6560 u28 28),Z1023,Z1023⟩,(R u121 Z2117 121),Z3472,(R (R Z5007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1530 126),(R (R Z6777 u52 52) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2512 57),Z3895⟩,⟨⟨(R Z436 u75 75),(R Z6008 u68 68),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1759,(R Z6969 u52 52),Z1759,Z1759⟩,(R u56 Z2828 56),Z4534⟩,⟨⟨Z791,(R Z6336 u108 108),Z791,Z791⟩,⟨Z1963,(R Z7559 u52 52),Z1963,Z1963⟩,(R u126 Z3201 126),(R (R (R Z4944 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1125 u88 88),(R Z6622 u52 52),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R Z2187 u110 110),Z3572,(R (R Z5036 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z5611 u32 32),Z194,Z194⟩,⟨(R Z1601 u127 127),(R Z6810 u68 68),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2598,(R (R (R Z4056 u14 14) u22 22) u78 78)⟩,⟨⟨Z547,Z6092,Z547,Z547⟩,⟨(R u107 Z1805 107),Z7099,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2946 57),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),Z6400,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),(R Z7632 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322,(R (R Z4964 u14 14) u78 78)⟩,⟨⟨(R u121 Z1276 121),Z6672,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2262,Z3647,(R (R Z5206 u22 22) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5290 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1389,(R Z6733 u68 68),Z1389,Z1389⟩,(R u62 (R u46 Z2360 46) 62),Z3787⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z5767 u127 127),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u65 Z1692 65),(R Z6863 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R Z4286 u90 90)⟩,⟨⟨(R Z646 u78 78),(R Z6216 u75 75),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1867 u68 68),(R Z7181 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4834 u32 32) u117 117)⟩,⟨⟨Z956,Z6468,Z956,Z956⟩,Z2071,Z3422,(R (R Z4991 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5346 u32 32) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1461,(R (R Z6752 u68 68) u75 75),Z1461,Z1461⟩,(R u46 Z2456 46),Z3860⟩,⟨⟨(R u71 Z362 71),(R Z5972 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1741,Z6888,Z1741,Z1741⟩,(R (R Z2718 u84 84) u120 120),(R Z4446 u32 32)⟩,⟨⟨(R u71 Z739 71),(R Z6280 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1922 u117 117),Z7398,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4929 u14 14) u22 22) u78 78)⟩,⟨⟨Z1051,Z6580,Z1051,Z1051⟩,(R u121 (R u107 Z2125 107) 121),Z3509,(R (R Z5013 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5498 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R (R Z6783 u28 28) u68 68),Z1553,Z1553⟩,(R u121 Z2542 121),Z4002⟩,⟨⟨Z481,(R (R Z6016 u68 68) u108 108),Z481,Z481⟩,⟨Z1763,(R (R Z7043 u28 28) u75 75),Z1763,Z1763⟩,Z2836,Z4582⟩,⟨⟨(R Z805 u78 78),Z6352,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1975 u110 110),Z7605,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3208 126),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩,⟨⟨(R u71 Z1167 71),Z6634,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 Z2236 107) u108 108),Z3591,(R (R (R Z5041 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5652 u32 32) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1605 u127 127),(R (R Z6816 u52 52) u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2607,(R (R (R Z4071 u14 14) u32 32) u78 78)⟩,⟨⟨Z553,Z6118,Z553,Z553⟩,⟨Z1819,Z7106,Z1819,Z1819⟩,(R u121 Z2951 121),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z6418,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),(R (R Z7750 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3335,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R Z1282 u90 90),Z6686,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2268,Z3668,(R Z5223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5306 u22 22) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1393 u75 75),(R Z6739 u68 68),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2404,Z3806⟩,⟨⟨(R u71 Z321 71),(R Z5837 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1701 65),(R Z6868 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2662,(R Z4308 u90 90)⟩,⟨⟨Z651,(R (R Z6228 u52 52) u75 75),Z651,Z651⟩,⟨Z1879,(R Z7208 u75 75),Z1879,Z1879⟩,(R u57 Z3022 57),Z4849⟩,⟨⟨(R Z967 u84 84),Z6484,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2080 u120 120),Z3428,(R (R Z4996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1479,(R (R Z6757 u68 68) u75 75),Z1479,Z1479⟩,Z2490,Z3866⟩,⟨⟨Z387,(R Z5980 u68 68),Z387,Z387⟩,⟨Z1749,Z6893,Z1749,Z1749⟩,(R (R Z2741 u54 54) u61 61),Z4470⟩,⟨⟨(R u71 Z751 71),Z6296,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u46 Z1926 46),Z7494,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R Z3120 u108 108),(R (R (R Z4935 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z1074 u117 117),Z6592,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u46 Z2147 46),Z3519,(R (R (R Z5017 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5513 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z6796 u28 28) u68 68),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,Z2560,Z4018⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6026 u68 68),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1787 u43 43),Z7055,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4666⟩,⟨⟨Z811,Z6370,Z811,Z811⟩,⟨(R u7 Z1984 7),Z7613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4954 u14 14) u78 78)⟩,⟨⟨(R u71 Z1174 71),(R Z6646 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u107 (R Z2240 u75 75) 107) u108 108),Z3611,(R (R (R Z5047 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5704 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1644,(R (R Z6840 u28 28) u68 68),Z1644,Z1644⟩,Z2613,(R (R Z4097 u14 14) u78 78)⟩,⟨⟨Z561,(R Z6176 u75 75),Z561,Z561⟩,⟨Z1825,Z7146,Z1825,Z1825⟩,(R u121 Z2955 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u20 Z868 20),Z6426,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2021 71),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355,(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6700 u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u46 Z2304 46),Z3708,(R (R Z5240 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5316 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1439,(R Z6743 u68 68),Z1439,Z1439⟩,(R u107 Z2428 107),Z3828⟩,⟨⟨(R u71 Z326 71),(R (R Z5871 u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1723,(R (R Z6876 u52 52) u68 68),Z1723,Z1723⟩,Z2694,Z4342⟩,⟨⟨(R u7 Z713 7),Z6244,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1894,(R (R Z7234 u75 75) u108 108),Z1894,Z1894⟩,(R u121 Z3046 121),Z4896⟩,⟨⟨(R u20 Z973 20),(R Z6544 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u57 Z2091 57),Z3446,(R (R Z5002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5435 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1496,(R Z6765 u68 68),Z1496,Z1496⟩,(R Z2504 u110 110),Z3881⟩,⟨⟨(R u65 Z421 65),(R Z5998 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1755,(R Z6897 u108 108),Z1755,Z1755⟩,(R u126 Z2818 126),Z4488⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u32 32),Z6316,(R (R (R Z782 u8 8) u14 14) u32 32),(R (R (R Z782 u8 8) u14 14) u32 32)⟩,⟨Z1951,(R (R Z7529 u28 28) u52 52),Z1951,Z1951⟩,(R u126 Z3195 126),(R (R (R (R Z4939 u14 14) u32 32) u78 78) u90 90)⟩,⟨⟨Z1119,Z6604,Z1119,Z1119⟩,(R Z2160 u58 58),Z3563,(R (R Z5030 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5520 u32 32) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1581,(R (R Z6802 u68 68) u108 108),Z1581,Z1581⟩,(R (R Z2585 u54 54) u58 58),Z4030⟩,⟨⟨(R Z517 u43 43),Z6050,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1791 u43 43),Z7088,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z4702⟩,⟨⟨Z833,(R Z6386 u108 108),Z833,Z833⟩,⟨(R u7 Z1992 7),(R Z7625 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3303 126),(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R u57 Z1239 57),Z6656,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2256,Z3635,(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z5727,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1656 u88 88),(R (R (R Z6846 u28 28) u52 52) u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2637 u52 52),(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R Z6184 u75 75),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1833,Z7155,Z1833,Z1833⟩,(R u121 Z2959 121),(R (R Z4768 u22 22) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6434 u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2036 56),(R Z7799 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3375,(R (R (R Z4981 u14 14) u32 32) u78 78)⟩,⟨⟨(R Z1364 u28 28),(R Z6712 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2334,Z3756,(R (R Z5254 u22 22) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5275 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1374,(R (R Z6729 u52 52) u68 68),Z1374,Z1374⟩,(R u62 (R u46 Z2351 46) 62),Z3783⟩,⟨⟨(R Z297 u78 78),Z5745,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u1 Z1666 1),(R Z6856 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2647,(R Z4248 u22 22)⟩,⟨⟨(R Z621 u14 14),(R Z6208 u75 75),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1850,(R (R Z7168 u52 52) u108 108),Z1850,Z1850⟩,(R u121 Z2964 121),(R Z4809 u117 117)⟩,⟨⟨(R u20 Z921 20),(R Z6456 u28 28),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2058,(R Z7832 u52 52),Z2058,Z2058⟩,Z3386,(R (R (R (R Z4987 u14 14) u32 32) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5340 u32 32) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6749 u68 68) u75 75),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u107 Z2440 107),Z3854⟩,⟨⟨(R u71 Z331 71),(R (R Z5962 u68 68) u75 75),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1734,Z6885,Z1734,Z1734⟩,(R (R Z2714 u84 84) u120 120),(R Z4369 u32 32)⟩,⟨⟨(R u7 Z723 7),Z6268,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,(R Z7316 u108 108),Z1919,Z1919⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4925 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R (R Z6562 u28 28) u52 52),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,(R u121 Z2119 121),Z3475,(R (R (R Z5008 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5453 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1535 126),(R Z6778 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2518 57),Z3915⟩,⟨⟨Z440,(R Z6010 u68 68),Z440,Z440⟩,⟨Z1760,(R Z7038 u75 75),Z1760,Z1760⟩,(R u56 Z2830 56),Z4546⟩,⟨⟨Z794,Z6340,Z794,Z794⟩,⟨(R Z1971 u110 110),(R (R Z7562 u52 52) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z3203 126),(R (R (R Z4945 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1126 u88 88),Z6626,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R (R Z2188 u108 108) u110 110),Z3574,(R (R Z5037 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5616 u32 32) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1602 u127 127),(R Z6811 u68 68),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2599,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z548,Z6098,Z548,Z548⟩,⟨(R u107 Z1808 107),Z7100,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6404,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2007 71),(R Z7736 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323,(R (R (R Z4966 u14 14) u32 32) u78 78)⟩,⟨⟨(R u121 Z1277 121),(R Z6676 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2264 u43 43),Z3651,(R (R (R Z5207 u22 22) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5301 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1390 u75 75),(R Z6734 u68 68),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u62 (R u46 Z2362 46) 62),Z3789⟩,⟨⟨(R u71 Z318 71),(R (R Z5785 u117 117) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1694 65),(R Z6864 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,(R Z4290 u90 90)⟩,⟨⟨(R Z647 u78 78),(R (R Z6220 u75 75) u108 108),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7184 u75 75) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z3018,Z4838⟩,⟨⟨Z958,Z6472,Z958,Z958⟩,Z2074,Z3424,(R (R Z4992 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5351 u32 32) u90 90) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2472,Z3861⟩,⟨⟨(R u71 Z364 71),(R Z5974 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1743,Z6889,Z1743,Z1743⟩,Z2732,(R Z4450 u32 32)⟩,⟨⟨(R u71 Z740 71),Z6284,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1923 u117 117),Z7416,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4930 u14 14) u22 22) u78 78)⟩,⟨⟨Z1054,Z6582,Z1054,Z1054⟩,(R u121 Z2126 121),Z3512,(R (R Z5014 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5504 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1566,(R (R Z6789 u68 68) u108 108),Z1566,Z1566⟩,(R u121 Z2547 121),Z4004⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z6020 u68 68),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1764,(R Z7044 u75 75),Z1764,Z1764⟩,Z2839,Z4650⟩,⟨⟨(R Z806 u78 78),Z6356,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1976 u110 110),Z7607,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R Z3210 u110 110) 126),(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z1169 71),Z6636,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u107 (R Z2237 u75 75) 107) u108 108),Z3608,(R (R (R Z5043 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5653,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1633,(R Z6817 u68 68),Z1633,Z1633⟩,Z2608,(R (R (R Z4072 u14 14) u32 32) u78 78)⟩,⟨⟨Z555,(R Z6162 u52 52),Z555,Z555⟩,⟨Z1820,(R (R Z7133 u28 28) u108 108),Z1820,Z1820⟩,(R u121 Z2952 121),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z6420,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),(R (R Z7752 u28 28) u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341,(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6688,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2295,Z3670,(R (R Z5231 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5308 u22 22) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1426,(R Z6740 u68 68),Z1426,Z1426⟩,Z2417,Z3823⟩,⟨⟨(R u71 Z322 71),Z5841,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1704 65),(R (R Z6870 u68 68) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z705,(R Z6232 u75 75),Z705,Z705⟩,⟨Z1885,(R (R Z7211 u75 75) u108 108),Z1885,Z1885⟩,(R u57 Z3029 57),Z4862⟩,⟨⟨(R Z968 u84 84),(R Z6488 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2081 u120 120),Z3430,(R (R (R Z4998 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5419,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1481,(R (R Z6759 u68 68) u75 75),Z1481,Z1481⟩,(R (R Z2501 u108 108) u110 110),Z3868⟩,⟨⟨(R u1 Z389 1),(R Z5984 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1750,Z6894,Z1750,Z1750⟩,(R (R Z2743 u54 54) u61 61),Z4474⟩,⟨⟨Z758,Z6300,Z758,Z758⟩,⟨Z1928,Z7496,Z1928,Z1928⟩,(R Z3121 u108 108),(R (R (R (R Z4936 u14 14) u22 22) u78 78) u127 127)⟩,⟨⟨(R Z1075 u117 117),(R Z6594 u52 52),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u46 Z2149 46),Z3521,(R (R Z5019 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5514 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z6798 u68 68),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4022⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z6028 u68 68),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1788,Z7068,Z1788,Z1788⟩,(R (R Z2876 u120 120) u127 127),(R Z4670 u127 127)⟩,⟨⟨(R u1 Z817 1),Z6374,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R Z7614 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4955 u14 14) u78 78)⟩,⟨⟨(R u71 Z1175 71),(R Z6648 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 (R Z2241 u75 75) 107),Z3613,(R (R Z5049 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z5712,Z247,Z247⟩,⟨Z1651,(R (R Z6841 u28 28) u68 68),Z1651,Z1651⟩,Z2632,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z564,(R Z6178 u75 75),Z564,Z564⟩,⟨Z1827,Z7147,Z1827,Z1827⟩,(R u121 Z2956 121),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨(R u20 Z879 20),Z6428,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2022 71),(R (R Z7768 u28 28) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨Z1341,(R Z6704 u52 52),Z1341,Z1341⟩,Z2306,Z3727,(R (R Z5241 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5317 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z6744 u68 68) u108 108),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2429,Z3829⟩,⟨⟨(R u71 Z327 71),(R Z5954 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1724,(R Z6877 u68 68),Z1724,Z1724⟩,Z2695,Z4346⟩,⟨⟨(R u7 Z716 7),Z6248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,(R (R (R Z7253 u28 28) u75 75) u108 108),Z1897,Z1897⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),(R Z6548 u28 28),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,(R u57 Z2093 57),Z3469,(R (R Z5004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5439 u32 32) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1497,(R Z6772 u68 68),Z1497,Z1497⟩,(R (R Z2506 u108 108) u110 110),Z3882⟩,⟨⟨(R u65 Z422 65),(R Z6000 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1756,Z6898,Z1756,Z1756⟩,Z2825,Z4490⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z6320,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1954,Z7547,Z1954,Z1954⟩,(R u126 Z3197 126),(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨Z1121,Z6610,Z1121,Z1121⟩,Z2171,Z3564,(R (R (R Z5032 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5562 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1582,(R (R Z6804 u52 52) u68 68),Z1582,Z1582⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4042⟩,⟨⟨(R Z518 u43 43),Z6056,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u107 Z1793 107),Z7089,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z2939 57),(R Z4730 u127 127)⟩,⟨⟨(R u65 Z840 65),Z6392,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),(R Z7627 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126),(R (R Z4960 u14 14) u78 78)⟩,⟨⟨(R u57 Z1242 57),(R Z6660 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2257,Z3642,(R (R (R Z5056 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z285,(R Z5731 u127 127),Z285,Z285⟩,⟨(R Z1657 u88 88),(R Z6848 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2642,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R Z6188 u75 75),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1836,Z7158,Z1836,Z1836⟩,(R u121 Z2960 121),(R Z4778 u22 22)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6436 u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u56 Z2042 56),(R Z7808 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3376,(R (R (R Z4983 u14 14) u32 32) u78 78)⟩,⟨⟨(R Z1365 u28 28),(R Z6713 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2336,Z3775,(R Z5256 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5286 u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1376,(R (R Z6731 u68 68) u75 75),Z1376,Z1376⟩,(R u62 (R u46 Z2354 46) 62),Z3784⟩,⟨⟨(R Z298 u78 78),(R Z5752 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u1 Z1672 1),(R Z6858 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2649,(R Z4266 u90 90)⟩,⟨⟨Z625,(R Z6212 u75 75),Z625,Z625⟩,⟨Z1856,(R Z7169 u108 108),Z1856,Z1856⟩,(R u126 (R u121 Z2992 121) 126),(R Z4822 u117 117)⟩,⟨⟨(R u20 Z926 20),Z6460,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2061,(R (R Z7844 u52 52) u108 108),Z2061,Z2061⟩,Z3388,(R (R (R Z4989 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5342 u32 32) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,(R (R Z6750 u68 68) u75 75),Z1447,Z1447⟩,(R Z2451 u127 127),Z3858⟩,⟨⟨(R u71 Z332 71),(R (R Z5964 u68 68) u75 75),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1735,Z6886,Z1735,Z1735⟩,(R (R Z2715 u84 84) u120 120),(R Z4422 u32 32)⟩,⟨⟨(R u7 Z725 7),Z6272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u117 117),Z7325,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3071,(R (R (R Z4926 u14 14) u22 22) u78 78)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R Z6568 u28 28),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,(R u121 (R u107 Z2121 107) 121),Z3477,(R (R Z5010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1541 126),(R Z6779 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2535 121),(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z456,(R Z6012 u68 68),Z456,Z456⟩,⟨Z1761,(R Z7039 u75 75),Z1761,Z1761⟩,(R u56 Z2831 56),Z4562⟩,⟨⟨Z803,Z6348,Z803,Z803⟩,⟨(R Z1972 u110 110),(R Z7566 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 Z3204 126),(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨Z1127,Z6628,Z1127,Z1127⟩,(R u107 Z2226 107),Z3575,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5631 u32 32) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1603 u127 127),(R Z6813 u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2602,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨Z550,Z6108,Z550,Z550⟩,⟨Z1814,Z7102,Z1814,Z1814⟩,(R u121 Z2949 121),(R (R (R Z4738 u14 14) u32 32) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z6412 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2010 71),(R (R Z7737 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),Z6680,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2265 u43 43),Z3656,(R (R Z5218 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5302 u22 22) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1391 u75 75),(R Z6735 u68 68),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u62 (R u46 Z2365 46) 62),Z3803⟩,⟨⟨(R u71 Z319 71),Z5823,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1695 65),(R (R Z6865 u68 68) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2660,(R Z4294 u90 90)⟩,⟨⟨(R Z649 u78 78),(R Z6224 u75 75),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z7186 u52 52) u75 75),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u57 Z3019 57),Z4839⟩,⟨⟨(R Z964 u84 84),Z6476,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2077 u120 120),Z3425,(R (R Z4994 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5352 u90 90),Z35,Z35⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6755 u68 68) u75 75),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2488,Z3862⟩,⟨⟨(R u71 Z369 71),(R Z5976 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1744,(R Z6891 u28 28),Z1744,Z1744⟩,Z2735,(R Z4462 u32 32)⟩,⟨⟨(R u71 Z745 71),(R Z6288 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,(R Z7421 u52 52),Z1924,Z1924⟩,Z3115,(R (R (R Z4931 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z1072 u117 117),Z6584,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2136,Z3515,(R (R Z5015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5505 u117 117) u127 127),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1572,(R (R Z6791 u52 52) u68 68),Z1572,Z1572⟩,(R u121 Z2548 121),Z4006⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z6022 u52 52) u68 68),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1765,(R Z7046 u75 75),Z1765,Z1765⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4654⟩,⟨⟨(R Z808 u78 78),(R Z6364 u28 28),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1977,(R Z7608 u108 108),Z1977,Z1977⟩,Z3231,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z6640 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u107 (R Z2238 u75 75) 107) u108 108),Z3609,(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5698 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1638,(R Z6822 u68 68),Z1638,Z1638⟩,Z2611,(R (R Z4073 u14 14) u78 78)⟩,⟨⟨Z557,(R Z6164 u52 52),Z557,Z557⟩,⟨Z1822,(R Z7141 u108 108),Z1822,Z1822⟩,(R u121 Z2953 121),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z859,Z6422,Z859,Z859⟩,⟨(R u71 Z2018 71),(R (R Z7759 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6694 u52 52) u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u46 Z2297 46),Z3689,(R (R Z5234 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1427,(R Z6741 u68 68),Z1427,Z1427⟩,(R Z2423 u43 43),Z3826⟩,⟨⟨(R u71 Z324 71),(R Z5864 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1706,(R (R Z6872 u52 52) u68 68),Z1706,Z1706⟩,Z2664,Z4322⟩,⟨⟨(R u7 Z707 7),Z6236,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1888,(R (R Z7213 u52 52) u75 75),Z1888,Z1888⟩,(R u57 Z3031 57),(R Z4864 u117 117)⟩,⟨⟨Z969,Z6492,Z969,Z969⟩,(R Z2082 u120 120),Z3443,(R (R Z5000 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5423,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1487,(R (R (R Z6760 u68 68) u75 75) u108 108),Z1487,Z1487⟩,(R (R Z2502 u108 108) u110 110),Z3875⟩,⟨⟨(R u1 Z398 1),(R (R Z5992 u28 28) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1752,Z6895,Z1752,Z1752⟩,(R u126 Z2815 126),Z4482⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),Z6304,(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨Z1931,(R Z7497 u108 108),Z1931,Z1931⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨Z1108,(R Z6596 u52 52),Z1108,Z1108⟩,Z2151,Z3522,(R (R (R Z5020 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5517 u32 32) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1579 u23 23),(R Z6799 u68 68),(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4024⟩,⟨⟨Z514,Z6030,Z514,Z514⟩,⟨(R Z1789 u43 43),(R Z7078 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R Z2877 u117 117) u127 127),Z4674⟩,⟨⟨(R u1 Z823 1),Z6380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z7616 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R Z1177 u88 88),Z6650,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2253,Z3620,(R (R (R Z5050 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z5716 u127 127),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R Z1653 u88 88),(R (R Z6843 u28 28) u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2634 u52 52),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z584,(R Z6180 u75 75),Z584,Z584⟩,⟨Z1829,Z7153,Z1829,Z1829⟩,(R u121 Z2957 121),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z897,Z6430,Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z7796 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372,(R (R (R Z4979 u14 14) u32 32) u78 78)⟩,⟨⟨Z1358,Z6708,Z1358,Z1358⟩,Z2308,Z3732,(R (R Z5245 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5321 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6745 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2432 107),Z3830⟩,⟨⟨(R u71 Z328 71),(R Z5956 u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1726,(R (R (R Z6879 u52 52) u68 68) u108 108),Z1726,Z1726⟩,Z2700,Z4362⟩,⟨⟨(R u7 Z719 7),(R Z6256 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1898,(R (R Z7261 u75 75) u108 108),Z1898,Z1898⟩,(R u121 Z3048 121),(R Z4903 u127 127)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),(R Z6550 u28 28),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,(R u121 (R u107 Z2112 107) 121),Z3470,(R (R Z5005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5441 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1498,(R Z6773 u68 68),Z1498,Z1498⟩,Z2507,Z3883⟩,⟨⟨(R u65 Z430 65),(R Z6002 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1757,(R Z6899 u52 52),Z1757,Z1757⟩,(R u56 Z2826 56),Z4494⟩,⟨⟨(R (R (R Z784 u8 8) u14 14) u32 32),Z6324,(R (R (R Z784 u8 8) u14 14) u32 32),(R (R (R Z784 u8 8) u14 14) u32 32)⟩,⟨Z1957,(R Z7548 u108 108),Z1957,Z1957⟩,(R u126 Z3199 126),(R (R (R Z4941 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1123 u88 88),(R Z6616 u108 108),(R Z1123 u88 88),(R Z1123 u88 88)⟩,(R (R Z2183 u108 108) u110 110),Z3568,(R (R Z5034 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5565 u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1584,(R Z6805 u68 68),Z1584,Z1584⟩,Z2592,(R Z4046 u127 127)⟩,⟨⟨(R Z519 u43 43),Z6068,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1796 107),Z7090,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u57 Z2940 57),(R (R (R Z4734 u14 14) u22 22) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z6394 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),(R (R Z7628 u52 52) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3320,(R (R Z4961 u14 14) u78 78)⟩,⟨⟨(R u57 Z1248 57),Z6664,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2259,Z3644,(R (R (R Z5195 u22 22) u32 32) u90 90)⟩⟩,⟨⟨⟨Z289,(R Z5734 u117 117),Z289,Z289⟩,⟨(R Z1658 u88 88),(R Z6849 u68 68),(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2643,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩,⟨⟨Z599,(R (R Z6196 u28 28) u75 75),Z599,Z599⟩,⟨(R Z1844 u52 52),(R Z7163 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2961 121),(R Z4789 u90 90)⟩,⟨⟨(R Z913 u84 84),Z6440,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 Z2044 56),(R Z7823 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3382,(R (R (R Z4984 u14 14) u32 32) u78 78)⟩,⟨⟨Z1368,(R (R Z6721 u28 28) u68 68),Z1368,Z1368⟩,(R Z2342 u110 110),Z3776,(R (R Z5257 u22 22) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19990 ok19990)
