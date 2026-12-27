import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159515197516) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 100064014712886) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 138004682702958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 206716307144792) (lf 855785095410728998) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7527046280383705464964) (lf 9150593950447406153752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1117004866230616140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973385241) (lf 828750301493461000) (lf 5973385241) (lf 5973385241)) (lf 3211559)) (node (node (lf 1499283) (lf 7527109346167288709164) (lf 1499283) (lf 1499283)) (node (lf 105565801365676) (lf 1130491476795719692) (lf 105565801365676) (lf 105565801365676)) (node (lf 7181475939) (lf 693631314334793740) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 87046201075363972919787536) (lf 13690945612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5704818755) (lf 134700912541728) (lf 5704818755) (lf 5704818755)) (node (lf 1941709) (lf 891794095449096212) (lf 1941709) (lf 1941709)) (lf 327691))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 1008908579568877626) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 1130534361507938372) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 104465953325118) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 14227767336) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 9150621011627589025888) (lf 12550856883) (lf 12550856883)) (node (lf 104576584816600607743361050) (lf 7231916385199915925512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309873)) (node (node (lf 88520954912905) (lf 8265096202707324796972) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405487) (lf 134699570298892) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382180388) (lf 882806691430170636) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3408231)) (node (node (lf 2885984291) (lf 15435874394) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 1130525563267301412) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 958547) (lf 6272631660065350516762) (lf 958547) (lf 958547)) (lf 12483387450))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1008911876090445888) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 138004682096720) (lf 6510223437) (lf 6510223437)) (node (lf 3252619) (lf 104459510874174) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 1116998268757737512) (lf 9731940489) (lf 9731940489)) (node (lf 12819308727) (lf 16845283408) (lf 12819308727) (lf 12819308727)) (node (lf 1826911) (lf 882780299661443080) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 2214813709) (lf 1116987274044571692) (lf 2214813709) (lf 2214813709)) (node (lf 175926222913568) (lf 134700107169812) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 693635712381304852) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 55528088969221) (lf 16643981418) (lf 55528088969221) (lf 55528088969221)) (node (lf 5973352517) (lf 1130525563401519142) (lf 5973352517) (lf 5973352517)) (node (lf 2056439) (lf 855785095008075808) (lf 2056439) (lf 2056439)) (lf 1032199))) (node (node (node (lf 106507) (lf 819738703521300504) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 954875279644983372) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 5903624711100845686792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3424537)) (node (node (lf 1728659) (lf 105564659515436) (lf 1728659) (lf 1728659)) (node (lf 32439015923739) (lf 1103489669972656136) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 1319071) (lf 123157785346106) (lf 1319071) (lf 1319071)) (node (lf 4765294659) (lf 137999044706330) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 828753600833699860) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 88859811120685952419553286) (lf 954863182601158710) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 1130512369932877872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 828759099465662500) (lf 2007253) (lf 2007253)) (lf 102263910547514)))) (node (node (node (node (lf 286739) (lf 116555346771979) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 864793390150582330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 138001460625470) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007723) (lf 101166210547750) (lf 1007723) (lf 1007723))) (node (node (lf 647185) (lf 819749693805658152) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 9150611997831264501844) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (lf 3457321)) (node (node (lf 18143619751945) (lf 837764095804915756) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 1130494775330652172) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 7010483400919983849484) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 106113677861009) (lf 13691076684) (lf 106113677861009) (lf 106113677861009)) (node (lf 5704818693) (lf 1130496975964553252) (lf 5704818693) (lf 5704818693)) (node (lf 15906480301) (lf 81369766690836) (lf 15906480301) (lf 15906480301)) (lf 11543085067))) (node (node (node (lf 1409359877) (lf 1117019160754192486) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 1116994970625966138) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 134703462678598) (lf 6375989319) (lf 6375989319)) (node (lf 1126034063100707004) (lf 107764488208452) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 927837191354318986) (lf 15435874344) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12550824083) (lf 1117018059967381604) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 855785093397463048) (lf 6241869901) (lf 6241869901)) (lf 3424567)) (node (node (lf 828750302635262088) (lf 1035922479141044268) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911309487) (lf 1103512759985618956) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676901) (lf 101164465717260) (lf 15906676901) (lf 15906676901)) (lf 3391851)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 828755800259641370) (lf 974899) (lf 974899)) (lf 14228217940))) (node (node (node (lf 7231862348606289805445) (lf 10201284632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 8412724209487914467392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 999906875724660804) (lf 3547567) (lf 3547567))) (node (node (lf 11879456905) (lf 1117009263874179112) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 1103463281693196296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 909801896888844296) (lf 69825498701903) (lf 69825498701903)) (lf 3522881)) (node (node (lf 1279072873855795220) (lf 116560447045686) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 106115691389089) (lf 1130534358286712852) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781959) (lf 828750302298767380) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 125905692565637) (lf 8264979114614571089974) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229060987322376) (lf 1130507971483648042) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2056419) (lf 101165807829024) (lf 2056419) (lf 2056419)) (lf 954863185889493046))) (node (node (node (lf 1155211) (lf 864774698452910104) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1117004865827717196) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 828743704423596040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244315)) (node (node (lf 5704458261) (lf 123156845821996) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 1130514566271811592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517712) (lf 666609716033650700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375445)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 1130493677161185312) (lf 6644392003) (lf 6644392003)) (node (lf 109412288176133265261609034) (lf 855785094202769428) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359103)) (node (node (lf 126455515504802) (lf 9150539923744552026166) (lf 126455515504802) (lf 126455515504802)) (node (lf 113263322349706) (lf 1130534360165761072) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 101166076330020) (lf 8523800679) (lf 8523800679)) (lf 105560230330379)))) (node (node (node (node (lf 1138821) (lf 125351037190155) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 8486421110491804434490) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 1103490773510832196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007725) (lf 91265371340838) (lf 1007725) (lf 1007725))) (node (node (lf 647215) (lf 94564040146984) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1035951066443415642) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 7231871349203642138632) (lf 51133398212635) (lf 51133398212635)) (lf 3260715)) (node (node (lf 1261056276323049492) (lf 864785693569187884) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 69823216705591) (lf 134702523580428) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 828752500785184780) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539297)) (node (node (lf 864779649745617040) (lf 123159530176596) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311491) (lf 1130507971080994852) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324271) (lf 6125039693076896153626) (lf 69826438324271) (lf 69826438324271)) (lf 1026915279751708683))) (node (node (node (lf 4630618117) (lf 136348771008632) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 918839884214009920) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 134703731048522) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 108863999901766) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473613) (lf 954863182198259752) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 137998105485324) (lf 65425170161703) (lf 65425170161703)) (node (lf 794717) (lf 101164197281800) (lf 794717) (lf 794717)) (lf 3440955)) (node (node (lf 6107389979) (lf 9150593961442522431532) (lf 6107389979) (lf 6107389979)) (node (lf 864796144299262110) (lf 1103472078591655956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365607) (lf 5903651739295679725588) (lf 61029808365607) (lf 61029808365607)) (lf 3539307)) (node (node (lf 11476983971) (lf 15033417824) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1103489671985922086) (lf 15503843527) (lf 15503843527)) (node (lf 811059) (lf 6125057710773940551712) (lf 811059) (lf 811059)) (lf 15301640203))) (node (node (node (lf 2751602697) (lf 10201415704) (lf 2751602697) (lf 2751602697)) (node (lf 3288719403) (lf 9150611986836148224064) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 6051162634893771505672) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 999907975236288582) (lf 3178765) (lf 3178765))) (node (node (lf 3422773267) (lf 1026943867054456872) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184537) (lf 1130491476527284232) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913153249393756454942) (lf 1071931485487562760) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 1130494776270176282) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 720657310145576980) (lf 1892581) (lf 1892581)) (lf 3473785)) (node (node (lf 125355399856260) (lf 864791190053584950) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1130514568553513002) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 8191237162221244547104) (lf 1859763) (lf 1859763)) (lf 1116992772475125814))) (node (node (node (lf 1155085) (lf 8265096191712208519192) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 9150593979034708475980) (lf 16040452267) (lf 16040452267)) (node (lf 1728711) (lf 666607517547266056) (lf 1728711) (lf 1728711)) (lf 3391773)) (node (node (lf 954846693886673028) (lf 136350985551916) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029098) (lf 137997836812296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 6051225687487578062860) (lf 123710025212065) (lf 123710025212065)) (lf 3490133)) (node (node (lf 1318945) (lf 12885639232) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1130500274231050272) (lf 15235326147) (lf 15235326147)) (node (lf 1941613) (lf 101165002588180) (lf 1941613) (lf 1941613)) (lf 3473791)) (node (node (lf 26940786663461) (lf 1116992771199811638) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 134703463465030) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712130743) (lf 891802891542118436) (lf 16712130743) (lf 16712130743)) (lf 112156226453515)))) (node (node (node (node (lf 1204363) (lf 8456454155) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 1026922976333479994) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 138001863278660) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 882802289357127728) (lf 2056413) (lf 2056413))) (node (node (lf 1433745) (lf 12214255656) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 126450951569498) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 7231889363602151653384) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 12416393365) (lf 8412634126500250615852) (lf 12416393365) (lf 12416393365)) (node (lf 96111964126363120197550110) (lf 1130511268005314572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604257418382426148) (lf 747674509863337996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381)) (node (node (lf 8265006124671624741008) (lf 136353669906516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840311429) (lf 1130514568150859812) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 7305631313796454940698) (lf 131407076245678) (lf 131407076245678)) (lf 12214255623))) (node (node (node (lf 11074084997) (lf 1008889885857480728) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 8486457142587358347328) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 16442392656) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544365527102) (lf 130854232637528) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5435957257) (lf 102260621656104) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759832092710) (lf 138001460928574) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 15101305045) (lf 855758701897170952) (lf 15101305045) (lf 15101305045)) (lf 3211583)) (node (node (lf 86871821664394) (lf 1026915281496997932) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356162593) (lf 134702523645972) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 828747003763834900) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 15235113123) (lf 15301853284) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 134701315129382) (lf 4765294601) (lf 4765294601)) (node (lf 2056437) (lf 8191093047033168429088) (lf 2056437) (lf 2056437)) (lf 868363))) (node (node (node (lf 83572548509828) (lf 7822239225953552613400) (lf 83572548509828) (lf 83572548509828)) (node (lf 3154468903) (lf 954875277229064268) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 7305541231908302716936) (lf 48933972254741) (lf 48933972254741)) (lf 3244303)) (node (node (lf 12013707411) (lf 8456585256) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 1130500272620437512) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321423) (lf 6124985642184786214924) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305052832) (lf 1130507970409906202) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16644882660) (lf 828752501322055700) (lf 16644882660) (lf 16644882660)) (lf 3219847)) (node (node (lf 56627600613411) (lf 7822338321638029361206) (lf 56627600613411) (lf 56627600613411)) (node (lf 99740291179273090748661770) (lf 1130525563669954602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 7305658340891777351716) (lf 958565) (lf 958565)) (lf 1026922976333217803))) (node (node (node (lf 112711552868493) (lf 83571340165144) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1026932873683042380) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 6493947543058389352456) (lf 6510288981) (lf 6510288981)) (lf 3178785)) (node (node (lf 116558434312324) (lf 8412535047308448284716) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227823600260169882) (lf 1103463281961631756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101313184) (lf 828747003226963980) (lf 15101313184) (lf 15101313184)) (lf 3440987)) (node (node (lf 6509830169) (lf 12885770304) (lf 6509830169) (lf 6509830169)) (node (lf 14161633475) (lf 1130511269347491872) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 7305793440084505690132) (lf 7315693645) (lf 7315693645)) (lf 83571339624459)) (node (node (lf 1333091880732508196) (lf 1008906380545622070) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928820162629) (lf 16845832272) (lf 59928820162629) (lf 59928820162629)) (node (lf 2039929) (lf 8781415882289246978086) (lf 2039929) (lf 2039929)) (lf 112157300195339))))) (node (node (node (node (node (lf 286725) (lf 116557561413716) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1116992771602710582) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 1130511271360757822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905708437688) (lf 882806693175001126) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 918828891648401546) (lf 1008889887871205400) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 116556688998484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865689) (lf 720650713075810312) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 1499295) (lf 7822257251347178405932) (lf 1499295) (lf 1499295)) (node (lf 1564735) (lf 1103472078054785036) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 6051252709085342334988) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 106113677910169) (lf 123158993305676) (lf 106113677910169) (lf 106113677910169)) (node (lf 5704884293) (lf 1130525562998865952) (lf 5704884293) (lf 5704884293)) (node (lf 1941677) (lf 891794095985967124) (lf 1941677) (lf 1941677)) (lf 1138728))) (node (node (node (lf 1597603) (lf 123153758814219) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1035930175990972474) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130514570432561222) (lf 5302214727) (lf 5302214727)) (node (lf 1941725) (lf 104465953390654) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 737320) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1035951068054077536) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 7305703361494888349704) (lf 1810525) (lf 1810525)) (lf 3326257)) (node (node (lf 101715631349909) (lf 954857686116761644) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 137998105182220) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789637) (lf 891813890684928012) (lf 15369789637) (lf 15369789637)) (lf 3424615)) (node (node (lf 2886000675) (lf 868442) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1103512761596231716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007735) (lf 6493992588950267789338) (lf 1007735) (lf 1007735)) (lf 12885426187))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1035933474257322048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 134705073340504) (lf 6510223377) (lf 6510223377)) (node (lf 3318163) (lf 891820483728162884) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 1026932871938015272) (lf 10805715085) (lf 10805715085)) (node (lf 12416639143) (lf 138003608412254) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034767) (lf 891787498379329544) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 6241394715) (lf 102266795671606) (lf 6241394715) (lf 6241394715)) (node (lf 106115691421873) (lf 137998642053140) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577847527) (lf 8191048004439824875540) (lf 16577847527) (lf 16577847527)) (lf 3473779)) (node (node (lf 10773096719422698307588) (lf 1032298) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436383241) (lf 1130534359494672422) (lf 5436383241) (lf 5436383241)) (node (lf 2023651) (lf 882806692772347936) (lf 2023651) (lf 2023651)) (lf 1032203))) (node (node (node (lf 221195) (lf 7527136356769936703512) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1008918473160212556) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 6051198663690790535176) (lf 117112149942421) (lf 117112149942421)) (lf 3490073)) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1130511267736879112) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (lf 3490125)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 137999044771866) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 765693306419363860) (lf 61030076801067) (lf 61030076801067)) (lf 3473789)) (node (node (lf 127005875298467) (lf 8265096208204882935862) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 1130514568956166192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 7305703376888051138596) (lf 8523817079) (lf 8523817079)) (lf 954868683447631936)))) (node (node (node (node (lf 548883) (lf 116556688949259) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 9150449853951027707962) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 138001460691006) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007707) (lf 855775194571587622) (lf 1007707) (lf 1007707))) (node (node (lf 385035) (lf 837764092583575592) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1117009263874359380) (lf 11879702701) (lf 11879702701)) (node (lf 8120901657) (lf 738665111048454152) (lf 8120901657) (lf 8120901657)) (lf 3522857)) (node (node (lf 48930482233365) (lf 9150422824656682041388) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211759) (lf 1130496974353940492) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7305631306099873546252) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 123705863905425) (lf 136353133035596) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042086981) (lf 1130500274499485732) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 999880487445594132) (lf 1957999) (lf 1957999)) (lf 11543863340))) (node (node (node (lf 2483101701) (lf 136348770959466) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 7822338327135587500096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 138001997561926) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227999) (lf 107764488273988) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187857) (lf 868392) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 1117018060370149476) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 761947) (lf 882806691161735176) (lf 761947) (lf 761947)) (lf 3522871)) (node (node (lf 1269787) (lf 94565114265644) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 1130534357749841932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369543845) (lf 855760900920426508) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 134702523793446) (lf 6912794691) (lf 6912794691)) (node (lf 1007715) (lf 855785094605422618) (lf 1007715) (lf 1007715)) (lf 737291))) (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (node (lf 8707709974640019669132) (lf 1008911876761583680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 5460866824533992112136) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 999906875724726340) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 116556688949288) (lf 11879587985) (lf 11879587985)) (node (lf 106115288719513) (lf 1130484879457419272) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701855) (lf 74772696924168) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 1279072873855795212) (lf 12214550582) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691323553) (lf 720660610626617370) (lf 106115691323553) (lf 106115691323553)) (node (lf 15503777959) (lf 7010483405318030360596) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 94569074278532) (lf 837769593363054646) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658411016) (lf 1103489672254357546) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2056403) (lf 101165807894560) (lf 2056403) (lf 2056403)) (lf 100064886997046))) (node (node (node (lf 1269899) (lf 9150449835259330035736) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 112158642487372) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 7231790284410349322248) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277083)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 134699301863432) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517664) (lf 666609716570521612) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391829)) (node (node (lf 1564831) (lf 12483280954) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1130494776672829472) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609002) (lf 882806691967041556) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707)) (node (node (lf 126456052375714) (lf 954863185017077814) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 134702926594110) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 7305793448880598712356) (lf 8523800631) (lf 8523800631)) (lf 105561572507659)))) (node (node (node (node (lf 1204357) (lf 126453166162010) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 8265096210403906191418) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097464460) (lf 1130512371275055172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 893021) (lf 792726998811541546) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 123152416637018) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905995) (lf 7305658325498614562824) (lf 52232909905995) (lf 52232909905995)) (lf 3309867)) (node (node (lf 10330573015638421438472) (lf 7822338316140471222316) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216705583) (lf 138001058463756) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 1008894837821472912) (lf 125358553464916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 1103489671851704356) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 6272613645666841002010) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94565113888779))) (node (node (node (lf 4630683653) (lf 774702701744554008) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 9150503900445091135552) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 138002265931850) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902529118) (lf 111063023091786) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5435957261) (lf 100061598367784) (lf 5435957261) (lf 5435957261)) (node (lf 1396149973036711974) (lf 137999045009434) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 6241820749) (lf 7231979435594699227144) (lf 6241820749) (lf 6241820749)) (lf 3473723)) (node (node (lf 50031738740763) (lf 1008900882987483180) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 1130493676355878932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 6051225691885624573972) (lf 65428391780391) (lf 65428391780391)) (lf 3211631)) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250626) (lf 1130511269750145062) (lf 126457663250626) (lf 126457663250626)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987)) (lf 15301959780))) (node (node (node (lf 2751668233) (lf 136349643374616) (lf 2751668233) (lf 2751668233)) (node (lf 3288719399) (lf 1116998268758081600) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 6124949611188743929864) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 1071965570347958342) (lf 3195149) (lf 3195149))) (node (node (lf 5570256915) (lf 1117015860944044072) (lf 5570256915) (lf 5570256915)) (node (lf 105565532897432) (lf 1130493675550572552) (lf 105565532897432) (lf 105565532897432)) (node (lf 105785658228184424664121374) (lf 5682263784414951669772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342663)) (node (node (lf 2214846491) (lf 12214681654) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1130496975293464602) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711999717) (lf 8191075026037589147668) (lf 16711999717) (lf 16711999717)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 8265006136212335362102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 134701583564842) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 87966836457504) (lf 1728691) (lf 1728691)) (lf 100064887291958))) (node (node (node (lf 5167751181) (lf 954846691000483864) (lf 5167751181) (lf 5167751181)) (node (lf 12819226791) (lf 1008918475173527628) (lf 12819226791) (lf 12819226791)) (node (lf 1827015) (lf 5903651732698609958920) (lf 1827015) (lf 1827015)) (lf 3440925)) (node (node (lf 116558434312338) (lf 11543756844) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029082) (lf 1103503963624030216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313244) (lf 6125012663782550487052) (lf 15101313244) (lf 15101313244)) (lf 3539285)) (node (node (lf 4362346527) (lf 123158187999296) (lf 4362346527) (lf 4362346527)) (node (lf 13624729795) (lf 134702523744288) (lf 13624729795) (lf 13624729795)) (node (lf 7315742821) (lf 999900282278887444) (lf 7315742821) (lf 7315742821)) (lf 3506559)) (node (node (lf 22542605918217) (lf 100064014581814) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 138001998348358) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023655) (lf 891802892078989348) (lf 2023655) (lf 2023655)) (lf 112159514902604)))) (node (node (node (node (lf 1335435) (lf 9329164378) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1035930175722438714) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 134703328460868) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 882802289893998640) (lf 2056381) (lf 2056381))) (node (node (lf 1695889) (lf 12482723880) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 126452293746778) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 765686708812726280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178801)) (node (node (lf 10805780617) (lf 918828889097732140) (lf 10805780617) (lf 10805780617)) (node (lf 96114251527134608856825886) (lf 1103490769752735756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13134568224772871192612) (lf 765688908372852748) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506533)) (node (node (lf 1008911880453030032) (lf 14228111444) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377182341) (lf 134701180911652) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958065) (lf 720660608143589402) (lf 1958065) (lf 1958065)) (lf 12214255627))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 954868681233039424) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 16845045840) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 102261695397928) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 138001863581764) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7305793433487435923464) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 102264984453258) (lf 1035922480751755308) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926223028272) (lf 1130507970007253012) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 7010456383720266088468) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 15435907174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352519) (lf 137999850012710) (lf 5973352519) (lf 5973352519)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267)) (lf 1138794))) (node (node (node (lf 9664798852) (lf 819738701105381400) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 8412670172889455689804) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 7453115184498247565320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260687)) (node (node (lf 14161191059) (lf 136347898544168) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261784) (lf 134702523547656) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (lf 3293515)) (node (node (lf 6375596059) (lf 112162668904506) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 1130511268944838682) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030211084363) (lf 7231862348601457147924) (lf 61030211084363) (lf 61030211084363)) (lf 3375485)) (node (node (lf 56628540153895) (lf 918834385582129206) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 1130534359763107882) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 747687704002871332) (lf 958549) (lf 958549)) (lf 102261695397895))) (node (node (node (lf 112711552835717) (lf 8412724187497681911832) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 1035940072937799756) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 6051252706886319079432) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 1253523) (lf 819749697295401004) (lf 1253523) (lf 1253523)) (node (lf 12953559227) (lf 1130484879725854732) (lf 12953559227) (lf 12953559227)) (node (lf 15101296800) (lf 7010456379322219577356) (lf 15101296800) (lf 15101296800)) (lf 3473755)) (node (node (lf 6509830161) (lf 136352327729216) (lf 6509830161) (lf 6509830161)) (node (lf 15235375299) (lf 1130512368859136032) (lf 15235375299) (lf 15235375299)) (node (lf 7315693613) (lf 7453367392674450538516) (lf 7315693613) (lf 7315693613)) (lf 94560953106439)) (node (node (lf 1333091880732508168) (lf 1026920777712959542) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535388872717) (lf 16443179096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 828759099599880230) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112159515033676))))) (node (node (node (node (node (lf 548869) (lf 1008922874092453972) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 864793389076840506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 1130512370872401982) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056315) (lf 891813892429758502) (lf 2056315) (lf 2056315))) (node (node (lf 918828891447050372) (lf 1026904286380720152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 9150593983432754987092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967257) (lf 828752500516749320) (lf 8120967257) (lf 8120967257)) (lf 3309863)) (node (node (lf 100066162573458) (lf 837764094731173932) (lf 100066162573458) (lf 100066162573458)) (node (lf 35738356244535) (lf 1130493675819008012) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459491) (lf 6125039685380314759180) (lf 7181459491) (lf 7181459491)) (lf 3342687)) (node (node (lf 123705863954585) (lf 125358016593996) (lf 123705863954585) (lf 123705863954585)) (node (lf 6778626117) (lf 1130534359092019232) (lf 6778626117) (lf 6778626117)) (node (lf 15906676941) (lf 909808493958610964) (lf 15906676941) (lf 15906676941)) (lf 126450682626059))) (node (node (node (lf 873787397950750852) (lf 125351439925259) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055082509) (lf 1035930177333149754) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 134703462613062) (lf 6375989323) (lf 6375989323)) (node (lf 1941693) (lf 891820490707484740) (lf 1941693) (lf 1941693))) (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1117015860944126048) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 792708306576998408) (lf 6510321755) (lf 6510321755)) (lf 3359031)) (node (node (lf 101715094446217) (lf 954857687458938924) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691372719) (lf 137998105247756) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789605) (lf 909828289194442764) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 3422904355) (lf 16643981402) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 1130534359360454692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974947) (lf 828752501724708890) (lf 974947) (lf 974947)) (lf 12886040640))) (node (node (node (lf 13221666949) (lf 112160387203096) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1116998268757950528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292496) (lf 138003608223832) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3449251) (lf 891820484265033796) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 1117004865827602472) (lf 11879456909) (lf 11879456909)) (node (lf 16577405111) (lf 138004682154094) (lf 16577405111) (lf 16577405111)) (node (lf 69825498701915) (lf 891787498916200456) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 1812111373) (lf 105565330604086) (lf 1812111373) (lf 1812111373)) (node (lf 106115691421857) (lf 134700107235348) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911047) (lf 6051252713483388846100) (lf 16040911047) (lf 16040911047)) (lf 3506547)) (node (node (lf 10773348923200854310916) (lf 16644030584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973254153) (lf 1130500274902138922) (lf 5973254153) (lf 5973254153)) (node (lf 2023635) (lf 891813892027105312) (lf 2023635) (lf 2023635)) (lf 1138814))) (node (node (node (lf 352267) (lf 7822284261949826400280) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1035940071327088716) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 6124985639985762959368) (lf 121510330671253) (lf 121510330671253)) (lf 3522841)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1103490769484300296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1130525562596212762) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 828759098391920660) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 127005875364007) (lf 8412670160794827784246) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263389532298) (lf 138000521101360) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147495) (lf 792723700276658212) (lf 8121147495) (lf 8121147495)) (lf 105559156588555)))) (node (node (node (node (lf 548899) (lf 116557561708628) (lf 548899) (lf 548899)) (node (lf 96218878664867) (lf 864793391492759610) (lf 96218878664867) (lf 96218878664867)) (node (lf 1062970472097464516) (lf 1130525565012131902) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007675) (lf 882796791798988838) (lf 1007675) (lf 1007675))) (node (node (lf 385031) (lf 864785690750451752) (lf 385031) (lf 385031)) (node (lf 12953460911) (lf 116556689129556) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189259) (lf 738665111585325064) (lf 52233044189259) (lf 52233044189259)) (lf 3162411)) (node (node (lf 48929945329673) (lf 837764097147093036) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211743) (lf 1130500272888872972) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 720652911562194956) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 123708011454617) (lf 13691240524) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943859833552900) (lf 134702523777060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438324327) (lf 999880487445659668) (lf 69826438324327) (lf 69826438324327)) (lf 819749699509993516))) (node (node (node (lf 1409392645) (lf 8456585227) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 8265060184905422045248) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1130525565549002822) (lf 7449862223) (lf 7449862223)) (node (lf 69826975227967) (lf 909835988728627270) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1140957193) (lf 16643981352) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 126452293779558) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 891813890416492552) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 3959676955) (lf 8412724198492798189612) (lf 3959676955) (lf 3959676955)) (node (lf 864796144299327662) (lf 1130488178797658132) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074083391570215076) (lf 7453376395475658784780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 12013838499) (lf 15033253984) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 138001058676774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007699) (lf 101165405241370) (lf 1007699) (lf 1007699)) (lf 1138778))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 9150593972437638709312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8781560015069509140550) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 7114276904) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1103466580228128776) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451407) (lf 999873890375827464) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 1279072873453092876) (lf 123157516910646) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115557171377) (lf 1130491477735243802) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7305631310497920057364) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 125355869642914) (lf 9150422830154240180278) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1130511270018580522) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 882793493264105504) (lf 2056371) (lf 2056371)) (lf 1008906381418037302))) (node (node (node (lf 1400971) (lf 864774699795087384) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8486511192379956658252) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326235)) (node (node (lf 117108257235077) (lf 126455380754476) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 137997836746760) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600452128) (lf 8191020978444014092300) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424597)) (node (node (lf 1826975) (lf 112163071557696) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 765699905435287584) (lf 13624713411) (lf 13624713411)) (node (lf 109412288167125515646877738) (lf 909828289731313684) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255)) (node (node (lf 126456052433063) (lf 1008906378532306998) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535388921925) (lf 138001461477438) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 882795692287361060) (lf 7986798647) (lf 7986798647)) (lf 105562445430848)))) (node (node (node (node (lf 1335429) (lf 7114276875) (lf 1335429) (lf 1335429)) (node (lf 837765199746654346) (lf 954865384040333370) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 1103492972534120516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1711434936395595868) (lf 101166478983210) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187979) (lf 1116987273641295912) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 123153758814298) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905947) (lf 747672310303211528) (lf 52232909905947) (lf 52232909905947)) (lf 3326251)) (node (node (lf 10805780629) (lf 918828888023990316) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 1130507969470382092) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930162274341) (lf 738667310608580620) (lf 59930162274341) (lf 59930162274341)) (lf 3391845)) (node (node (lf 1008911880453079192) (lf 126458065109076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377247941) (lf 1103490771363348516) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911055) (lf 828750302701420570) (lf 16040911055) (lf 16040911055)) (lf 94567328989228))) (node (node (node (lf 9463472261) (lf 10200875032) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 954868680159297600) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1130525565817438282) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544902529086) (lf 12348751952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731785) (lf 1116992771199516712) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 137999716098084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761941) (lf 7305766411889671651336) (lf 761941) (lf 761941)) (lf 3506491)) (node (node (lf 85232590957989897410068490) (lf 1026915280154820652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1130496974890811412) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 6125012668180596998164) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 15235080355) (lf 15301689444) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 1130512369261789222) (lf 5436399685) (lf 5436399685)) (node (lf 111830139851395718072385586) (lf 828752502127362080) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15435874315))) (node (node (node (lf 79790579942186610048679940) (lf 10201579544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 105561572851776) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 130849266401360) (lf 3162383) (lf 3162383))) (node (node (lf 1220755) (lf 1117019159478976552) (lf 1220755) (lf 1220755)) (node (lf 136352328261814) (lf 1130494775062216712) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 5903624713299868942348) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457353)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 1130500273828397082) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2040039) (lf 6125057704176870785044) (lf 2040039) (lf 2040039)) (lf 3539321)) (node (node (lf 125355869642884) (lf 864791191127326774) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 138000118448170) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 8781650066171335786528) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102260621656075))) (node (node (node (lf 81000834017446539126980612) (lf 9150539907251877609496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1026932872340865100) (lf 16040452263) (lf 16040452263)) (node (lf 2023623) (lf 6051225685288554807304) (lf 2023623) (lf 2023623)) (lf 3490077)) (node (node (lf 954846693886673028) (lf 6863008545114027376684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 1130525561388253192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 6272586616372495335436) (lf 123709958095008) (lf 123709958095008)) (lf 3359067)) (node (node (lf 6509830175) (lf 125357211287616) (lf 6509830175) (lf 6509830175)) (node (lf 14161600707) (lf 138001058627616) (lf 14161600707) (lf 14161600707)) (node (lf 7315742797) (lf 1071957876316946452) (lf 7315742797) (lf 7315742797)) (lf 3539327)) (node (node (lf 26940786663433) (lf 8412724203990356328502) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 138002266783818) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 90165859713060) (lf 16577781943) (lf 16577781943)) (lf 1008918476045942860)))) (node (node (node (node (lf 1597579) (lf 1026943867054456843) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 102261695660090) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130525565414785092) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 96762929479728) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 12885426216) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 8456585306) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961242) (lf 8781415865796572561416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211569)) (node (node (lf 12416458905) (lf 9150503889449974857772) (lf 12416458905) (lf 12416458905)) (node (lf 96114251522628260181950494) (lf 1130512367516958732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604253569890156580) (lf 792710506137124876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539301)) (node (node (lf 1335331) (lf 15033172058) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 137999715794980) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15973843120) (lf 720660608680460314) (lf 15973843120) (lf 15973843120)) (lf 12214951990))) (node (node (node (lf 10000375941) (lf 7822194189957278826520) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 9150539929242110165056) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465229) (lf 138003608223824) (lf 5436465229) (lf 5436465229)) (node (lf 3195139) (lf 882809985938522174) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 1116994970222805032) (lf 5436088337) (lf 5436088337)) (node (lf 12416639155) (lf 138001997799494) (lf 12416639155) (lf 12416639155)) (node (lf 14832804045) (lf 7453367386077380771848) (lf 14832804045) (lf 14832804045)) (lf 3277119)) (node (node (lf 837756402512576650) (lf 1116987273641803820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 1130511268542185492) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911075) (lf 7305604288900155785236) (lf 16040911075) (lf 16040911075)) (lf 3359091)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 134701315194918) (lf 5436399625) (lf 5436399625)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251)) (lf 16643981323))) (node (node (node (lf 10201669764) (lf 8264961083723387158552) (lf 10201669764) (lf 10201669764)) (node (lf 7449468971) (lf 8486457149184428113996) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 630578719991365640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293455)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 138001058430984) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 6493920523659648335884) (lf 123160269275294) (lf 123160269275294)) (lf 3342667)) (node (node (lf 6375858207) (lf 116560715481146) (lf 6375858207) (lf 6375858207)) (node (lf 869298094524989600) (lf 1130512368456482842) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030211084331) (lf 738671708655091732) (lf 61030211084331) (lf 61030211084331)) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 8265060179407863906358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 138001058758704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 765702102512386084) (lf 2040053) (lf 2040053)) (lf 102261695397899))) (node (node (node (lf 774698310208405636) (lf 8486511163792654336024) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 1117004865827848268) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332377) (lf 6125039683181291503624) (lf 53332287332377) (lf 53332287332377)) (lf 3227941)) (node (node (lf 1302681) (lf 819749698637578284) (lf 1302681) (lf 1302681)) (node (lf 12685107373) (lf 1130488178260787212) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 6510092321) (lf 12885934144) (lf 6510092321) (lf 6510092321)) (node (lf 8338874188302428700867) (lf 1130514567882424352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 882786896194338836) (lf 7315497005) (lf 7315497005)) (lf 94567328481320)) (node (node (lf 1333091880732491784) (lf 1026920779055136822) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 59928551661581) (lf 16845832280) (lf 59928551661581) (lf 59928551661581)) (node (lf 206716307161204) (lf 7305703377987562766374) (lf 206716307161204) (lf 206716307161204)) (lf 1117004865827602439))))) (node (node (node (node (node (lf 548871) (lf 1026937269984591883) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 8265006138411358617658) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 101166210482214) (lf 1040507) (lf 1040507))) (node (node (lf 253969) (lf 11543085096) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 1008922873220038740) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510288921) (lf 7231862342004387381256) (lf 6510288921) (lf 6510288921)) (lf 3408169)) (node (node (lf 1253401) (lf 8264979109117012951084) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 1103473177566429196) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3375457)) (node (node (lf 123708011454623) (lf 126457528238156) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 1103473179177041956) (lf 6778691653) (lf 6778691653)) (node (lf 15906676909) (lf 909808494495481876) (lf 15906676909) (lf 15906676909)) (lf 136348770959400))) (node (node (node (lf 872488965) (lf 125352782102539) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 102263037968442) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731147) (lf 138001997496390) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 909834889216999492) (lf 1810621) (lf 1810621))) (node (node (lf 1695919) (lf 15301640232) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 1117015861346893920) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 792708307113869320) (lf 6241869909) (lf 6241869909)) (lf 3408183)) (node (node (lf 101715631349897) (lf 1008900880974168108) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691372703) (lf 1130525561656688652) (lf 106115691372703) (lf 106115691372703)) (node (lf 125909316706469) (lf 101164465651724) (lf 125909316706469) (lf 125909316706469)) (lf 3359083)) (node (node (lf 6644129827) (lf 1032282) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839556) (lf 1130496976098770982) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931)) (lf 13691347020))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 105561572720704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 138004682096728) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 107758045757508) (lf 3514795) (lf 3514795))) (node (node (lf 10805715081) (lf 116555346772008) (lf 10805715081) (lf 10805715081)) (node (lf 12819292327) (lf 1130480481410842632) (lf 12819292327) (lf 12819292327)) (node (lf 53332690034719) (lf 8781541966586139164680) (lf 53332690034719) (lf 53332690034719)) (lf 3506497)) (node (node (lf 2214764557) (lf 112162400469046) (lf 2214764557) (lf 2214764557)) (node (lf 106115691389105) (lf 1130525562193559572) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 6125039689778361270292) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 125905692565667) (lf 837769592289312822) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352457) (lf 138001058709546) (lf 5973352457) (lf 5973352457)) (node (lf 2023603) (lf 909828290536620064) (lf 2023603) (lf 2023603)) (lf 864791193341919286))) (node (node (node (lf 614411) (lf 8412580072309605793816) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 112157300310092) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 6493920521460625080328) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195163)) (node (node (lf 5704425491) (lf 11543461932) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957843482) (lf 1130512367248523272) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 1302683) (lf 12483117114) (lf 1302683) (lf 1302683)) (node (lf 5570650179) (lf 1130534358689366042) (lf 5570650179) (lf 5570650179)) (node (lf 58830516477995) (lf 792714904183635988) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 100067236438178) (lf 954863183674900534) (lf 100067236438178) (lf 100067236438178)) (node (lf 112163810721930) (lf 1130525564072607792) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147447) (lf 101166076264484) (lf 8121147447) (lf 8121147447)) (lf 105562445135936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229530) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 918836584605384762) (lf 102816082665643) (lf 102816082665643)) (node (lf 990904631520952460) (lf 1130534361105285182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056379) (lf 882796792335859750) (lf 2056379) (lf 2056379))) (node (node (lf 385055) (lf 918828887084204072) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 1117009264277127252) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189211) (lf 828753600028393480) (lf 52233044189211) (lf 52233044189211)) (lf 3195179)) (node (node (lf 48930482233353) (lf 7527136367765052981292) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956087) (lf 101164465954828) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 720652912099065868) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 123708011454609) (lf 14227816532) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 138001058660388) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833839) (lf 6051252716781923729434) (lf 61030076833839) (lf 61030076833839)) (lf 918828891312324652))) (node (node (node (lf 2483134469) (lf 9329164394) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 8486421113790339317824) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130534361642156102) (lf 13893198023) (lf 13893198023)) (node (lf 69826975096895) (lf 108863999836230) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214731789) (lf 1032232) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 136347898544234) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321741) (lf 101164197216264) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 6107127827) (lf 1008900881645305900) (lf 6107127827) (lf 6107127827)) (node (lf 864796144299327646) (lf 1130491477332590612) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892455) (lf 909804096448970764) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1130507971215212582) (lf 15503777987) (lf 15503777987)) (node (lf 811091) (lf 855768597501820954) (lf 811091) (lf 811091)) (lf 15033524320))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1008911878103760960) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 108857557385286) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 8456454184) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297241) (lf 1130488177992351752) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451359) (lf 1071931485487497224) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 1279072873855746060) (lf 125356540198966) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 106115557171361) (lf 1130493676758532122) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 720657309608706068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 837769594705231926) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1130512369530224682) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 882793493800976416) (lf 1859795) (lf 1859795)) (lf 100064887128118))) (node (node (node (lf 1663115) (lf 954846689926742040) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1008918473831350348) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 666607517010395144) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375389)) (node (node (lf 83572884127876) (lf 11543593004) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 134699301928968) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944727638820388896) (lf 8781316788803793485836) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473749)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1130496975696117792) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176132714901618730) (lf 101165002522644) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441023)) (node (node (lf 1035927981531652258) (lf 1026920777310224438) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140427) (lf 134703329247300) (lf 51132727140427) (lf 51132727140427)) (node (lf 2040055) (lf 882795692824231972) (lf 2040055) (lf 2040055)) (lf 954875280517398604)))) (node (node (node (node (lf 1597573) (lf 9329000538) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 1008908577555562554) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097415308) (lf 134703328395332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056429) (lf 855780692129726512) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 94566456066088) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1117018059967332442) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 747672310840082440) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 10268876937) (lf 8265060173910305767468) (lf 10268876937) (lf 10268876937)) (node (lf 69823216672799) (lf 1103489670241091596) (lf 69823216672799) (lf 69823216672799)) (node (lf 13134604257418382426180) (lf 828753600296828940) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613)) (node (node (lf 1008911880453079184) (lf 14227947604) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 1130512369127571492) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023)) (lf 94567329153068))) (node (node (node (lf 10000343173) (lf 864774695634141208) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 8265096213702441074752) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1130534361910591562) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902398014) (lf 122058139484248) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288473609) (lf 954865381221548072) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092722) (lf 138000521404464) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 761933) (lf 855758701360300040) (lf 761933) (lf 761933)) (lf 3522875)) (node (node (lf 102815008776339) (lf 9150611975841031946284) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 1130500273425743892) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 6272586620770541846548) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 12013887651) (lf 136354743648356) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1130514568285077542) (lf 5973270597) (lf 5973270597)) (node (lf 2023669) (lf 738678305724858400) (lf 2023669) (lf 2023669)) (lf 868359))) (node (node (node (lf 83572548509828) (lf 7527091320773662916632) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449485359) (lf 1116998269160849472) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 1071978764487606352) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 136347495776296) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 1130496974085505032) (lf 136351858475160) (lf 136351858475160)) (node (lf 12913288357382577569822) (lf 6051198665889813790732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490121)) (node (node (lf 6375612447) (lf 12214845494) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118368) (lf 138001058578458) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2040037) (lf 6493992585651732906004) (lf 2040037) (lf 2040037)) (lf 3187075)) (node (node (lf 1368103) (lf 9150449851752004452406) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 138000118513706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 828753601907441700) (lf 991349) (lf 991349)) (lf 102263910252602))) (node (node (node (lf 95117487743109) (lf 954846692342661144) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104774) (lf 6125012661583527231496) (lf 135254830104774) (lf 135254830104774)) (lf 3522845)) (node (node (lf 116558232961156) (lf 7527091331768779194412) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224218816401005428890) (lf 1130534357481406472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958095008) (lf 6493947545257412608012) (lf 123709958095008) (lf 123709958095008)) (lf 3391835)) (node (node (lf 4362346521) (lf 126456722931776) (lf 4362346521) (lf 4362346521)) (node (lf 15235342531) (lf 1130507970812559392) (lf 15235342531) (lf 15235342531)) (node (lf 7315742765) (lf 855765298966937620) (lf 7315742765) (lf 7315742765)) (lf 1008889888743620632)) (node (node (lf 26940786647049) (lf 9150593966940080570422) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 16443179088) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023607) (lf 828755801064947750) (lf 2023607) (lf 2023607)) (lf 1026932871938015243)))) (node (node (node (node (lf 1335443) (lf 123152416636939) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 102263037837370) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1103512763743715396) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 882809992917844030) (lf 2007261) (lf 2007261))) (node (node (lf 1433739) (lf 13690830888) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 136347898544218) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357895706) (lf 828759097586614280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244337)) (node (node (lf 12416393353) (lf 918828890439909420) (lf 12416393353) (lf 12416393353)) (node (lf 106115691405495) (lf 1130514566540247052) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076771388835266596) (lf 855785093665898508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 2617548835) (lf 15301640282) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 134701180977188) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 958563) (lf 6125057707475405668378) (lf 958563) (lf 958563)) (lf 12482723851))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 954868682575216704) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 134706147213392) (lf 6510223439) (lf 6510223439)) (node (lf 3227907) (lf 891817185193279550) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 1008911876090232872) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 138002266234954) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160135106764) (lf 882780299124572168) (lf 123160135106764) (lf 123160135106764)) (lf 3350935)) (node (node (lf 2214813717) (lf 94566456573996) (lf 2214813717) (lf 2214813717)) (node (lf 1441187619047604256) (lf 1130512368053829652) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007367) (lf 693635711844433940) (lf 15504007367) (lf 15504007367)) (lf 3391859)) (node (node (lf 55528357437477) (lf 15436071014) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270537) (lf 137999850078246) (lf 5973270537) (lf 5973270537)) (node (lf 2007219) (lf 747685504979615776) (lf 2007219) (lf 2007219)) (lf 16644137080))) (node (node (node (lf 10201727113) (lf 8412535036313332006936) (lf 10201727113) (lf 10201727113)) (node (lf 4228243495) (lf 954875278302806092) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 5682263782215928414216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326223)) (node (node (lf 1466515) (lf 102266124582956) (lf 1466515) (lf 1466515)) (node (lf 34638576050203) (lf 1130507969201946632) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 10805829787) (lf 12482986042) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1130514567479771162) (lf 1597507) (lf 1597507)) (node (lf 59930565173291) (lf 6494001592850987663380) (lf 59930565173291) (lf 59930565173291)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 9150503894947532996662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 1130507971886301232) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 8781415881189735350308) (lf 2007269) (lf 2007269)) (lf 102263910383674))) (node (node (node (lf 918813498284261508) (lf 1008889886529028120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 112158642618444) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901717) (lf 6493974564656153624584) (lf 8120901717) (lf 8120901717)) (lf 3162407)) (node (node (lf 1499289) (lf 7084387488397454164012) (lf 1499289) (lf 1499289)) (node (lf 12953559213) (lf 720652914045222924) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 693631313797922828) (lf 6913040483) (lf 6913040483)) (lf 3539291)) (node (node (lf 53330676293657) (lf 116561923440716) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 137999447359520) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 882786896731209748) (lf 1941733) (lf 1941733)) (lf 327687)) (node (node (lf 1400875) (lf 1035927978309894198) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 138003608961118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1693419988264583256) (lf 792724799788285990) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1117004867103031372))))))
set_option maxRecDepth 524288 in
private def p30316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a477d4be9806a01f22a9c7350cd50cbe30d86170c1e154c79a8069065e2fa41398c01048a06c410c4c0197d23bfc6004f0f8a5e0eb277fc60f068e0afc1964be9865e2e9479a8eff17862fa40f98af7180200d4785c11f00ad2fa61978ba51786067c02685530436186c30b860f1e1e021c04781511e162e147948be9048a09bc19a83311e470ab419b8f369e373a741404f0f865e2e945e1819f009a3cd40348eff0aa6183c7878be904d208cc5ed806504b23c8c78d8335055a077434187470cb202a420c80929e37154c79a823317b60964032804d0c1e05bc6248ef10126196432086831e0e0ab478d4f239e1e2fa47948f179e2e2e1278dcf1b06593c3e1978ba51786067c79a80690aa6086c30d86170c1e09e4122826f0432007c7918b6700c63c3c78280bb170a3c946004f0f84de3cd40348eff08323bc4054816f18913c16129804d0c1e024c7818659066e19041968683055a0772197c16b0c1e0cbc77cc2730d570b1c19a432f98020cbc7878b84865f3cd42a9823b17d208d45ed8bc3009a1aac12880650436183c785832f065a0cdc7824ee39dc619fa355cf0d16ce3cd42a9823b17d200fc77f86ab178607d457b8c0100ae3a040928ef917091aae13981a90d56079a79bc2811d3a077279acb2b0aa63ccc7948b851e6e05a479a4f378aa63ccc134860f1e360cc279ac14116cd3cce30d86170c1e0924126806d04de3cba77fc5530c36185c3078095012e0264198828f1dfe0924798c24d1e5f06ac10c4eff8aa6183c04b809906620a3c5f483371dee026c04a821b0c3601e406180c107ca31045c2835d15ee30dc78582bf0096019c5e1825303ea3bfa796c0930cce3cae3ac86569e53058c307826906960cc22a9c55318013bce30d860f1de53bf677e814100d22caa790c33504d20d722a9c60f1e42154c5f4834706623c9e04b82969e4b183c0b183490661154e78c8bdb0aa608745d2821f165600fc034807d05823bda791c1691dcd3c862a98f1917b6026404f826917d2087410f8ba516563c7e01f807c9e3b03540824ee38eae19322a9cf1f18020d1c5f4816b1dc6154c30781cd174a07c45e18f1d057e0cd278fc16b0c1e0cc478ecee30aa609cc1348bc317d207c40e68ba49e370d1c6004f198c1e075603681d49e2f02f46204e8d80de3a3278ac6430d093c4e3b687298ebe1ca2782ceff18813b8e307888b0efa22440b58f051dc53c4634280930c861972782c60f1e0907561378214839b073400a81d49e1f183c160834906593c363078f089e170544307815316ce3c260358f049e0f068c0ee4f0581ba04f2781c2811e03024c34d87570ca93bfe05f82810d3618ec32a8093083610745624efd827e05045a48b2b1df700f403e4ef188521094562cc2f1d4630da2a9c553065e3bdc562860506063bec139826917862fa477888951cc6225a778c1f515ee3bc402d4efb865e183c0b583349df304fc5a44ef78c1e3bd604b8099066920ce13981a903cd154e307832f065a154c77a80151de207ac57b8bc318020b441a38349188e2fa45c2810f03ea20ca77ac60f065e0cb477b8c0105a20d1c1a48c4703962fa45c281a91dea01745e181f515ed3bde307832d174a300416883470692311c5f48b851dea07dc02e8af69deb20cc02e810f15ed3bce04c80c906ba0cc2778c6170b9216e401c803b0a593bbe2f18edd0c693bb600b802303953bae2f48ee98c6a192e3b4864b0eb71d6c30a4ee78c1e3b96035813c9dc704c45b34e638bc6398a355c2bf18010cbe1608c00865b0cbc051832c8c9319243554ee18bc2180a76fc1b3036a175276ec7690c961d242fd4ec589623b1276dc5e50bf53b6609881489daf178c76446458e9a1914362833a9d9718542768ecb0eb90b362f885dd059a180a76ace9100493b4e2f586369da3192c360833c9d9f0cf415b8ecd8d821a963b586a49d971d7c3844ec98c0e18da763c5d70bce17f2762c17909d51d063a085b48ddb19cc331c74f0dd9191e32386629d87010c0e74ec18dfa1c3c35a4ebf8dd21bd63b586f49d7b1bd43b587489d77032c14b4eb98c8a1aa415b4eb78c1e0bcc17a82a704253ad614a828d01513ace13682129d6312f42c2839508193abe2748ead8e9a1d3c3854eab802600841cf4ea9835a06ac74d4ea785e63a6c03681ab04de084a752c0c900ad0f861b983e09d4701bc217837307d13a8608a8e9f81aa03ba74ec67f0eae1a6a17bc60f05fa0bda74dc60f05ed3a6617f86288a93026c05281928a7f0ecc29f85490ba93a5e05080249d2b17642908e938c2a1c5c3a787609d2306b40d785d49d1f01bc57a8e8d88620fa2745c0c702c2046c0c84e89887202a2743c4bb08253a1620d84449d07031c0b0811b03253a06063812700ad066e25d8416832b066c04b81949cff028c0cb4e7d8c1e289a73dc0c900b50f86037842f07c139e6574849715e939de0b2819309e218a273ac61506761d743af86c29ce7126c30a86f51ce31dac3ad4e6f84e20852736c5d70bfa1464735c74b0e2b1d7c38a46978c2a1a5c39d87629cd312ec3144e678c1612a41e884a09ccb129424e4e638bfa18d4730c7491cbf1dac3b440e381c604e272ec5d7090a18022ffc5d70bce17fa72dc44d089e009272cc60d05360c1417141ef836209b40f741f983b607e22fdc5d70bf5) (ReplayFast.packedGroup 6 0x2a741ed83dd05c218ac0a150298c0a183c31882df143e0c745138497092a123c2b1855d176e2afc158c2b1055e192a811c60f20462dda813c565143940960b08ff4a0472df416f8565092e2872788cf1103bd050e2be836706d2050c32541e19d3a0782810c56517913fc6130804b016e3fc278fc21d162a3c7c5c8501f84a6029405185990a5e077c74ece9d050d407610c8b6ea0371d7c80cc73f0b69405e0d182df202b086c10249c78c1e271c182830f143d274630789d1148e0c44502501384363bea808c04b03e600ac02a500f85be0c624eac0a3013a183c0ce81a313a940361e38c0aa01714bc2cc500997b63f345d2500784b609445ef5005814a028c2118427185a31242a6c54d0b31400e2b28c34a003098c5ed4fff86720a1a7fec0a501463fee2a385989e7710b477849f39e7607824e3c60f13e60c244e34ff996fa3a8c5bd4ff78e6a1af27fac0b51fe702e45bf4ff181263fbe32a87570d360a1a7f6c21b052d3fae21280929397272c5044f2b801e024c795863c9fd31c0c3494f2f8c1e2e2c5e2806d1e5d3e8e1608fa29fcf3f9c5b34fcd83563f327f3c2df17b51b363a386cc9fcb06ac1244fe381aa3e027f0c0690c1e08cc10a4fdf87d601fa7eecf5901253f6e01f82350356072a7ecc7591faf195c0494fd586a60b6a7e9cbc505be2f7a7e8c06d1d493f3e7dc8340962705047dd8b129f9b183c036822f042d3f2e1488248966f051458a4029804e00a45998afb1f762cda7e4c14116113f1e16f82049f8b09a41984fc380ca08127d0c5d71f413ede7cb8b2c9f6b09f41a04f7f86120cea768c61b0c2e183c126824b04ca0862752c60f1f691abe3af86ae8d231cd43484b2d9efe22ac7db8b55165a2b3c0fa8ed116ad2cb67e18ea51f162cb27e1c0ff1efd3ede7528b2d1f6e00dc0648fbf822e015a7dbcacf1f7e28047db4fbd8522072a7dbcfbf1d4a2cb47d480d511563edc5a881f31f793efe7df860f04d23f060b583309f7f3a945968f7f115617342e08fb705922d440f980d502323ef65a7804301dd3ede7bf82c316ad3a967528b57023a3edc5aa80e516ae3dfc5978fbb169e0b0c7528b5711562d440f9811f159d3ede5a68f7f1d4a2d5c165897906723eda7ddc069018a08ec78f4fb98e9a1b12752cea51efe183c4b389c312f22d5c1848fb785822d62752cf7f11562d5c4288ea5169e3edc1a98b4d02162d8a7dbcb5503e23b461618b509d4b3edc5678b5701ca3b447524fb5836209b410c4ea58c363ed47408ea506b13ede7bf8b57115621440848b4d05860d4c5a881f516a93ed607286190b72172c023846d1f67214407489969f63099c0f34faf8bfa3eb630a874b0ebe1d72344c73b0d113eae2e08fa58b9611da7bfc9531f4a3dfc18889c29f53186c08c811506ad3e9e75684ea9f4b183c4b34f7f8c1e3dfc4b34fa38c1e0d1c1964f7f9efe254a7d0c5e30bf93e7e27d84dc9f3b152c0f646f78ebe1bda7bfc9c31f3a18147bf86a69f3b0a6c2f582b69eff1d7c3578f909da32cb41a48b4d02122b3c01c8f7e8d5b3b44356474d8e9e1d327cdc65d012539f67cb8b5894ab3e5c5ab46eb8ebe1baa4eac2191791272e19b860f13aa272c73e4a01868e2d5a4eac9d5060a0c4452a49d594020c244ea49cb861e272a7cccf07061e0a1a7cbc1671e193e4614d831105c93e360618c008ed31dac3b48ed69efb2d4c2b28b5e8ef71dec7be4ef3812e031c779477b9f1a09e430d860f04ee05ac198835d1f221dec5d681f103ea2e3c56e8f9580723d3e08d805c9cf339e4567477b9e3205ac13b860f1f1a3e447868f391f1e186c13c833106ba0cdc44b888b11221df43bd8f950b3202a429780ab031e3d3c26e84cd02622d927cac419086610e47c98f03017e30f4619849716c13e4e09984cf16c93e46307827702d61aaa7c7c25104a62e9a7c6c2791e8209dc7c14f8b806e01727b7c429084a3dba7c1c60f02d63e0a7c4c0c117d13bee04b809d1df52cbe5978f8915f604fc57e4f89828e05045964f878c1e0cd416583309f0305ac7c04f858b3210643504f8385820cd27c0c2c102093dfe08f82c11dee015a7bec2791e813dd60498f2b0d1d1a363ab868c9ec73dd47b18b0a9ef7030402b464197a23a8c5e7463b809a095c04986590c821a0c32a863b0d363dea782c06d04de183c10a8219043606747824f7b8c1e3c1c156832d066e0a1a7bccf3b1e0d3dde0f881f515a53dd6112821f17112cbe5808b2f028a2d327b9c13f16693dc65748ea315cd3dbe5db8ea317693db605f80929ed71dac3564f69814a0cd27b3cea3184d3d9605d80b715a13d8e10e8b049e032edc29a8c228ca71d643294e719e020a0a39ec2ad1e0d192e2da86151ce21cf231bc64b0c6d3d862eb864b1dad3d7e613847318793d7658e8473164d3d6e3ac868e9e773cec3414f598caa1d5c3284be980d22fa27abc4270856308a7aac65901253d4e3a386ce9e9f05ac786860f06620cd419b82ad050e1a6c31d86550cfe024c0f08f4e9ea301340278bb49e9f04cc5a84f4d8a6a0d941d64f4b803e08627a4cbe31d462f827a3c56506ca125c1ee4f459d4630b27a1cb5d1d462d7a7a0c6170b393cfe0a08b0c9e7b05045b74f3b8e8e1962350c0930cba0a14321c6430d413ce6031806516a53cd605f80b715d93c962c688ec9803)) (q (ReplayFast.packedGroup 6 0x3d1e30c860f02fa13d45104c03980a30347518497180d16e6320849717b1000e00185b896932f2412e8c0e8007000c81e8f6f1f2e050c7e88f3902a2012c0b58ffd1792303c12e80930cae1d6436c8b491e8e301a5a4c003014a02741f483b906da300a59ec63109ad000e2dc8161000516e67b78f97014a0274821903b07d1000e7cb81431fa23ce481e815100963dbc80080930cae1d643478667012e027400185b9165e2c6416f83b9026a00240678205167a086c020807c96333dcc5b745b980063e5c0a18fd11e7240f40a8804b1ede400404986570eb21a3c3338ff3012e02742dc82df208e04d45a480091632081410d807d077a2c8a2dcc14300533f441de8bd480073e5c0a18fd11e7240f40a8804b1ede400404986570eb21a3c7f982790262411c5a485b9000600ac0148b89160a404c10245b98c3216e480ac16d09ed16e60b685b896f3068480a4b4982822dbc5b481a1044608122dccf6f207a3e5c0a18fd11e7205440259001012604c409786570eb21a3c31e80a5013a18642dc86170b962de409f81411692035458c90492096119c1c783e9004a104c0ce8efb001e086c1b2820517a1412e06a80f69693183c5a18b49168e13943188a20a093029404b809d07ca01fc58f8497164d2c66022803d07722c625bcc1431fa23dbc18180a5013a2e145b78b830772408c5bc836d07d1411e0a18f97014606a47dd81e9165e010c822c55103a1410e0a18fd11f2e41067db8f7d16cd0f762b283dca003096c800503f82822c9a81ecf6f206f10ac20e8c40a06b3bfc5ff4f3f9e7e2dc2815c1a7034a15f432543d584b60b7c005800d026a0f54105501d9d4630d27abcf57185e108c61b4ffd82da30327fcc655012523fe19c82df11fd3fce7a08f6f9ffa050a797d00704aa2f224eac0931ce219543ab869b1ffe2f2410e8b9082873e5c0a880a3013a012c30d86190c1e05b40b581611e5e27545a88b6b175e2f047b78063016a050c1ac8ba906721a8410d8215174e13dc5dd8fef85be139450341438b36050a4eac0a3028605840b6809d0096183c4ea8fef170602d4815859b17ce0ce480f819d034608645ec4fef9e5e029405181430b3214bc0b08f9702a20274025860f20563fbc5a680b51e863fc410c8023033a0fa4788806716bd3fc679c8b5303463c427a1c42508523d0a7f7d02b1e5e029405181430b3214bc0b081510096018c7f78ff11fe63c4421284291ff13fc6051809d0c1e06740d1901c9fdf02d4031902b13aa3cbc0a181510096166c81a8ff101260ce47f75035814a028c2cc809d0c1e109421490310672407c0ce81a304321902818c54517c140ae0fa8ff0a04b166c5aa4ff1814a028c0a185990b3615145f083bd17c93f2616f8a1693ab3cbc05280a302861664297816102d605b40a8804b1cfa2ddc4ea8c0d00c602d47e48f1103ea166c5ef4fc9884a10a46038ea318093cbe051816102d63cbc12f825304b239f45bb8bc9206a2f7a797c0a302c205ac7cb8b5116d62ebc12d8255174e2ea47f08fc8828705ac0a18ef19de209841318bae9de32f0c12f8c0e828740940b0816b02da3e5c0a880a3013a012c307814317862d9c5c28c0f18923bc403180930caa1d5c3268f2f17b608640d58ba52022043c6234f2f9f2e2d9c031815100963bc404986570eb21a3c04b82df03461fae102821b1df9050e812816b02da3e5c0a18bc1181a2d943f58bd905be3cbc213842b1e8b3d1461a4f2f8fd62f640d18f9716ca018c0a880a5013a012c04986570eb21a3c1058565186a3a8c60ec3e9185a0db41dc8c1c8fd73e5c5b2806302a20294051809d0096183c10c8023033a06ac1f48ba1186a07cc2138f110a5e14d41d98c2c828740940b0816b0c3640c41ac81430fd640ac7978b6b175e2edc5d48631206d3cbe051903d1fe207d40f98f2ea07b186c0b5816106b2028c04e860f033a067c4ea82191e5e18c45b78bd1206f0ce424b8a469fe310b40a8804b00c6024c32c87470d0619543ab869b0c3605ac0b0835903ba0ab481e8631206e3fc45be8497138d40f6051809d0c1e2f245ef821504360a0a81bc6311fe20ce481b89c69fe3018c2168a471fe240de24b8be28fd7186c0b5816106b210b47cb815116a22d645a68b550c6207d419c87eb1fe1050e0b58161206210b47cb815100ca050c5a88b59169a2d540fa83391fe140c621690251f2e029404e90311f6e2d4481b8f7d1d460fa45ae903b86da40e61dc8b5aa06f3e5c0a880a501460274025860f04323f847e68023033a2bf45a7806103e63c44297853507662d72818c42d204a05840b581510096018c049865b0e6a1c040a1902b20622ddc8178b7ca06310b481281510096018c04981432056196c39a870102d6028c81b86312062125c5e88fe102822c7a81bc0a3179240d67f0903382822c52818c15109ad40be318849709ad40b65e48bd10c62125c54d502b814a028c04e860f079a0fa4011836d04322f341dc8640828740940b58161085a054402580630126195c3ac868f0db2196c39a86bd02863a8c8158b7f077a2dea815c16d02c2186427b816b085a054402580630126195c3ac868f0db2196c39a86bd02863a8c307902b0c620b7c18d817d144140ae60483bd1809050e031842d02a21814307902320522ebc4ea8ab9180e125c2b28a1d040e) (ReplayFast.packedGroup 6 0x18ee1328fe08a63275402a8c49186a109c2988c0d0cfe2f642b2863b178240d47a0463b93aa0154624867f17b2018c095860f15862f9c0fa88d90c763e4c45d4ac38006183c1348f6f066119fe03180030096183c0368ea504de3c645e08219066a0cc410d8261033a06ac1568337174207cc0ee86850cfe1c0c3ab865d0d36024c140815317ce3ca45c1453193aa0154624842700c6012c0ac82630126195c3ac86670d1e1b642988fd11ee62f62298c9d500aa3124213806302b2012c13180930cae1d643478bc10a622f642b282df0346082a298c05517822754624842700c6056402582630126124424c8f9d17ce07d429845338a6a0eb2298c06d04c6024c32c87470d062b0c302860f1ce2086c10b819d03563c440ee8ba10a6614c415782270c953e7603686570eb218f432a87570ca20154031804b0c1e09947f0821504322c9c10d819d004e0f3e24a83cf025d3bfe77f8bf8983b3014198834717e5303e1b680c5082d2afe1978c0e80ab170402a8ea31f49289661783b9184112560138074891f04740c842b1986e17242e0860f091d01564ea8497186e3cec0ad8063009630cc05c8055049e024c32d87350d7a0ac45e88495180e09cc1348bb717c607d431d44958c2e1254133859c892b125c60e8c36891f153c7808a248563185c132859c80ab125c61980b913aa30dc24784951e76056c03180030096183c02a8f9d17a2097404986570cb2196c3ac87470e6a1a3c34186bd05622afc3558c06957f30dc30b860f05be18c43f080a90ac6032c2ce45639866186430784f716fa139451042b184ba000c3078bb70562301c19a8331055a3fd2158cbb70346097455f815b00c6181416f8631040a082c18e85770ac60ac27cec04b0c1e01b47528219176e008c0ce81ab04c22e640f98f110a5e0ecc7804055892e30cc05c89d5186e3cec0ad80630006012c307843b075201545e8825d0126196432d87470e6a1a0c35e8f9d18060cd419882ad1fea2edc15f8bf49feb012c78381f517ea0d1c5f14f9d892e30dc12e815b05be18c418e82ad1f3a30760ad825d2051015605089d5092e30dc79d815b00c6000c025860f1d4a08645db801f033a06ac1308b99012607cc01586550cb21d5c3a3864d0d0601540ee8107167f0ab408249d593aa2cfc0378ea30866307259fc9d5186a124424c8ac30262018c0258605187a02e420d8b3f049e09ac13a827704e22f9c5e08c0d17b207d40d181590126195c32c87590e8e1a3c3418e7104163c1c110856705612cfe4ea8c3d167e3fd274ec1f51d393fd62cc89d5077a15146164b3f93aa2cfc61e4e9d9d3a3c1a7b7c34717fd04be097800e967f275421b83bd185927564ea8277167e300c1de8c08967f275413a826b049e029c04f848f092a125c0ad813100c62cfc7b78ff39d460fa41b68ff32026309a7f9c3bd0786304a7b7c04b0c0a2afc6198be3176e02e420f81a303ea024c78886550cae19643ab87590e8e1a6c34786830506082c0ee85770a060ac259fc9d504e2125c59f49d593aa000c30c861720063dbc2cc8ff500de3a8c1f283e90046005c1b680a9082e01e40628551039e3fcc811c3bd20270ee460c4f6f93aa125c2198f6ea007125c0ad806320063d9c802cbd5077a1902801c0030c1e301c6198bd1066202e420f806d1d4a08545db829117c607d47824b47963e092447fc21f11fd2756181815b00c6000c02586190c2e2d1c0ff825b1fea01bc751843307ca0fa405485990046005c1b680ab082e030c03c80c50a8e15440e79003184e2ed45bd8be1083e07d44ea500382b6018c0258429077a2e745dd8b7f17ca07cc4ea4ff5892e30cc7fa8599077a15146114ff5892e30cc21b83bd18452d1e24b815b00c62d1c7b38b3f967e19025a3c60f17a201b47528219063606740d58b469fe7300c5cb8be11f5308743bd4f6f980e09dc7c18bf49ecf183c77ec06d04e20864011843307d12d1e0258c2318662edc5cc84370172107c12f81f30b3214bc7884b3f892e183c18d806f08660fa401183bd17aa09c410c431b877a30ca001c1610005050e2a68c2680073fd40a18f97014a028c001831b16ba3a8c2a690428637058418d4b1988423d9a18dc16d02863f4418d8f6f014602940018efb065e09747f98eff178d0c6e7b781431fe6000c5a3831b1f2e3f4479c81510096024c0b5865b0e6a1c0432b87590db21a3c3338f3902a2025c04e8879148e2c646028b771d4604fc0a08c0716762c542b2803d1fbe0f6a58cc60f05be2cfc50f8a1d1d4618c48014a47970a303c77e82df043604d4004820490f32f245b78b1917b22f6c31884d302fa05e45238fa910f1197e32f80928637058418d4f7389560b7c302860f0aca125c24c83d5144e082410583d9158618b48154f479892125c5624b799fa22f3c2a68b789df73bec12d825d180a15346074efb9fa22f245e7854d20010c6e0b6831a96f319042138bda969340045a44b3f96f604fc0a08b3f163a3eec77d8b79172d0c6e0a1800306362d1e05280a3168e3cec616900520392d1e2a68c2d083e309a18dc1431fa2000c2dc816b1806096c16f8f971e72054402580930cae196c3ac87350d1e1af47b7831b185a31245c18ea3027e050461a8b47164e159477d821b04110c6e601825b05be125c562863106363d1c5bd8ea32045))) (q (q (ReplayFast.packedGroup 6 0x1440318641167d002e03181590096024c32d87350e02195c3ac866700a2002c09a82df17662cfa609c3dd18252c760658b1c9f4b183c6168c2f0c62287c16f8bcf188b0994307806d042a2c5614980a88da7032c0c94005877a0144031804b0c0a028405384190da6303455c8c0502b63a8c21b8c071de22afc04986550cae1d5c3ac86510cce1a3c36c8c19000a002c006836706d204d458a8bc905c2159454e820707b618ac2be8c2187de192a58ac60f0c76085458a821b07e601d260cc3dd07ae2f241f9863b1629304e3188c348c83186430b8c130c62134c22083d714d6190431d8412982730d45ec83d70c760fcc59346d3877a012c02886d30832018c0ac8ef101262cac32d87350e020f1c0ac841917672cf46224b2b8cae1d64347866702b2018c5628b3f07aa195c3ac86d90832026c050805100c62b141eb83eb07da0fcc6108b2b008201fa58ec35303211b4e0ac8419014e0284031860f086610dc6118bb504be024c32a86570eae1d6432886670d1e1b6436983d7000a0f545e7863b042a2c7410d80748da7097c04d80a100c60fac1f683f318262c7431d8041179e405c040435f8c3213dc028860f18922e1459f84e51f91015658a863b179101460288055016a02dc05c8c0917ca3ca45bf405597660d7c7fa8f411766015400184dd0c323064369435f80aa000c5d9861706be1b4c2ce8e8589ba186460ccf2909f50d7e1af8bb30b36306412785990a8a40c41298bb498332ecc2cd835f0da60786001804b0c1e09dc19883350b320cdc156852f0a8a40c45da81f503c11b4e1af805500a21a8e2398c0486bf2ecc742835f1fea3d021afce851e820ef47428bb30d460d7c21183b9063601bc1f4836d18311a8e5dd825317c90d7e1de8e8500062ecc028804b0c1e0efc60582770662166419b852f06be2eec5f283ad03ea1b4c14386bf0d450d7e1af8365183a30ca742c05500062ecc26e8051077a30ec7424f3d8c1e054c3558b769d0b186427d4c3b9e5230225dfcbbf06be0d9418d8c1d80de0fa25dfc42b00960eb41df8535177d2ece02a86170872167400180a70c1e014402a8435183a015421c86170b3a000c053860f00a20ef4604812f86620d1c5fc405180aa04bc05c80510c992c6621a8c2680a304bc05680b9164601a405b8be511760b7c055800300a22e5c58c83e5080e408a5cbc2670151014602a843100a12c662cd88d9986631042b288d891772c8c31d8bd480a304bc05c80ad016e01541418c3317ca2c8c31d8bd505be1594307805111750696333868f0db2069246cc3a90b92170430788d917752ac62108ff515892826037843107d20db4809412f80aa04bc218806f1fe51b9603783e906da0f9430b8267015203140cd412f80aa04bc7d286e50c59153613a854c8dcb01540978fa5083619362398c2689330ce4504412f825e096c0ac805500c6012c04986570eb2199c34786d9144a12640d2862c8933289402a81a720063fd424c862d88e6308a24cc0550006069c26e84df025e096c03181590096024c32b87590d1e19543ab86e505be130432681a304160f447428f5e8923012c2978f1103ea40c20d3c435087230ba0d2c2df04b6056403186050c1e126424883d50aca0f6410587df0412289c1f5857d0342069c0d2821b0c5a01cc3258ab1156a00fc0424b0588723fd2512c3bd077e30ea299c04b05060eb41df852f0b32311a141c439188104be0ac805500c604bc1e682830a623d9c81b8b19158914c61e68641083a2f521e7cf3d16150a0e218806f07d20db41af80231d460c0c025860f079e3a947b382191de2099404986590e8e1b3c512853105062ed2298c04b075a0ee429a8bb2879f0f34802412f8a6204bc2108427186504be02a812f1fa200a4804412f8a62098c0ac80551e9a04bc1e7805502b2018c299864d88e62ed2299c2630096024c239828380da19643a386830caa1d5c34d864d04c6000c025860f17c207d4141821b042e007c0ce81ab03ba2e5c1569011020e0412141c26305050f3e131806302b2012c04986590e8e1a0c36783a9079e2edc7808be303ea077c00683ac879f018c1e783bf177d0f3e1b2804b012619643a386cf0a6504be03680630096024c02a80030c1e09947e6863b042a086410d819d025e18f41e78c228c7b186421a84dd0152032c27d43cf8cae1d6431e86550eae1944031804b172e2c7401583ce825f018c02580930cae1d6431e8b050056402c5db8365025d402e025853503e63c42582c6570eb218f4031804b17322c141b28027025d3d36131806302b2012c04986590e8e1b3c5e88ba71e9a40262398bce9e9b012c7a6453180aa14c47fdcffb200711cc6174ffb877e311a59fc6590e8e1a0c32a87570c9a2f6c0368ea517860c0c77880030096183c804826503e6067c808821903ba041c00f8b3e8a6310e42988ff584ea3fea298c59b1f3a14c42398fe19f4a308c20d8c269f4b108c20e8c329f3b095412f8ba88a63166c21c815900c6012c04986590e8e1b3c341853108e62f3c7b9827120153e4e13885450b313dce025860f176a2f3c5f0806d04e208640fa819d03bd14c621c804b06360d941d6852f077e16641388bd680ab01542988f6f9d4630b41de8c3c8a63015429880b9187927565e08c490b9217043078c2d11b3153c33fc5351445) (ReplayFast.packedGroup 6 0x10cc21b8203157a308c6168c05179e024c16f8657143a287c3ac85610ace18bc333868f0db20f5409a83d701a603446104221877a08840ac86a3040508861de8367050e0014031804b044230145d78f9303ea094c5e481a30922166404f80991ce2086c10f8f1e84430ef41b3858b000a0144031804b0c0a183c12a80930cae1d64333868f06d20b7c50e8a1f026a0f0c00480d301a20814110821d07de286c28185e90a6e1c7c390876b0ebe1c4c39f851b0b6a286455a852b15750fbe2a2849117690da6002806300960ef41b38255012619643a38683050e0da45e7854507860ecc1b58bcc86d309c47c985990a5e3dca143c05100c6012c30780a1014e10e421b8203176a301412f81f50126195432c87570e8e1a6c3418e71050e086c4e38215055a3c1c5e743678b1600140288063009618143078bdf17c22adc0ac8ea3086e3e4c5f1854d178a3f4c5d48f9d0346287450f84910126159c50d86570bd21d6429b86670e4204d43af80d301a240620a1c6310a6a2a6a096c259175100a616f88b8800b000c0028fd104ce00a420c812d06ce2de40a18f3b06d22afc213831286d33cec02880030c1e0d7c16f8c270fae18f21b3c12d0832108c2148313987a30cc37284dc825b106420e84210836002c56284dd0a9a1b946114029800a099c001812d0052056461d8f3c8053001413380030c1e1aac014812d000a099c7e8805105c2050c60483f117aa0c6c62042e196320b845ea831318120d7c18dc60f05be18c450f431398820b8621b8c26805304b40028eff00510a0e0498bb30cad00a6096800504ce3f4402880630006012c141859b1692024c32b86590eb21d1c36c86cf18120b841f784dd0dca00a418d836506d214ca170c063009600147e8812d0b362d241898092850704b40028fd100c6012c17083671692024c32b87590db204b41b380051fa20144031802907de10c4141836918650d9e21c8c3c85c304b40028fd100a2012c1708b491812018c0258093025a0c4e028860f12520b7c50f863118810b8603186050c1e10cc6198c0915822f541b2825b05be024c50e8a1f0cae15842b3862f0eb2199c36c8313026904b6002826700a2000c307836705c2056479e80cb015204b43eb42e1800a099c001860f0d560d9c002826700a2000c1de82e11fea0fc455f8c0d180a3a8c31e8813180d0fc61338fd100a2000c307835f09ba400c372900905be28743eb85650c7a308a1afc60f185a2f646248ea305be409c61a42e180c6012c1b3800504ce0ef477d80930cae1d6436c8fd100a21814307859b06be2ae45e48abf180a3a8c1708c0687df01440318c4917b23dbc1b48c3486bf0d9c00282671fa2014409580030c1e0d7c06580a90fae206c3188fe686bf196c39a8701098200147e880510c1e0d7c3188a1f09a60b7c2728b6e86cf001413380030c1e1aac1b343db886e2fca1b4c36507b90d9e1de836702b2080c21a8c0486cf0ef40028fd1102e2d2402880630096181430780930cae1d6436c89f315722f246028abf1d4610d46038c0d05c3159460c8a1d153a0f6c1b3836905c218ac1f783f10c9527ce0028fd1102e2d24031804b0126196c39a8701077a01443078b2b167a27cc16f8a1d143e15942c68a1b0a9630b42188c2293e72f6421a8bce9253196c39a870100a22cf459f4817800a3f440288063009618143078439086610dc10183bd180a2af45e78c2d18460b7c12d8a1d143e024c2b085670c5e195c3ac86670d1e1b6409a83d5062730ac1eb420382b2056c606412f8c3205c427284f70c1e285c54a8a9304060c4c5e440058006001409788170b360cbc79d842b1ebd205e20c841d1d0a002a097c12f13e6183c002826900060cc479480510c323a1427b881716d62f04272880f1d69205e7948817060624a42cd8abe93e727cc097c0050c1e09a4001812e93e70284002826900063ca44f98ac302a6205c31e8b7a958727cc002859b065e0284307826900060cc41a38bad0c1e09a40018331068e24a431e8bf29253290c00182690c1e0cd41568331066e3ca430c84f712522b0a521c00304d2183c19883471e522dd2494c0630096098404986550eae19e402884e5152a2a4c0c0858d00a624a24f9c005000609a43078331068e3ca44f9815316e927ce2cd8005065e183c134800306620d1c5d68003000a09a43078335055a0cc41a38f2900c6012c1308535125207cc5ba8b13171d24a64f98092902f056c0a98b82902701b481088168c9b2afc5d785c90b82183c1d485350a9e204c54c8a1b015209945e4828b040224a2002c00518120014028800314862efc2cd864d085631025dfc4190b363cec624842b084e40747d24a43988e0014521815900c6012c2cd8ef1012619643a386cf1ff62efc3264a4380a217242e0860f0142029c21a843908620a0c58c8bbb1866153c29a8a9914362a6c2b283091e9a290c1488214988f0564031804b000a166c77880930cb61cd43808c41187a05640288b3c985712dc06980d10c952ece3ac86d8800b00142398bb2982701b413280a897670ef41e38c2a8c8301bc1f24005877a002c002900c8017107c20d8f44800b00141de80510006166c7788fa51d46018c0ac804b0126195c3ac86d900a2183c1e3800b0c820b7c50f8c13188d190632d87350e02195c3ac86d902b2)) (q (ReplayFast.packedGroup 6 0xb862e0859b0b923ce406982e108e6153c26080b50c1e0fa45d78c05157e14d42b280cf07df04c451143e99ea2106404d860f05be0fbc1f48a1d0aca2e1405e80930cae1d64333868f148d0fbe46c8f5e87d30b7c2e085c90a9e3d4420c860f07d215940d28a230eb2195c04980bd16d614d45bd43e98832026c5e18b85034602f404986570eb21a3c3f542e188760ea41708c07186a30dc16f83e58c62158a170c61909ee106405a82e1181a2f046248b83187a0d7c02680bd1fb20692170c49705c20f6c5bb8abf09ca159454943db8c1e0b7c18d8a1709ca2e121eac0030b9217043078ad515be2ba457b82df0aca287473c84730a9e19fc573436786a60b2408280131e9d0cbe61980bd16f904f660480bd16ed04b60018ad1017a2bb2069c0b51e72000c56b8bd1174e01342cd8bdb084e04f408d812d01a6024a0d3c4f31d0504b65e88bdb084e2e9c02686590cb61d1c39a86cf0e0204b40d38bd8825b2f445ed8427025a2d4a069c0d317a90c4e5ed85c90b822f3c2a78313205904f65e8859b17b6109c5d3804d16a602d479c8b6f027a024c110c0bd17a904f65ed8427174e013432c87470d9e04f40d3c473179e0d9418983ac827b196c39a870117b6109c5ec849710f104b68178bc881a702cc58580d1806a3dea05ac0b504b609645d740b584422f22047c49717fd021e24b800589ca1342001c60f000602d477c8367000a021c751813c810f0d9c1ea80d3010e023c05a80050006012c3078b5116aa07d4068806d1e3209bc10c821b06620cd40ce8f2281a300140698087011e02d4001860f034e03445a940d380063c3400180b501a60f941b383db07aa3a8c05a8005009617242e08b5116ba2d540fa8253025a0cbc2a7842b0a6a3fc43c28f0487b7000c78680b507b6000c1f2c60f04e60cd415f800516ad0f6e069800307b63c3430780b50006093c198800516a2094c5008b5487b70d9c1ea800516aa2d7c5a883db08362d821edc1f5000a2d7c03380b50006012c30780931e0a19640d38b530e8e09dc341873d06690f5605a80050006183c1348331068e2952143c4190846153460240b5800a02d41b38b5883c310cc7fa40b5816a3a8c0028a251f2e2d72096cea3000a000c2198c1d00420db47738b5b07722d7205ac0b51e8200140018287144a07845128287016a000c786812c855f22344458309112d04b67ce800516be2d745a88473000a2d747c98b5303463edc2b0856700ce2d540fa80b71566012c302860f00a22d947a18f11012604b432c87470d0639c478382010bda0abc50f8493091a192a1b4d0071e5e2f12143cf97000a10dc09ecb61077a2d7205ac0051cfa166c00186190c2e02d409e8fd11e1a069c03783e507d2303c5cb413d816a0014001860f050e0da40378ea307d22d74010813c86d3166c05a80031e1a000c62281a6850f02d40028003050e01bc1f4802106da3b9c81c42878006166c7788f0d050d0d9e0018f0c850f0ea47ab800500962d9c5a88b5f034e14d41b28fcd075a2d3c368819f03e61c0c34281de834f001482040b5816a001414340b58b3600141de80b500a2069c7e8900106cd069e00283bd016a01442cd8ef106cd02d605380a1000a3edc00181a70c7a10c405a856518450d9e7cb80b90832029c05080051f6e012c3078b5d16ce3a8c7be8b5f1f9a18ec10a8067169e2bf410d809300560fcc7ac807486272f6c29a8ba6850f3e5c5b0422184be2e9a0f0c54d1e1a2d72069c005000602e47868b60816b0014001860f16ba2f3c7a5813c80a305747cb8b64800b001405b80b917ca014400280b51485033e5d78abf0b9217042a78c050a6a2a62028c00300a2001405b80ad0172033c2e485c10c1e2f946048c4111760b7c18d8a1d143e30f42b2858d1866286c75184310626153a067c005017202b405b80ab00062f94591826b00d202a421c84371f5500a619c8a04800b001401480cf184e3a8c61984251ebd033e0028029084610a46198a09187902464e389d0801310647b38f931fc100160028f41001200a4001860f04ee0cd404882c71775024604880cf04a2000c004860f01a309dc19a82ad06620cdc0258e9c819f002413b80910052000c3078335055a0cc419b804b17aa01b47528f1904322eec10d819d03ea094c79b400983c200a406980630096024400280d11fa23cbc04986570eb21a3c3338221181200a402880630c1e0b7c3eb81350012033c102821b043e08745a18b23173a3fd4021809b00f908867e88bd481a303440f0c0051e8104b602580930cb21d1c34186550eae1a6c0fa8f9881a7056460440d181a2024401480510c1e2eec0968c0881a30244014860f17762f54604825f00da09c410c821502b2067410d80d2812300a40028be480530014068841901221074210841b00162b1455881e11e9211cc210841d08362b14028860f176a301461181f51ece00a4298412d83ea00a2068c0050c2e03442ce40d380c6012c04986590e8e1a0c02881f51e06077415689c681a30ef4001860f01a209dc19a80d31fea0afc1ed40d3800a034c09681e11f1e094c7c98bb4825b000c3078277066a0ab4031804b087210dc5da8c2d03ea094c0ad8f0501263de45e740d397c210dc7c9854d03c204b45e240d1877a0014028806300961814307836704423f447fa8f2f0872) (ReplayFast.packedGroup 6 0x240a184390152030421e8ad88287186c1ac8f9d02b2018c30c8205087a0304054843709ee3d441588bbb16d6050c5e042b180c605647ce82b10caa1d5c34d8493092e069c048449397062e8405d81f11ffd10f60018ad515a23d947bb804d06723c0a102c6190c1e2dc45f3849709ee2f942728a41142e0c2454a40af80aa02bc102816100062ba404b861b06b22df405a848c840b02bc0b080af012e05b430d805506b200a4099c133016b00d402d40af80aa3e740ac8063000602d45748bb717a201340d182df015e081401a8e8117e908165e88be30c36186430b860f04922c7c10f80b1040a1a3c3ac8657012630cc209843d120102be5e882df17c6186c30c835916fa0ce4057860f140a283430c8c35098a13d4503448d97a22f8c30d86170c1e2d1a1eac0351d010f3e32d8092834f047c7bd41338c36185c3078249079e0b7c79f8133092e2e0c47f8b268267183c50289050672087c58040298006183c56b8ad915a239e416f8028816b015405a8133174e0b7c0d383d5006a3a045d643d597522e9c5dd861b0c32185c307824908262c241f9821f1201069e0998ba705be01545d4861b0c32183c1ac8b6b0672281424b80af178104ce02a80b51f3a0564031804d0266069c246803507aa0b7c0d184d30436124c1028e810d261c0c32e8bf908363db2269c0c717d1124e7408bdc891b130430d86190c2e183c124841307aa0b7c2468be51646087c484890509230f44480448d891a2c941dd8f5c891b0b7c063860f07e6240410f82231716046c21dc03900b10f565ea8bd708e60eec5e741a7809a3e740ac81a708760b7c0d1848d187a106c1ea448d834e00d424b8e8101210f56063806317ce02fc1ea8092887700d45ec8429892e02441f7c1271ef5069e30d86190c2e183c1248413034e0b7c21483ef17ca30f410f8497120910a630d86170492183c5868b27092e24147b1809107e300e474040918c3617342e082c906aa02421f7c60f07e62404507821f092e2f9a0d3c61b0c2e09242e685c10c1e2f145858bd917aa125c1f98915141e29ac7b1831100723a0416489da8267015405a8f9d0c3618641ac8133015e0304026815900c6069c16f81a305620f5632b87590d1e081410d8be885630ac45f28b7f187a02ec7f542b18836024c05f80bd16e1069e30c84f7178a2dbc5ec8bd502870ce424b84e5148104ce30d805506b2186430b8413015e186c30b82490c32183c27b813305be050c24b8a0f142e2814482807302fa2c02099c61909ee2f145858b6f17b22f541f9833909ca28b205acf9d02b2018c0018ad515da2b5c56c804d017e106c16f81a30126195c3ac868f040a086c10f821d158e2b4c034803f016a030c03e40b585be186409980af88723e7a02ac60f016a0274051815100aa2d645af8b5100ce013412f81a720822d9c7e6863b042a109c5a78afd043600bc1588075015e05845a642b187e62d820d3c2792049015605a80a3013a000c30781a715be01541ea8bc880ab02d40d38055180e166c55f856502c205b406941a78b360ac461b800315d202d4051809d0c1e05840b68c350c620fbc16f8bd10432069c5fa43ef8ac630d21edc56513950d7e0018af71cf22bd4568831b15ae18ec0a08ac6856302d40b681610b363bc402a83a902a2028c04e860f07b6040c1ea80630c1e0ac416f82e118920d7c5c18c3d084e15940d280bd0eb2195c3ed809285c3125c18d82e087b7186427b800315ee39e457a8aed15a20c4e31884e515290ac630c84f70c1e2f545b785b917b213944f68a950622285a0a1cb2702822e0a099c61909ee000c3078e7915ea2bb456880cf89ca285a02ac0b50266301c2cd8abf02c23ff45bb8497019e15940a080548267170405a859b0b92153c0998c371e0230cc30c816102da2df427b8c3509ca18c45514133816a166c051809d0c3617342e0860f02c205b40a183db026608640d382c906ae024424b8b830c7640fa099c31317b102d60998003159e183c05a806d04ca08640d38b56826704cc2e0800315be02d4307806d04ca086400f863b0b9a0ac2099c0630b36183c05a806d04ca085410d863b1f9a05641f7800302662ba21f7c0b500da183c13283d584320d9e00a8e7a8267000c57b842715aa013409941a78192069a158c0c9034e0b24082811702362cba0a1c5c10b92153c0018ad515ee2b9c73c814315e9069e00a8f0a8267000c56a8aed15a62b1c12f802f07e602cc03acfdd00e902d62e485c10c1e02d42cd904102b2080c6038baf17922afc23985650a9e301406785350266288a069c3a918060fc205ac0d30b3641041ea836701a6166c82081a7056211cc1d480b507de301c6018abf0aca0fc66068b770c3213dc60484e515250fbe23983a920823ce416f83ef07e20f947a243f185be11cc1d4860f084e15943ed8a1d092e06945c187590cae024c05e8f5e87df11cc1d48f4705c3312430c82e085630f5415883679d16046c2e685c106cd0ac62e085c90a9e0f54064860f0562301c5d78c05157e193429a856507dd0ac630c82df07e230dc15886311f3e30d21f8c6191f3e0f6e16f860f07b61594513863113a90f6e30c8c49092e0b8627b83db1881069e2cd80d30c320f5417083f1086a069a1f8c3d50876136474142e181a6166c1ea809b05c22fd41f4c11f00bd)))) (q (q (q (ReplayFast.packedGroup 6 0x69e0018ac6834b000c567419d80062b7a0c0c161023a04120aac161022a3c720a1c2ff048904f62c48244826700d40d34121818e00dc09080568127018c09a820b0d2219aa044c25f02b20b7c783831d0d061d1c35d40878d7e1b7202ac0371f7d00a60048fa3000b3e5c002400980062b72002c0051fa200245af904100aa2d7421183650052021c5ab8003159e031c04440879fa23ce45ac8b4d02aa01545ae804f16a6096c5aa80bb012619643a386cf067209d404381a91e1e07a2043cb5500aa2d7402782751fa22d4c79c8b4f043a151c7c24029801200147e8859b208100260148bed005200240018adf018e049c02b8037006a2cdc59d40298012021c0148e8a81a7059427940298012021c06380050052186c1aa8089824e015c009816105860412043c08705be00a40048f41000a034c00a8fd10112030c034861b0c2e034c0d4824500f9034e13a80cf8a8e07a2044c00315b22ba430d86190c2e183c1248ac7043e242448284130921021e00480051fa22f1c0018ad7018e049c0438056805300240028fd10b362d2401480890196046c02f408985be099c0ac8fd11e72000c3078ae915ee109c0ce856502ca28743ef81a50c7a1d6457386570e660d940c0800315da02cc563860f15ee15943ef84270196099c0448297043608242c986930a5e1c0c0f486db002a3f7c1ec408f82c202a2044c00306a62b72014c00500123f440018ad70052021e01b8035166a0514585402980063f4456b80cb00ae049c5e340098052301c0028fd11e7200247a0828716ee054c5ef80bb1fa20da402a8c05009e024c32d87350e0230247fa8439010e3032014c61b00120d640028fd1000600a45748b7d016a1232014c0091e820014004861b06b200a47e88ff5013610e409940299fa2000c56c8029160a023a004c00900062b7c06483db16ed00260048089027a000c57480c9000a166c61b8fd117a205645a48f3918660cbc2108093019e034a09ec04f0c59034e06482670cae196c3ac87350d1e1af47e3813d1fd9033e7e88bd100062ba40d083ef173102262cd80051fa23ce406780d302860b7c04480c91fa22d24133860f1e2e159450e81a50eb21ae4399813d0b260ac429781e9002a03fc02b41439fa208845b740d3800a3f4479c80090b36033c06481591692034c16f8143030210d402d854b0407005c1d941818c1e3d5c049804f0fb61594617414385be032413386570cb61d6439a868f0d7a04f414b821b04123f1c0d0805b007215945d2413d8192056419b900f055a04be02d80151f61034e7e8826717aa034c5e783670a9607a2069c0c91fa20ed402d803b1799033e0ac8fd11692000c3078af715ae109c2b282df143a1f6c0d287590cae04b40494009800a3f4479c85c10b96080c0048c071792303424b80cf157e15940698476819f30342128b771fa20154604813d180a04bc272804f0126196c39a870109a100260028fd1001230d45e882df019e0f9461b40cf8b82172c02a84768013080c0028fd11e72166c1af80c91fa20fbc0a180cf170602f420d8008828730f41708bd48013186427b90010c1e00240678c4917b20b7c2b281a10fb63dd410540cf8c3213dc24b82e117b60c4c5b74055886e1532004c60f17122e845b482df092e033a002c00500122d8c5b0847307762d72004c009000a2d7c033805516b22d447ce814316ae2d540018acf0c36185c30783f1015e2d3c5a9824503e20874157414396b201445aa804d16ca3d0c0018acf0c360cdc1aa83f1169e07c40a183d515f900260028b5f00aa2d647ce8b55169a00247a08b5916a20604211847316b9060603380bb02aa013419c860f0d42086c0c08b53063701b4737418180062b3c10f8afd016b030405a400980aa00145ac861b06b22d447ce8b55169a02ec5af806702aa01345b28f43012619543ab867906722d945a680bb00062b3c5af8b2d0c32185c5b084f709ca29040c083d1020e28b40688412800b01540048c07000a0c6c6048c0b08e60eec602431b975e303424b8bed17be000c56f83f1172207c40578bdf1722186c30b8bc9048a08744484005801201546038f41175e0c6c002442984e216621f7c03900b50c6e21c8b7700062b7c18d809707b702d4819431b8c323e7a002cb7702a6018c5ef80bb009a094c60684250126196c39a8701092e001460442b18c1e0b7c1ed40af818e01b4307812707e202bc02b4205818606420cec00315ae39e418d8af4828708940588f02815f005401a8ed1042d0246036861b0c2e183c7988214801301540048f40811f000c3078af715ae2b442b282df0931002602a80030c36185c30780af00da09c410a8219002a06ac1268143011e002457483ef17e9023e0b081428013185c30d8055015e01b4138860f042a08640d5824d0286030c00a8f9d02b2018c00480a9087210dc7a8819d040a0fbc0478090840b183c138806d043206ac10a821b00062b5479a8f771ce106760018ad908522f9a0a1c0af0c1e09c403682190356085410d80551f3a05640318143176e2f8c5cc8b7d009a07c419c80bb00123c0a0a1c055015e01b4138860f043206ac0ce80150286025c102805b00062b545688f651eee013419c901e840b0054001805b15b1050e30b861b00da09c43078215043206ac126801504363e740ac80630006) (ReplayFast.packedGroup 6 0x27400c810502322bdc00882ff01ee112c233806b00da36a40348cf90022006c3c5807304461e9c6d2839503a52bde0aa8019013a041408c83570f3a1e9657b87a4964b055400c809d020a04643e58af70fcd200e262849c8f9b200c23d880e8f931f2423d87cc9647179c14d83051d9d2c7e0a3813f19fd2c6617f829106b9225e44b84d2962b281422d4b1380d201ac57a4b0d8bde10f2585cd3b028e33ea584c13f02823382582c1451a1d2bf66d58d1f028a35a257bc06915fa2bdc580cd1f0282370257ec06b1b562bde182830f0fc12bd66b88dad028a34a2578c26d036207a2576c26715b12ba630385770b1a3baa573c1b703721752571c5d503723a6a56fc6f70e1213aa56ec06504a23e6a56cc1a903d12b5e0f9819f0385135627084d495ab2b5427084e71ba12b5672584e51b9d2b4e2f4863495a3032c567c16301512b2e065816582ca02a2563ce2b078638d2562cd6f078635aa3b4c7690e912b0e73585fc9583140428f4abf87e60fb467142b985a610f2159c2b30b520ae255ec49707ad2aee02180f4957315941ec4ab784d20a5a55ac6590a612ace036826f01512ac6361833c954714ac0e84a9d8a1a17d42ea428f851e0bfc2c48a9b80f2092254cc48d0b0a161c0424373885e0dca52ac56b148f0c0c0ff82f0810303140404a43863e0a841784a27862217fc7308ec8944b1ba472f86329447063450fc4b909f5286e27f8518943319643b94a17897218a207cc4b908cd03ce07c801301e5283e1378332941b0b4421e437386e60eca504c67d0e550e9e2bf8628873b0e7400b83a6940b19542984a01898a129427547858ae61e124f9c6eb0e2a145c2d7845a93db12cc1c5840093ab0c2417349d1872a11b24e5c44b08d5271e28d863d0ad924a6225846892030e5424648ff8c7e14c246cc4c5093d22ee32a87530bf5225e331845c911b178c2fd48798e9617ea40bc37f0a2d204e285850900491fae1458b148fbf0bf43144761894e1d823edcfb906791f5e31e851a8f0b019c03287628ed73eb42fd47678962018c030876582fa052a3b1c5010ad91d8622484a08ebf01a406180a88ebb004c0e544998a7218ec24c4759808201fa3abc641183a0db40cd474f808607423a3c5df03a100c605883f5006201d23a2c4bb0272004c03f4035806a01fa3a1c1671e111d06064873f8076016a39ec11902091cee0af8ee48e7314442ea473782c2032c0c847358146064211ec23d0c511cce31384f2858b0af4162837586ee0dd42ea472d86a218a2393c44b08cd1c9613480cb06960a5a391c16103211c7e0b580a8891f032c2474719869a18a235ec0430d79123e0b0848e8e2f05b4082448f86a6123a387c16b04d20d1c160832a8e1b1294269470584d60a5a381c4bd0c511c0619982a11d351bf619180a88de305bc13b8e888dcf12f423446e580460742371ce9103a10906120823f0c511b860e986df80460e8236ece9103a51b6621b86d786d60eca36ac34905a5091e0b58f1c8487091c31282428da300fc061823f00f91b3e13b83328d970dac1d146c986e2009235fc5330cea0cf21b7c37106de175235ec0d50d730464077407580c201d231bc6070c6d022602680888d6f01947e346ab84aa3ffa1eec06707b91aa63038f608d47181c731469b8c1e3a9a24ac06109291a663068f908d27010c0e546918c0e3bba347c6071da515be304856e8adb18242b6456b8c1215aa2b4c6090ad1127e305849e8937182c24d451d8bb2147228fc5d90a3d077602681dc840f0194103413580c604d21ecc06707b10eb602783ac83bf01340ef43d780ce0f5a230c5db08c1117e2ed845e88bb176c22e420b80ca082a2fec5d70bf918ce303863285c7183417144a18c16128224ec60b09391a2e3058e6485d3183417442e78c1a0b9a172c60d05c918062eb860088b7176c22d46358c0e18d231cc6070c7114862ec85208a2f176428b45198bb21462342c74f0e811a0e3a787228cff1d3c35446618e9e198233ec74f0e2d14b63af852c8cf71d7c36f46718ebe19c2007c747001d19e63a3867c8cef1d5c7fc46758d961b22335c6cb0d6d199e36586988ccb1b2c345465d8d9619da32dc6cb0cc91966387870c8caf1c3c37e46558e1e1bc2326c70f0dc5192e38786d68c7f1c3c33a463d8e761cb231dc73b0e4918be39d86e08c5b1cec36a462b8e761c6230ac76b0e4d18163b5871e8c071afc39c45b98d7e1c122dac6bf0dcd159e38187368ac71cd4380454d8eb219ea299c7670c2914c63b286148a5b1d7430a451b8ec61852269c7610c2913463a285b489331d0c2da400f8c7e003a249c5ef1dc112460368eb2810b01a4042408180d202021f1c06f07c50f9e03783e6843301b410c421380da084a10ac06d0429085e036821685e7183c17944698bc211a203fc06900fd01f6034807c810701a4041448d8bbe14b2237c5e108dd11ae2f0846a88cf1784233446d8bc211b221ec5dd0c050be630782f885eb183c17a42f18c1e0bc2071c06b01c504e60358138827701ac09d400b883a002a028c15900a1108e0018f7087e304647f143e5807239ea1edc00315ed0da60018af486cf000c578435f80062bb2197c00315d10c760018ae68627000c57142e180062b62158c00315ad0abe0018ad4850f000c569422180062b42104c0031595)) (q (ReplayFast.packedGroup 6 0x3a8c5ae806516a63f445a88f6716ce17242e08c6a9833150460c47958afa1e5267ac36d08d93326281856c98e716bc2504c6d887209c40544c6b8a6a153c3da48198c0e182c40c4c5f8e9a17f2627c2a1059131360df857b1435312613381ec8d0f1c543434c47803e004c0e84c4581aa004c0108c4187462f441d042bb857607aa61ec6230b0224a41ce4c3b835207aa61bc7531db530d621c816f09b92fd602180f695830e2c56047e78fce36ba582cbf5160a3672437c4b908d11a6e255886e81833a6c117869a806b030401a40f1806e035408b80f0986702cc2108074985f12ac76c4c2d8a1e0092601c5e318050f5e1b183ed07ad30ae19a833305f63a6a613c54516f112460d8849097e72b9c10c4ba9975207d45f94c23802e03ba39ec0d5057a1cf2610c16b066530662e185bb0b92173c76f826703d1303e020807c981b00ec02c4c0b9d320642604c5790a2d077e29a81de980f12f42364c05894e112422d4c039dba18ca5ffc0e50fa519163228600956b2ad42774bf98396123256ecfc31fd22b725fac147027e34025f9c1f31bc516d62e7846c888b197c2da844483bb067c0ee4bed840239625f4c3c71c5d2f9e3b48fa08d3b153434e4be5889603e25f1cfa905612f8666483f518b91e8625387a097bf07cc6f34bdd897a1c9a5edcd3d1a9a05046724bd9877a36225ebc5010ae614625eacdf503e638425e8c4bd12512f3e1dc8e28979b2f346cc81451a152f360a3813f19f90e9e2ef83a6847b102c11e49d1889612f44e84bc98bc618ca5e3c4b109d52f161848ed697872f0c6308c4b0282317a5e1cbc3189e05146394bc3828e04fc6264bc1976a32b2597c57b165d2efe1de83c31af12eee63683b518d52ede2528636976b0ef41e18e24975f161c3144ba99bb207dc6fe4ba783e207cc6534ba5861e1a3c5d0c33b173b19d43ba4b9985f60d625cbc05319012e460fa81f31bc1003600683ac8f9318843e44b8f9d9a0cf25c5c21904262e261508b8585fa0bca5c1c19f03bf09840ef4b7f802e00740118b7d9cb611aa5bdce9707652de621b83b296ef026c04c85988db70db41f1456787b2164c2b386da826b125c09a4b71818601f25b7c7db0c012dae0c784f696d3146c31e856896cb18f437d4a4385f6290a5b1c84d01d2264a59fc073167d2d8630782fb0c512d6e22585f70ba92d562bc8b5496b30e1c5abc5010a2d2d561c285169567058c55944578b5e115c28f43ff89fe15e428b83ff0c9a1c6a5a7c57d00e62d3628d862f08052d1e2fb847696871294262849a967f053c376845e967b15ec0df827d04592cee187833c966f01040424b358bae1214258876a965f06fc290449983b61262595cab509d52bf625d8afc964b06341ae44d189a22c4e32a845a8f5b15f43d64817902e119a585c52d16131d2c3004b019a9234e40a08cde95fb16043e3482f8bce1fee2eb8fae8fdb1d2c2fe47958aea1e523f1c06900da0924121858715e91e9617f806900da0a443d247d3897224a23e8cd450282335a3e7c2790b391f2e2eb83110d451ece0c682d68f071e0c0df87b28f8f01bc034841283a701a4036806b026201cc0e98cf7043a33d23d6c5770ff51e9e1e885688f43112422e479d87a215b20e9c06900da01ac6788da1043e368a04ec09f013a074c19a8019013a04143ce806900d61e9c6d58155160114f629e85d48f3b047408c87ac83a71e843e387a1013a006408281d30f391f263a3824a8f4b160c12446b38c7a1aca3cec78d0fa20c44418478d85a22c323c5c51b0c56145a0e9c7c90f42027400c81d30f3a0c0c25181050fa61fb43d2878d0f160c443cb87cf00da01ac6d4811d0fc51e3609887ca8f17175c306878d0f1614cc33582e90f9f08043e747e380d201b40358cf51b26051c69b47d38f421f1c3ce47c98f3a074c3d087e30f8f1f243e983090f8d1f3e3e78311105d1f2e40d83110f952bd6008801b03a11f5e3eb856a8fc7189c311806900da3f2a3cec79d03a6027404f83350fc52036306852c8fc7006404e81050fc61fb6313811902aa0d5a3f1c0190f5a06043d3c06900d62bf23cec7a70f391f365808daa8f4f027404f832b0f422bdc3d347ad80d201ac3d4c7e30f511e9e59287a68f4b0a6c3ce41d3813a1e8404f81d30f4a1e9c19a809d00321f2c49481050f5a0c4440d47ad80d21eb43f1818d0f9a1f9e6bb81451a551f8e5848d4b028a34223d6c06900d636bc69d8cfb0f9a051c0c68d968f4f1e843e585e70536027c04e806906561f9c1828b23056e2c2417286a78d5e1a9a3d2c09d0032074c49487a1013e01a403587a706561e943e381310fa60c2469d8cfb028e365c0c08daa8f4b1e943d687c9860a0c443f647ad826201a40358d3b19f6051c591847f0fc51e9600c81310f4a060458947a7813a006408287a7031a13ea3d4cb0b1b2d1e9e00c81d312521e84034806b0f4e06043d487c915e91ea63d785e7053604c43d68019030224a41888b1308f620323d3c1d312521e843d387c902621e923d3c7af0262179c49487a70f511e96034806b0f4a35023d3c47b11761e9a593c6490ea92bde2f3829b02621eb61728eb90d611e9e252806900d6112423d845d0f4b36740a38d0083a7027404f83350f5a074c3ce478b8aee1f3a0e9c09d00321e8408281190262074c0aa87a483a7) (ReplayFast.packedGroup 6 0xbf474e84090492092c1458c471d661c040528169183a3aa46e6470182721c02759c2f105ea0a9c68581d09d4b05ac7524ead8256127a753c98f132625bc4a489911332265c4cd84c50ae60c3c3544e9d9d3a00b40b582fd1d4b059c17a4e9d85fa00b474e8e9b0b7e1f7a74ec2fd005a090409c80210552307417886b7814e1ada120c2fd0c1e0a4412282491b4a10241208c1d0b7e008417b8e9785e23a3e0b481389d13182428085731d0b3a4c28c4a9b8fd62a6c741c2770b393a062b98b5a96d31824280857316d12a6e3f58a9b015139f62838e7b8be617523efc60f0fbd21ee0be817710f539e60378e6f1cb631ce25e8c72956b181c55a4e65842201bc7378e5b1cc933d6037802501de33d2622c4bd00de119c1cb836d188a0092732c2111cc939be25e839700f6105a732c4bd00de119c234839706da36e606a80249a870db42334d0b8026005c67fc139014a307267dc72b0cfa2d5a67bc5d70bb226da639c39508cd31ae1878d8a970305c419e47638ae61d8a5b2cfcf0bf51fb616d8b8c8b3f17ac18786348adf0dec60e44058fd61672191c5f308ed0b9e2f9854e8463182428185e520361fb20a4c6550e3500b6191802d029106e60dc859f0b4215b45b284a083731d6c4e386f518e500b601680a704ca342a016c5df1a1e3a8c1f5821b0432005400f8023037206ac07b8c1d091a026c0528433080a101c02d859d04620a44314833104120d7c1ed8f511de206740d38051005a30ca0a4cd0f03fe0f345c085db19f605246808963133e26e409887610df61bfc31e866b1b2e0b9c174869913660c0c18485b10532253c2fa89750ade0b2431882cb0e8603cc5b18d428293259c4d18db902621bfc32e866b19ee33fc1738c6b06060bfc148835906aa05c4165814901d2214267dc5db18861d6c37a8db91a0233ec4b18131133d36e64b389a302621d826bbcd770edd36362f4858d1b2e36e431e83031b1936e622486090a0617a46cb872b0e5e1a1432b82991b721d82731c74d1119392e0b38e2b81ba04e2712c30f12a537f623d876a9bcf181c69e4c5f8bc6317c3954dd98e9a18026dcc12b1709053e47f814e971717bc23b4ac5958a31a222cc503138d0c8e75181ff079a057c22c8433171612ec202859d045e36e46ec8323091a34ae2e785c308ed0c8e6b58d2b064634044cf89b91b5626da6f0c449168537664cb89a3135a27044e18dab88922d0c2f18daa9b7302941078ea31b71375601282a91ba3114c2ea4db98bde10f423b85d301c62e141608332971710cc1ef80a50b3a057c6dc820f171537064d189ad1382270c224847b16863afc22d4db98466105c0af82111d4601bc01281390732083c30782fd1b4218a42df85b70b7615645c2854f058e0cca5c5c6b7055203745c24ab38b1a1a4235bc101066511660af8c1d06f60db46e08dd104660a4c1178757091a375430f86b7045e30741bd83790422083c30781ff079a35ac5c582ed1566175422c8db91bcd2e2e60e83791d46376235bcc1d06f60db4117848d0526084410781ff00de0f3469584590e3e2d9c108820f03fe2e145c582990bb6155468084998bb6229c4cf89b91366253c22485030bd2163424c4459879a07fc69585db183a008400b80f706da01bc4d18979135a270c22c8449098a1adc5a18b8b0cae254c3b98b5c9bab30741b68233082d37466858211183a005c0e88ea3183a0de46e082fd049a01bc10780791bc202a26dcc3231ad607fc0be8d010be6267c4dc84291366131428ac58d1ba911665b38997134625e44d689b513861164262817d165636e428a8dd09bcf34044ba4de3898a2f9a6f0c16b1bb32e142e38476958f2b1c6584dcf9d7a3b6a383c6f50e0d373600b81d09b8330740108167027136ae75e85fc9b5316dc31443239a0226a20afc2fd041e0a446d28c1d0042005c0af8323049a0a441088d0b03a10c8e1488da50c1e01bc03c840901523a6419185bf1709057e177813902be0d626d2c4330b3936862ee86289b333ab430047698ed217ea6cbc5030b1a15ba6c9c1ab091936363b886349b171f6c2ff4d79873235d60e4848c9ae735a46ba86311ae535de3a68fa09ad7175c2ed89989aa70a442ce4d4d8b1a15444d54d4b808e093269ec52d1a771d2c7d049c78c12271a67dc5330a3619ac31e8cfa9a6f178c736486782f2219a695c993132e34a62ec8d009a3f05f40a44d0f836209b410c4d0b8b3a09c42a885989a1309c42ce4b819326265c62185d9170134063048b818ae62e02272cd511b1213946c64cff92ce270c34c8952970314044e34b5b8c0e178c3b54ad5970230e222ccb5b09c2139c56a84591aa52d6e5ad8e4909c6373267ec5e30bce255a67dc56d0b621404174896299ef259c4ea89c298d725e42b98974988718343048966987b22342ff895697032e042728c4296cf181c5afc60913852d6e22c8d8b09c6353a23ec47b08fa214a59fc4b5167d159e2138566969f12dc5a74a278bd6289a5acc57f18791f2630e87c887ff0e141ff44d5883e1352560c573158104d60ad813495af15cc5ac4ad18bc22d6a46cc02b15ad1ade1348ad08d57129446c425b84b61ada351c0bb0d550f7621383dc8577175c35141b383660aea1ebc41b07ad2d76187868e8d9f05bc3674495815a12525a9c0031d1d2d46031806716be))) (q (q (ReplayFast.packedGroup 6 0xf344cd84c51a0215fc756802d11ca15dc7534ead879a25fc2ba8ea78aa23bfc4ca4d01893226444c7899b098a26642f184a51ad618241e689930ae618dc6808ea70a620c0c0ff82a10cae3ab417c4eff9e1e3c4c5234ef98af614b272bc9a3136a23bc4e089bb12a6182c2bd8f389b830e1c5ab8b1396261c6a6c6c62702723a6a37dc57f1eb118be7498b568933126431285830b0219041f380a70046084c311862f09ee008405286fb1486063408246fb80421c02317c4990b0215fc1e686fb0aaa363431783fe9b1b12642c0864108661bec2aa857f079a18bc72b46fb893216042bf83cd0df618bc4da8dc10716262237dc3cd093215c431285830afe160437d8ef8987b079c2a746fb8c1218bc61e86fb13163c8c47846fb8a0218243178eff1b1a1bec79189829dff23a437d88e6987b30f44db4ef98c5e263477f89b887ff26d44d6898907fe26ea6c9c50b1b253b9e23c838708b53b6e251802c9caf3b4476d8e571dce1c4c56b4ee78dea18547b14e57935226144cf89b3098a11042c68e569db726c44dc898d07fe26fa75cc5df05fa1f7c25d864107ce029c05284331b4a00841bd836d1aa61c04117848c9d3b129c2598a6a9cd7011c1d14e6382e213e2523c58d0bd218ca3b1c38b13e51bee22485010bc618242ed8de1098a1be437d86570d0a18f43b982990ec6291c76b4dcf837e39b26c6c99d130211ec7354c3d933e36ac4d4462f894e12cc2568a6289330f3424c862f187a2fe41f385510aae3d6453a89c3134627044d689bb08f2373c6f04c3d893218bc25a85db079a268c5b389c3136a23bc773857b0eb61bd46f08f5f135918be25a82fd005a19041f380a7014a10cc010837b06da354c380862f091a08bc6d2462f879a126425a802d1386181c25a85db134626244da84490af20e2c269875b0a36198c37a862f08be1d840a2840094eb0bec03784bb14ea2d8427b80a7014a36942df834b1d6e0bc409c801f04252dae074885494eb307400b84bb0eae2dac03e4499896a126453a802d1b1a3c0424c8a75096a00b46c686090bb60f343ad86f50c2a3d842ab8c3c9b1b15dc7a28f4c987b15444e28f0f137929d625a806f0c820f9c05380a50866008409c8a7505f6354c75b8bf91e0d29d632083e70042029405384b50bb60f346c68a750a263ae253ac6411e2e18241e6875b14ea185474e4a7587ce008432080a5014e0f3417e870103fe29d422c8f46893312d461e8499005a398c7808c3d093212d40168e630c12176c1e684d30eb61d3437a8f610aa23b6c23f888c9db726fc23f8eda9cc70f342bb8f4d11e6177c5b084bb1eba23a437c847b1cc5126617d8609096a3a8c32083e7014e0294219802300420dec6a9821302722fe45218e9b03ce0a642e3854f1e06126261ecef918793d764738de111d13be62b98609096a3be2380c1390e0130f630484b50bb60f3461e802d1eba1d6c37a8f591ec13d8e78789a11bc226aa7b0c99f137237844d48f5f897613ca7aecf4d1eb32fe478b8c1c987b182425a85db1d460f3432083e7014e029401083791b1a30f45fc8f58987b0f3432080a7014a0f9c0108d8d027212d41f3836d06f60de432086090bb63a8c1e684d30e9a3d742468f5f08fe30f27afc2fd054203046d24f5d8c12176c7acc75b0c2a26e4787832313653a764c689851e1e3a726c6c1390bb615d47688f0d131a26042a882fd130e36340ff87018e020bd27abc5010bb225fc25b8f4f89a619f45aa4ee7896a2d9c7734f4d8ae615dc4754f4189ee3d044b74d3d8c0e15dc69e4f4b8aae27027a4c6c50cc2044a7a3c5570aa226f27a2c55711e137f62ed8dfc962b176c58a4dfd895a37f27a0c2fb16c22dac2df81871d6a02a42ce83211e81196e379865b02253d0e07f88509e8309c41784ecd9d9a25f279fc17d02ee212a792cf2511e53cf60bb8fb49e770dfc5ab4f398bda17647d74eef896a3bba79bc58b0b393cc630487fa9e5f175c69e4f23871615d42ed853109a63404326867d0802088c5604b47888e2d1a78fc51b0c7a3c3a48cc57312312fe6011801717f13c5e0538f1181363baa787c5030b1a15a2786c5770aea238a783c3030bb63c0c4dc89b711d62ba42aa89b29d73140476886090bb6134c33e8eb91e0b0e2c6044eb9931a262c2aa8eb89e073b44780c6091df13bfe1c585010c12176c77dc4d30cfa302277cc5db09a619f456b4ef182e213da777c4b712fd29d66808e250aaa26da49ac2fb05420c7c179491b926a15ec2bc891a926b24d42be8a74923315dc2ba89189dd70a5c6d246978d2e08aa773c5db11de26d44c4857d071601cc298864d08012fe61bd836d17f13b961cf848c8f9f162c3e74ee1807e01fa515c4b714553b7625b8a5e9db305f435f4ed3861e1afa768c5751d9f15cc4c243e38132029c14583e30492005c03f4ecd8b1a25da75fc58d0b3d0cfe32e867502fa0bf417b82f102560c0c3b2833f00e209e41244ebd8aea15cc53b4e6b87163024735888c9d7326144c38eb38b1a2da2752c5e50bf93a762a8898687ff11041ff4e25930a26d44d984598aea1162502ca0508c12a7630782a115392a6e71289c28d6f10cc2cc402d85fa00b4752802d05fa09047598e9d0812092c0e48eb9038e01bc54d83df004a008435b8c1c9d730bc417a82a91d4a04e2759c02d0482) (ReplayFast.packedGroup 6 0x3706063805e923711e46e049199232246a744c5d91d113a9e01e80f49cf31b0c7da4e758bae2d6a737c4310c81399622885d49caf0f341bf840c9ca31bd424e46f98df2198c6024e498c1618245334a0f9d36283c1794ba584fa2e92319c52d0eda18ca712c6070c122aba31cc52d0eda18e252fc1ab14fd22ee2f388bb1809248e75785fa9227244c2be85751245244e52f857712252e2e7868b8b11dd261e224868a8923290c248831f130d350e00a8023073d200e2248802922f350c2ba8577122d350e537857d125d30de32a8c369a3f120443a4a87890a2a1a685ca87091221da680c47913ed33fe2428a36999b17944df4c45987a26bc23c8998987b121423f899093c711fc4f14875910211e443a4ba1953a0bc24ffc5e30bce17944ff4b8b8afa26225a3c2f305ea01b454e4b4380d601b417a4a9d854e0aa40124a7f84ca084a539c75b0dea399a52ac5df0c1e0a9c28585d4927f24fc2ba8577123d24fe49f857d14fd271e281858d14aa2b4a49ec93d0aea15dc48e493d927a15f453e49878bee313a37dcba10c69113e285850716f50ffe1b683e6867f112c5c5402d805a3d5c19f83cd089e268c4d684a50df60ffc19f844f13121bec4da85790c8210cc4c38f01135a268c1f3837b005a270c2eb89790bc61314252860f0c6e3d1454d46fb930e160c19f844f131226b44d183e706da0dec320809b1d4612341f786fb1385261e19f89ad1346129422783e7079a12644c383ff938215541ff4987867e113c1f384990046190405389ad06f610cc751802d0bf2268c25283791d4e395a40bc5790ff51bee22084c51c9239441dc8ccc8d5312bc2528a66889f113c01645158b061f7a24dc4b11a3d0de63078f44867f0cfc0168ea3089e0f9c1bc8b8a889f17842c084bd089e30741bc8d42889f2d843ef8f16867f00b47ab844f07ce0dec1bc80230c8210cc053833f1d4600b42f083cd134a262c4d789c50aea131477f8a9d1379113e01685810936399425e844f0a2a119a24dc33f135e18244788577005a2a544bd89a5138a13142528ea3079a1bec67b852d0eb61db437a8b5d09362d1c4aa450f8bea143c2ea4515952a0e547a3433f902e0f9c1bc80170042008c016833f14e6190405383e7004610cc7808213148629d476882fb06f600840528ea300de0f3467a81391d6e30f418185151e7234044d589a1098a1aa228ac9b91a0226ca19fc02d1eae205c622833f0a0215cc17e83e70042190405280a70bae0f3467a89c688b3014c089433f805a205c320843307ce00841bc836d188a33fc17e80a50136029c2eb8701032e07fc19f84590aea3b444c0896d130615440be84c50a2a261a22cc3e706da0dec32084331d4618241e684590aa22d0a22cc1ff0bae0f347128583091a08bc2ce433f879a0cfc4c6855108b226fa67fc4a308cd31167758817805a2a5440b801f0046307405380a5188a0bf410887008b8b173c2e28f58988b205c0118c1d013600540168a951e8212f42c085d71d4618241e686fb19ea01f47a684d3082e2d0c33e8f3a902f00b42c088171cca160425e806f1cde396c54a8c451e8e119a622c5811cf130f661585c70a9e30f4248827305e930ae74d82f304de084a40bc02d152a3d04751860900de0f3437d8f4d19ea2d0c69481ff102e31142e9844d19fe396c60e8d0b014e02946154c45805a2a5437d8c44902f0f340168a951e8233d43048ea30df63d345a18d2903fe14042c08817089a33fc60e83291e21205e2eb8cf509a619f425e88169617175c5854b438bae33d43ad86f5133e26e44ba89a916862d1c73a4cf5896212ac4ce4a73897213dc0c68cf494d729cc25284af14d52a562f08581097a2d82539ca7309522a52747c44109d1113e2e9844f19fe3a3c17b4f5983c6153a4e3c70103fe271a3b5c5d70ed533fe2e9844d089e33fc17c4f57897213ca54eca9d1d4d3bae1f380230c82029c1098021014a026c38086251dd53d1e17e858106da101c60e824b014e029462387009e8b0a845684f41897a13ca79cc8f30bae3a240df88ae9e470db4789c04507413c3e2588a4c9e0f178c2f28a7a9e0706fc4524edb896226ba759c4b7096229c2740c4b1096e28b273ac94f0a5a05f41878ab097f312c425b898296d312dc4c243e3808e010c236433f9da233dc1f082fd0b0618241e6898d138a25f44dc89b1096e2da469485330b1607fc1f1833f0b8e174415382a1187a255c79c89be893315fc5fc402d893200b44cb4d53861e39d2016c02d0aae00b42aa8499131e12ac4c989950bb20f34759899a9a0316347878f1315a52a0e54184a914c1296e2ba857314b5057e2ee860f054217c42ea402d89320f34680802d0bbe15fc5b08a7502be12ec2a88d529b27364c1094d53931e266c4728991132a15dc7834a758afe19041f384331aa62fe2120c5770a59057e2c0815f048100b678185811a0212644c78d6b1332266c4c9802d14ea264425284851d0100b624c898f0b020cdc03782911db636940168f41094a2642781c4991e053c1e2628efe9e0718244c98ed11ead3c062c18d5298bf317c7874eb99d5e2232756c2a105f12b0e2b98ac316ad3a9e2f98c3c9a03340424c8ea7132615fc75c86fa9d4f34047af8499133635ac4c78ea3079a0f9c4bf837909523acc19189949a0312644c78991094a)) (q (ReplayFast.packedGroup 6 0xe6c6ba50318496031403f4f5986123d6471c502f896214b2715c9990716262a566ce2b159a047408d8adb078e2fda80fc2750b39405e4db88ad037e23c27d4c8a5135206fc47446e5808e1b941d14e2b8c3e13ec80f4acd8c3e40bc80b848309122b3427d8e2a959b37045664e2b8bc22642566d02f021a2b6c80b848302c2177416d85e1131e38ac7d48acd0262257280bc0e9202d40be81785dd10a540be2f0902d88fe211a815c61f09e540a61e283c7182d409e03c824ca04b13fc3c55023861e1f6a809c01d2025408630f9015830a405280cc61f203118be2b9862e8fb7179c3ed501f8bba1784622501d8bbe1784365501989b213ca80bc5dd0bc226624f9c5bf0c4227ca809c61f0bbe178430e801100de104c1d249f39a3a027237cc5ed0df121e64f98878a01f084417b500599160efc6f846df802a1b7a7e9c03d0109386e80289289ba30f0c70d4b279ba20092565c43915951a7618885e70d3a2c9c7d0469d83b63f4a140c61b0c2e09140ea41c3816e09440d0802b043a07dc140869d038540360d4874ea01713145e450099f260db400246b9889624a435c8466917711ec45d50078fa612e4802c04508cd3656188829b05c533e68028d9519f140160a38cf899e7051c09f8cf2a00709c410c4eff8bda076c77f4b9d973a2cea800c5db096a14b269acd3519b1351e6758d410282354269acd350282351a67ccd07027e33e26cac1451b293ffe0df89b69ffb253c0df88dc9ff7007c0774ff9803a0e8235cc0d5008a1ae27fac5410ba906967cb81a484db004c1364ff385360b92136c021074106660638161033106c60d8826d03cd21b67f98a4f02f221b27f9c17d02ee220a60ccc1915da12327f8c42d084213a20a1c58302853fb613a81ec88c312d407484608cb7196c23047718c761dc27f5c58b1e013fa6255852c9857175c25b8de68a331404315863d185614627f3c2ff05220d62760cec109393f8e2c18b609d7b3af4554857914f93b7e76f81ea9fc3058408e8192868b0d143144fdf96ba2e7471c4fdd8ea63f6632c8bc69fa70a6c15a4eff85360c1415a4c2b985606f40ff82448b6b16d42464d798c8216043ab45698ae615a2615c57318552d5e2c48d78920315cc5ab45f18b0a2402208c5f11dfd103e2088623081d3be62ec8ef8940b176c5024fcf8952134a7e6c1770dd91f6e3ed85fc8ddb12ac22480e908ba1bb46174acb84d62b2a5e3c17d178d0a26126824b05120862347c4c50d1d3f2e01d805c882b01a403784149ba33de46e84777890a122c3bb4fc99e5200124f4c9e313d1295e2cb82189407280c52b4fc78c8200127e1c50b1a3539962fb8e649f4f2644602899c9dcb092c126828b04313b2624288a48ef70b843bd81a69c270e5420b4ddd8b523b22518c57d0aee28c268ec06b00da3a6a68dc57f1dc934560378fa6843f087c7098d1d0446379210fc21f043a089468d421f9a2a087c6ee48f5861e0c2447a4fc186120b920eac2e1000a07541434fbf895a13ba14bc095013e0a5a7dbc2c91f5f03fc16d4fad860a255a10ac26504293c660538f189f5709f40fe4f2781463c9a382cb770e093c6604d82968ef73c643bd821f05613ea649a82d682cf059c06e81048ebb007c3ae4fa786da00927d2c4c117cd3e8e1f3850906da1232772c01500463b927cfc29104993e765bb859c9f330a4412283591ef709bc10c4be39ef623c20eac1d517c5081e2b282069f2730740024f918b9e12324f1c48513c53e3e13b8598955f10d41d94941955e2502501ca29060a280a71cc309067934f62eb8d3d1ed938de7118e370c6238e27c2c8c908f2234a64fc8d3088223124ebc5f51ef2175206dc0db13ad321616d80ff05a9159e2b2856695d3176c5744b91993e32145c88dd69197232c60288ce9efb026404b833095d30c245744f7b92d208044e04aaf955e08045144dd18bee37427bcc2a31ef1340605283b28463175c1184c9f9a02327a7bcc2a5004938d613a81e89a3f0b6c0044a0b895e347a4ebca0b0622275a68fc44109dd2a167048de903e632c243acd1f10ea121c5424e319c6a38c41de8cb09eeb09bc7e04ecd9d9a25e2680c1f703e2323a67fc5f708a60a942ea4a8f951e2a1e23f8a8693d334044f44a3d954e28f423c8a4c954f11fc67f4a8f951e11e45534dfb86120b8a64fcdfb1722327a07ac04501e9036e18783091399036606c80db0ba92a8646981db15413dce184889a9ee317f47d08ccc9d3b251418889589aef35dc5e446fd86421bf2541ce9d15053dbe26084f287bf3a1c3ab83df1d1920f623f848b10793db623f848b10e53d9e1c3862e9ca311242538e509ec71c5c23b4f61931a12a44d345698a0215a2788c4331e210cce13483329ebb0c3c19d4e519ca21d6a7accb9d0c693bae6268eeb16793bc62608ef09e8f0e145974f458a0615aa7a0c1711f4d29be2548a6e94e718242548a72985b17cc2ea850d8a1a30b2370c0470dc13cee2d9849c9b9f14042b98dce8ed3178c3b446dd808e1b7279cc581082d33ee67d8c2a95bb068c560c25115b905260a48ac09e2f03944944f1180de02a2786c5811b4130ae280856a95c7183c5718c2a9dff0b3c21e462f8c1218ba775c6670e393b460df88349d5f11e41c38c048c970e1c32546f983b614e2325c6f9130d0f2e38d864b0795) (q (ReplayFast.packedGroup 6 0x222c66f81a31e16312c00f8f5b04b6086c0e7852b0772338a006c02b001a33741338cd9009a067c06e8cd300c6003c0458a8b049e3f5a045c0dd19a600ac0068cdd04d233841328cdb05be099c66c81a3014e003c0108f5b04161594049400d801a336466f80df01c2007c161808b03d50036015809900260034060c1f51549003650180c119da10b40cf804d01ba334c031800f1eaa3d4c7cd8f15019e339429a800d03bd033e01580a701c2037c0108afb15f214fa060ca8b009a280c0cf802b01ba334c031800f1f36190c78a80c119c2033c62588d90d463352060c26f19b6068c0ef80c0833f0374669815b02a633b466a88d90855033e23983ac805700ac07080df00422bec57c87ed0a7e3392049cc1d19cd00ae12e825900563364127819f19b6068c20c809b019e338402680dd19a6018c00780cd086a10bc21b8ced19ce33bc0ad84970aca197c049808705ba0f7443a8c4b03ea337c3878cdc84b3093c0cf8cdb01ba334c3f68ce5086a10bc21b8ced19ce33bc24b85651199067e0678ce1033e337c1608542833f067c218801f005a08620cfc0dd19a6018c00784190056336402683cf0aa6033400f8ce704320b7409a8ced086a0972067c0dd19a6037c066801f0606033c12c855304be10e4219819f19d9097e06780e101be2bec57c853d0b32033a0cfcce7026a0b7c0cf4259849e03746698159005633640268063001e21c41e740cf819e093e4e98ce8833f023466d40cf99de03746698159005633640268063001e2a2c1e78f550ac63d4c07d80cf19ca0d846718fcb0da9033e06e8cd302b211cc6768ceb0c62135467440c188e63392046c219170a084a015c8d10055022e57c8afb0be63fd2015c01f03cd003e007824f003e079c007802b19de098c163402b801e093c00f80ce801f093c00c801f142a3364129825919ba336c00787eb0425003e66c825919b6093c00f821904c233bc2198ce7086e33941b2843919da33a412c8cdb04a6337412f8ce1011a022c06680210026006416e8a9d05de0bac6698497026a19a4336808707ae338c0608cd7033e003c015874118952afe2198c1c954b016c62545c5854617142874a8b884233a212ec7ed19c9081e12e8206942b28546258ce9012e33ac39f83c119c528566748a07878e33aa4e9c0b9017a274a501c0bb016e274e66a88d91895222e66d8cd719ba090c10e888a80af03f402b49c98196023a48fc41d19d1236606388d8921b09dc6138437003a02a247ecaa508f22a2a163c2c719c121c6674841d083e21c467248f5819202a246cc05f024e337a468c2c319bd21d61b1873f19c521c62398cec8fdb33ac1dd8ce88dab312c1df8cea8a87150c66a8181023a037466981590daa33822a1c15302ae334c6768167023e10ae2398c4b075b33ac1df8ce486c314d41b0842b075914f62a1853c8f931f2466083bd1c8d1f261da83b919951a3643a868188fe122c24288708cef15ec2bc891e8ca733e458046519e062342327c8f511fa0c1448640db81b6280a2b3c9d30622281a0b4c2fd02d1153641d80e911c9125655f8d7c874b0e946c283f519d10e961fd83ed19cd06d601181b51a360e92056cd0317f5015602a8291015a2f6c07f8ada80ab0a4c14880550a9a047c59c8291052601542a6811f092915362ee82db0a9902b614885dd190a02b22a6cd05092b2b345fd40ad815a2fdc1e183bd17de2c5c5f840ad815a177c2ee821b0b3615642978495187e15345dc854b184a0efc61c454d83e62e0c340854d11b112562ee85df0ab2166c056829101720f1c1de8567092a193c08382db17f5193e2ee85df0ab240445de854b185112561e383c30bbe178410d864f0ca612541f5839d1835159e297865116522c6c083854b160e07cc8088ee3170502b62ef85dd0b06272405685670786166c34685588acf2724056822f0b061f24056822f1392187c2ef85dd0b0615642cd852f0d1a2c845e98417187e0ee412e8567184919462ee82db162105462ee87ec815b272458180ad00c2160c310824b0096187c2ef85dd0bc20a4c10d85590b362e6c5d183c3077a10845c98b95073a152c1f58413170e125421782610ca2304c0a88676939308ec4e48a1507862c5c5c94a15939208ec1de8b94939308ec5cd468d8c3e086c1178a15182e105c5e58c1f077a097460889c90a960f843288bb1182a1a340d182069863011407b456787c230c41b183f50acd34162ee82db1671340e5668b3895b7177416a8ada8f93177c31085e104961f247354aed95e22bb41254bdb8bba0b6c56d47c98046005c3e44b178082407250ac61f0bbe17841ce804708260db41d149c9882e2c5c60883e1092a0fcc60a416985ee05a41784839830a13d241bc839106d22fe184830f139120e60bc8177117d20de41c817d106d27ae4f58a15060a28fa582c0c900bd29ce2ba8a72901f112c73d4805889203a422e47f5960a351a3f7c4b5096e12c43f78afd10091fce40787f5094a1fca407c4a9095e203a5cecb9d16b9100e0398402979b12c476c47d18fa234ca40dcd031b1e05146a2480180da01ac15082f68fc305146824797979a2f6a0e9c7e1103620040e98796a06b0bec17a5033804600841554a938c1215d425b852c942712c425a8a1294df12c451b4a41896212ac52046a98d5229bc5494d758b0e) (ReplayFast.packedGroup 6 0x1bcc37584d10c5618ec33a8709053a0a7c28e86f90a760d0419e8ff103820eac13d827f061a3caa1eccedf023a36fa18bc44b17a23b7c0918dbe862b03744d685ef16ce268c25285570aaa10f44da89bb08f2265c5018989097a1ae20f1c119092505ee0f189b51e96268c06e89ad13861314242817b0b16247a0bdc0dd135a270c0f189b50afe15444dd85e90aae270424285fb0e961bac0bd84410b3a262418a8317183105ee4e181e3136a05ec2a889bb0bd2155c4e080dd135a12142fd87530cb22a7c27781791e850c564e181e3136a15444dd85e90aae270406e89ad090a17ec3a586eb153e175c5ad829117160c5418bc37f072a23444cb431581ba26b44e18a9f03c626d42ab89c10bae12145ad829117160a340bd8551137617a42fd874b0dee15fc3dd8d931486259c18a84bd1346265c0988802862b15fc2ef83a70e32105c1a18fbb019a12320bdc1e3136a15440f189b513763d2c4558953138617ac54f85d70d3a17f46f389670e961d243a98e5f0cb2254c06e89ad090a03744d689c307961bac2eb89c301ba26b45b38a9f0f6e1ee45678adb09d613a45e48317062a23bc5c5817b08423f5c4368a951766268c4cb8dab07b230120f1cabf01ba26b40f189c1153e2d9c4e185e30bf61d2c77c88ef15b60f2e26289a283c71e344558555137613fc0f18a9f01ba26b4428817900a60f2c4c48a951572265a0f1c5551376310c54f81e3140626220f1c96718862be44cb8adf03c52be645585d90f762a7c1d682ff11de15ec7498c4c95bf03744d681790dda268a1e5c44107952b6e4e18a9f01ba26b42f18acf06063f9c7a085fa959f1da44e146978b060a4434b8f9e87972d541c283ca957f03744d68485090e078c4e04abd8962134a55cc38701d2196a552cfeb0df12a7e06e84b11359078e3c688508377078c0dd43d987020f623b1c4b30ec52a2e2f9844b08ed28962eb8de6942f16243ef4a1589fe1be2445c5df175d03765b380dd131212dc44589c1141b155c2aa89b5140626ea503c5571369280e2ec84ff0af23d3a4e9c04116e1037606e8f5e9117222c06e84f2911712e425d89971312268c23f8383180a19543a9888a91b3178450b48d1980a268a3ddc60f1f2e2cb44b38131134513de7dc8e38880b12ec27b40dd81ba10144e0847f11a2265a06ec4d909b622ac20289c101ba236444587550cea167413c87bb1d6a1fac4bc88ef06763ed454d81771e85247e60189c291b3162c20289c1098235dc4e148d181ba12e427d85e1080a270426c844b1386119c7d089c102e213043a487551cbe19d45e48ed70b160c0c2ce900904f21cb41a089788d932e2c3b54405961a10144cb84b90d7110162ab89b50aaa26ec45589c3134617bc26d84d901ba13043dd8449094e0e1c364858b11a22144240845b0dde18ac597840491a313042f789c3115615544dd8557136a268c22484a70d92162c26d84d901ba1eec2088a0d12a625e45d28405880a23ba364c38709fe17a4512845b090221442088a0d12a625e437c877116b9037606e862309f503764e18b670afe26d42ec858311de16044c486250c4615c42608171134612a406e818d031e020c03988510b0623bc2bf89b51156073402f81bf00a6314206ec9790a5a1db45ae89530d7e1eec181830912ce0a8417882f30256033c06e86c9132d222e44689c283bf077c727420b85fe082a0d7c1af0a4a1d3a43ac39d07460104743487182622a7a436c57d205d1fb625e84668d93178430785f708960de4803846715ce1b221bad03306e91cf606a8f628e6b13fc7824371889624a42338045074200841b8836d06d611dc0b681191f02041439e800515a11c3e306829b20351b5634186f88d67122444646a38b1a3d1234bc1cd03a2160c7f2466d895e3a3a334c5731ecd1326242843f09923ae22a3c5471fd9109e76b876d0d5e1bdc79d82e484bf10c412f402b884e00aa321ccbf07e632f2318c0990e6915ae4ca80e9109d158e06180828aa730742074425884a2af2195c163032e0264195454389a616ac28b453d8ad61acc17144d588523e3c178449791fe30ba21ac0c3085f00f403f442b90da06546e54419894a131456f849c87d30fa420c8c7f03e636ea20cc1f703e231f21f4cdb318f607d46d843dd807201721ebc60d0ed50dee1bd83e6875b12f478643638b0239a21b0c30502ee1f6a177c397180d0bae2d58e6c858f05dc5b742bd8c4e4052135c5e3134d099620b841304bf0db460e425d81fe064212dc02118450966074898e82cb01bc2188164849f0bec1ab420b85220d520efc7c9078633120e7c44b18e5067e2be8073096e1a5a09ac5870919038605d8e7081af08046ca40cf8c16176c72840cd8ba2170c16440c184ee2b3a049c40707fd022e06b813880570d8c55c400d99d200345038c4a801b33a40068a1515f62be40158ce519be047c1f4810500ba026c23882bd002e14fa015c3b519c600ec66f811f00b9003e1b58c26801b003c066802101ba334c031802b033e0034677826b04ee09c413a8cdd19c2336c66c8a0305be01340458ce508e633b455f8ce7026a1094796408b80560034677827519b209ac66e800f009a280c0cf80dd19a6018c045891f1fad022e015800d19de09ac13b80df01ba09c417c8cd319c2336c16f80130132337413a8cd90182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc4a140b9804e0bf405c842704ba11ec4b0425d85fe0bf405c8959004e09744b044278c4e0bf405c80e51252257215ec5030df109760be8c6b12d502e601382ff01720394313825d12522a9a12ec02705fe02e412e8a4112e204c4224829b0c1a179c2eb876b0bf61d2c357870f05d2157c06e425d8c4e0bfc05c80e5125225ba05cc3050fb60c1436086af027e3fca013c4270172009c12e86b1057901d631384f309f6130403a46b18d6a03943e986b08d831d2c76346b1860a189c35889a7133604c436d8ff309821abc27a86c317011ac618286b10d5e3fcc09f8b228d6b03943e983050c4e26944cc8f6f0db50af6013842704ba189c05c82bd138a269409886990d6a19ac31f877510723bc45ae42bd804e109c12e862705791ac631386c30eda0cf424ecef117890af62f383050fb617f40b8874b0e9213d43578e5f09823fcc5e28131134d097617e84270172009c4b58969061e3e9431384f502e21f6a013c427004e0bf405c894312ae0c2439984c112960af44aa40b9804e02e44ab80b9084e097418289a7115e04c47f986b10cfe3bfc2aa89be84bb02e417e896a8173189c7b7802705fe2c3431380b90fa60b4c09184fa8173109c31380b9173a05c427d40b9804e109c17e89b505fa009c21389431296252409884490956127437f86570cd61dcc4cb407582e22e72013c075140e155431384fb004e270c12e80270c4e13ec50384f309b61f1426c818b017202a2013c027084e189c27d817109e61304503855505fe38e436186c10d5e397c5e289cf1345281e313862509e613645038099052627c2503c0ff0c4e040c310861b0c4a302c27d49f18b321672198c33104d23a0a4e7c1311349273619e8fb91f4120e661789a484bb21544cd8483138903de5b5899a804f0bf43138075004e104435c884109022572013c627004e13ea055c021002e03da013c2ff004e02ac0c582da815702ac17f825c817318943f585970b3902ae01382ff0c4e136c41c82da804f040c07f80ab0c4e0bfc07f84f309b20bf478486210c36189410d80f3143234e44e68c69009613ec6b78c0b01723df406180cb1ad200346b2815904aa009c50687571ad9273651d86270c42186c31280c7181521c667f86ed81fe03ba213c6ed084d1f9e07f89448ddb1f4c3db86271d4213ea213c73300ea0bfc213896f0902210a36dc4b502621124376442785fe25f417f80ff0c4e13ec21386db12f51bb67608ff2884f130417e82ff1d3a2f9a15ec1310956109a03ac07501fe01d431384fb05fa0bfc15e86db823a2c32365c0470a561b2a15ec2bd065a189c27d817109e6130478486250db6256437689cf139a178c60187cf16c91bb65ce896a8db705c436d86ed060a362c6d78fdf10e11bb636d895710a20c244f881311b5d1b6e4a2897d144e25ea318ceab186101d603a80ab8fa61edc74f4075940e189c079873309b6136423986ed1b0613ec02782fd1e12350417f86270c42186c312821b0c62302c745875f0662362405580cb18e21f9c006841d1ace009c0ac8255141a01d436d8d868ddb0bf478480f305fe28ec0b886310ebe1bb419887e69477189c27d425984b2212251cc19109f51bb650c830912e2210c376896e9433286442046db87d60fec36d8d7e941b0fcc5064a1981d22572506c41b00e9281e17e82ff0e66136c784897d134e21544b581770dda04c44cd8d9d13871edc75087d29383269c7e688549377214c0748998936b0c244a149ad9f5a25aa4d1c97b0612265e6ee8fc093130c147f94979a0021c242ed8383088211e450284ef028e2d324b3c17d1c71254e72f8ad2923f12d453748d18bd2234248dca390b1a28ea477c0dd12d225ec4e289af137a17a42c688d182fa3d62455c9a902fa25d227bc4f7111909ee13d8b5c90ff15cc06e46b98d72124a43cc80312510c5618a8a4b02ee21fa1fccdc307f23722434cd77115d21461848768901f15d406e45c78b8e16fc2e685d317e520164a78963060a25d2401c0eb01da00923e4cb431d6d1d8e2bc87628f77129c402417b82fe05ea3dcc5e1101d0a0630782808ecb12c43b2412f819204ba3bdcf330ef5050e14881428333046c0cc451d8b0614723dbc44b200d1c6603490128d67181c76945ed8b063e620dcc60b03710a2617f82888aa7160c77244ad895a246a0eac60f03a9147617f8f9e8a1f12ec27d44e98ae633ea227c509089d13462538802887b0a8c28743d98b0236921e5c0c30eb10eae2eb89a486e3010c76a436d80820db420383a086870d0c31441df83be1f241df83bb076e32fa0efc1df06e20f141e08cc286e3390c1e38cba83bf077c7224317978238ba139c27303d90c560bc817d10d10c36257838b08f621e20e0c4891b323b120bdce391f721aca06ec9c301ba26b40bd83cb062905ee0e089c1061a05ec4bc80dd135a122442880ff12a62a6c3ed43158382270406e89ad02f625e47ee888c861b05ec4bc80dd02fa26b214fc3710925070606e89ad038226242578b67141909fe33f82b48383281c0bd80dd03820654455885102f625e406e89ad02fa0c540298c8300be02d402e803b0136005c2a9427b94322f1a0e0c5d902f625e406e89ad02fa12c43dd83150bba1edc3dc85ef082210f42aa8953137622ac2f681db09fe0c5c4cb838707b2111c7738b670dde) (ReplayFast.packedGroup 6 0x1a5a520ce4b126928a62f085d50c3211a23bdc0290ef5289e01b846c93af178472d89d686530ca438f444d804e092a1cbc4bd072e11a4233838f10050e5e25e844d1cb6200c1cb846e8c1b09143068248943301547934a0d9e9a0372503c10101dd273e48c852c9247178c25284c51245270e1818f92849f0c7c12749c18c0e3ba2193c32701511a3e2cf87cf1eb90b96188868f098a04c4172876c936b0dfc5f249a3831a143a4cbc4d1140204fc3d045198ae614624c4c4c5176d261e5738216926f0a8448ece4b170923fe2ec878a912f0a542ce487184020372428c44b185920e604c8e7e87db20e442883f307da3482428ce2707f63492321c64317c20fb41fd8c5a9073349c71983f51c51206e062808283f306fc626827d0e3a19940fc430d89660e2c18685a50b4e2c4c604476389061d8a402c80500f9203625d85811ebe13ec1ef80c316e21064402c0171d191b1e1e886c68ec71d8c58447e785fe0d723e8c58103351f163058e728c87190c62b47af8b0216823d3c5750f4d1dce6af8c6703e6355a399cac301b91c463058fce8e1f1624126430d8af20c32385c57909fe3bea383c30506791c0e255880c8de707dc64b46e994ae1562363c901141215a20a3c1470fa1050636381450282353a363c00d027e3432358c0270489051e40d8147027e33c2356c62106b91a9e01c805b01322b640d4904480570fac015468b9cca2c9a339c80308d5108620e842108363932330c03903a1034e06984fa8c972fd4618848c8c5f102c3ac460d807e07422f8c6070c1a28a22e7c06d18d916862f087028ac30bec178450d8bfe39842cf44ed9ffe22f2271c8af093706fc47944978c0e280a22cc16b02c20d5c7934455893612c447f44198826303c20643fd87fa29dc2be893687fb15ec2bc891c84bb13fc5aa417b98e6173c2f840b98172121c20c40b9909611e442340278c4e02e435c82fd004e33d40bd895d0bb6155c4b1866901b905ee31383fd01721ae417f82fd02f609740138131134226740be898f08aa10444a588a3060a2e3c77f445582f604c4013899d1092121c17f819505fa09740be845501d20cae0798d5084bb25c4098895882f702e41fe802705fa0bfc313825d1c9611640bd867312e105ee31386b91c96116467a84970822155c0bd847909c6176c1958daf01ba19a4402417b82fa05ea271c17d1b39125e31386b91c96116424b80dd032a05f45a58cf501e6211c69886690aae2d8a24bc1950c4e392c22c817f090e367222cc97312c226ac22c8195109605dc6ce86b9083312044c8425d81720ff401382fd05fe189c12e841912e625844d5817710961166208894d114a26243538efe8833155c35c841902fa25c44b784790c9510664d4899f0d7225d44c984790831097631380b905fe0bf4013825c82f725744b7817b1291097667a8c4301ba09744b0899d08b2155c4d444598bb215cc33484971e2e264212ec0dd188609742ab899f0bb215cc76585611655097622c870909da13ac2ab850d09c609744ba4561878218ba286c96309c70f0423ec5d90c5d116635786f7130e1a2c24f85a10b660f4429685730ac20ba44ae895b039e258a05cc02701720bf417f8627135e25ec4d2896902fa04c422c847d0ce21bdc41c898701ca24a44cc447d87fa02e44de845901ba1db452389c484cb189c312826488b3009c05c89a508b226ba1fec0b9004e15544d789a507fa116626289c487fb02e42aa82fd12d2269409882ff12f6009c4d7817d07fa2ac4172c6af0dee0b942d9868a87fb25a44bd830913890fde22481310c1a033c44b84e3092d0976243817b109a10444a7417b860a1ab44c4414d890e116205cc02705fa0bfc0bd80b912c22564242817d029a362c12e414d81fe250c187896a8173009c67a80b90bae189c312860d08fa2674098850d132211241fb86610cde1ba43ad814d08be01c41fe84171305198601382ff02f611f44b9899d02623dac4c4866087ef26744c884490262183467a85d706fe117c37486f30caa1bd432e85310ec205341e683f700e2104c4c1450d804e11f44ce813105fe25cc0bd86270c42186c49480eb01da1ac4363874b0a1a21c4763894c8a1b1ebc2868ea513551b1e3578ff30cc11ac6182866181fe253223ec17b05fe11f44b8817d01fe2c8c4a5447d85fe02e4013817b19ea11f40be866101fe2514188897c8cc305ec17f8af70fcd11f6617865d0c7e1c44363847d0cc219ce262897c8cc31214275447d92ce0cf418280ff12ad05ee01382ff01720bf40bd88411092212c4218131093618fc363896710a905ee17f802705fa05ec4b0895912be05dc244847d0e1628044b5447d85fa009c0bd896109120bfc4ac817701721984088417b804e0bfc05c817b12e626740bb8c2f0c7e1b1c71c89b082f70bfc05c847d12e205ec4d3447d82f212246178dd90ce5109e23d87a08833261c3838bc681731c3c05c841908fa096220cc0270e1e02e420c842705fe25bc423817b133511f6013870f0172106421385f905fe11f407488430d62270220cc99101d2212a05cc0ff01721c3c4a4894b05fe009c4a2894d02fa109c098847b089210644ab470f81ca189c49446db8bae18ba360c0111ff11ad618489cc8d631314428442781ca189c49484268abf1c2c3a68e5c884f0bf450c80b904bb)) (q (ReplayFast.packedGroup 6 0x1d2c3a48e5f11f6273c42184b50aa2225a421c6091085273e2f385fd0e92397c7ab84c116ba2e2c7b0882e91f7179c2fe874b0c12175c4e788fb1ddd222642d8b070c12222441748979526298475f8a5c90bf140c2c686f890b7225c2c385e710be17f43aa86750e92397c2ff88611492216c347898c9493179c2fe874b0bae2a4c4bf48fb8e2a2f941bf89011579225e30488971dde23ec42d8ecf105d23ee3048a5b105d225e2c185ff10c32f941ff886090bf225c47d86090bce217c3fd4943812e01fa44bc5ff17ca13dc2c3839307ce2182444c4b712d9218625c85e1004e236442cc515065a00122ffc60917f220bc2ba8983090a21842ff87530cb221644c18981178e13144c6487b879604a242dc60910b5218674086090bce1dac42fc57512d921762878f8d0fa116d631386250b69216e2ba84b3105d21662f385fd0e96175c54948578976177c28a88af12d6154477f89be90872e2c41747df816a1d0412644f78bce17f43a586090bae25d42b9852d095625c21b0c609112d038606e80e106c213dc3ef847f10b11f7e1b084f70fbe073c42b8575096e289443047df86c213dc42f87df0bc6218241bc37f08f91f7e2b986090ff612ac42d47bb9586178c4ab43d78bce3cc21b0c0e109ee0f5c81685e70bae17f43a58715152621145f281cf06c10f5e27b83d701c11e8659d899a89ef122c07043d7890a212a1b0c37f120221320a6c9b51585038606e80e1107e0d84070814d09ee0f5c30087550cea3cf446e43d78c021d2c30488890aee2c2c58883d6821304247da44f78c021d2c38a88991ffa2f5c4a74109821207f20a6c0e10bf20b640a680f3164225221ebd001116105362fc82d9029a160c1eb414d89ee03841b086010ea6191c30485f905b206543d08b0b0aea05dc44c894d128e2744072814c8f4321746e544f78bc203841b087a1097214544a1817709ee255a3d0c0e10f421ee62b9894e8f4318043a686090bae29221b0c0e112890b1e28387b881c31e842f385fb0eaa19d407082c706c21eec41d827d1eba21523ddc5e70bf60d843aa867502ee20da3d7ce8d00590d8641a817718d622ba163c0e1058e179c2fd874b0c1217e416c889d108623842bb805306c240044b743618fa63e2c65840e1858e15fc2ef85e70bf61d24352874b0bf20b642eb87af01c20d84549884509761f7c42085511dfe21ea1b0c5df0bce17ec3a585d7152605dc1b08c6b12d626343bfc4bb0a29038610d87810efe038445747af8bce17ec3a586eb10861ebc4b787bb12e11ebe2bf83d7804e2c22163c5e70bf61d5433a874b058e0f5c3d78f3f106f3ed463588f28f5f18242eb8887112e22921ebc60912e623842bb8b22858f06542fc82d9164e0b1c1ee85f905b222740ca8973108605e45cb42c7832a15fc2f385fb0ea218ec2fc82d90aa20b1c0798d711b9615ac41b850303b61be4704858b18921672163c1950afe179c2fd87550cea17e416c83d7058e3cfc01383411b6a09e40f88245036236f2163c21b0bce17ec3aa86750ea6196441b88a50f0220d43bf82c7157e0d021ebc5f905b2179c0138195163625cc421895909620f5c0bc857516ea1ebc4b64b1b8bce17ec01387530cb2183c3d78973108625b40bc8a0a960331247f6859c8b8f160c04c82930b8e09123d0c5e70bf61d2c3758b1b16022ca45b189930f42267a594c5e70bf61d5433a874b0bae17844538abd109a12f41b0817712c63ed428a88ea96032c6c2f385fb0e9618242fc82d90ae62ca48008b009653179c2fd874b0e2a24041bf8be5032a2c9e79f8dca964712c45854b1b8bf20b6458d80f3108625bc590c0e91ae12c6e2f385fb0e961c5458d80270b062c240ca884312e605e46e54b1b92ea2f5c58bc89d037e238255fc25502ee2f1c258815d157d27965f2837f12022792588c1cf13b52c265fe88d8960f15dc2ba890e953f2a7c4d84b0382e21012580c84702ee31ac4cd4abd9526261247bc5770aea23da046c08d05f1292655e894c912f15dc817487b92ee213c1b0896490cf21ec4338a48826f006409b430d8b02225a175c47b061906d62d182ea835306a40da47d78c121f5a2a1c5d90a8518463078dd4853f17bc14f45ed85fe17b2175c61105d506d600a81b4895b15cc2564afb96862e8242ec4b110b92be6255898090cb11fc245886495ef160c46c4adf80f6011420b487788fe122c43b49ef98862c2a4f0c4b5095627824f2c4ab13dd134680089e48477280409f84d0810308ec0404adb914a11ec4504a598956296256cc4b51db92a6e37e835695230bf45074a2b861e22624fdc2ff0b062a6c0a1413785fa00840098ba1168e083c09b80a88fc334d467987e11b21114601084511ec5277625884b713b923ee25a8a2a90bb05dc42e48f993f623e42b988fa93f715dc2bd89fa93b312d425b89d88ed312a42578a908a1b030c12440e18a1a0c3c0708768959f16242d04abf89de110c21f8e7090a3178442849db896e12ac4ed459195360912070c5910bfe1d5433a850d085a31ac7ae815701c12a9e5788aa6957312d4258899093af0e4c4eb4ab18b0e3a62553c1e904ce091249dc5e51275275e283839b13ad2a7e4b0830912e521f60bb817d10f92a6e770824894df3de45684197813602940cb4a4b8aea0f4478f4a47812e026c26e469785fe) (ReplayFast.packedGroup 6 0x26410c489191662334467889101ae22e2489c7411f3a1cfa481c9150aee299a041c08316ee246a3b5c76b1206244c60289150aea24aa49fc93f1615230e23f8912911f15e42bd888e9127224c2be88c2925f37e46ef81f3193924b64978573125924e63008b0b0ea63f6448b49339752324c0f88ca282d305a409c49219466294c1e88a448e733a4439c4081807e020248fc4b7095629a2385c38b0e15246e40d859c9207244c2be8577180a299a47dc09500b11dae2eb876b0bf623de56c84b507021d2a45fc07d117703147ce46778cee22ea42dc5a510b514e627f85388acf15e42994305860a22fc2b348bb94f215f449c48ab8bb2409231ac0d314710df62e9837c88af146c5028b150c56115a182ca21149e0c144fc427f8bd618d413f876e912f225c1dd83c7198d225e66783bf1ca518ce30386328f5b40c412247959c56225c544478f8f5a1e543c7489787060e1c53b488182f205dc526486b910205f443548898066036a430c4ab0962298a42dc5d91d0913462688c8090af059c12382f28f77120c441469b8afe12322adc6190c2e0014804855a87730ee46f845698d3615a22b8c5710f760f141e38e188f7732941e08ca08ae315c4653415382a6069220fc47f083e1eea417c4db09b23ad2379c6f317851b3e41786cf07720f0c71f482f9c7a32cc1de8e3a8fc32efc6be83b91b0112565dd8c6e874b0e9424a8d7a8fb7318c0f88c648f77289443b47b9814a3c723d0c02107451e66233862309191da67bb82ae8e0f15fc285848c8de7051c0f987e08d9f32d41da8cb68a0b1414718468f8d1e323a34dc69b192a0f14706469b878e0f04648468f9c0a0ef47034669851a0d1c10985608c9f193c5d38c8d03ea3792327cdff0de6376a320cc8d1bea0ef46f945ff97aa07cc1e18dee8b7301141d145719ba238722b4cc971c1e0f0c70844d189a237222afcdd71a2e088c6fb455b882e19022a1c0990146064a117c22f14bd14ee6448c8b076a321a1fbc5db07ed13be1af8313076a0c7218bc31709de2f3c65745058a0a32bc1dd8cac8a0b0efc5f4437d8ba20df2277cbb5076a32aa26bc0a71ed113461e18dc288bb1764334441f89161a6a1ebc81314dd0e263b48a65094a29b21c0ca9314b108160698204861712dc57c4255896e12ac48a41d9896a12ac4c7415d8e2a1ca44808e570ad1039e1ef8f5e81c312142af8a0a806703740ae803313c2038401980e7101a23dc18540e781ce15fc07085df0bf2009c16a81d906c63d7c00480b507bd076601983d70615057601980e701c2073c4ed830b0ae2218447b40e781ce184c0708609006605744fe8fa10e961c544f284d082bb00cc07080e713c22f941bf87ba81cf00cc3dc830a81c3038401984b112990386019894d09ae00cc30485f901c2039c4f48b0a81cf00cc2bb88dc81c3135c01985f913d2086c26b84ef006618043a587510ea61d54375863b0cb219d44a287990f3625240be8bc701c22dbc1a0841f088609540ae8e710a86116c22e838907020ed407385511e56254428281d90bca14ea2a1c449129513be26b803313c613ba26bc4d7039e135c01984ef090a27d423e84f786fe2f72277c0330c121ee458544d78066277401984d7090a253226bc0330c122c2c1ebc575128d0c2e5128956806700cc06e429d8bfa1d2c3a687150a8508c62608e6281c311ec7df40338bce13dc2fe87550cea1d2472f874b0d5e17fc30480e1039e00cc118880d053a0c2c32787db02fa24cc483855b20010c2e490890302fa1c1a14ec5e70bfa1d2c35786090aee2fb4509882e846317fc27b85e70bfa1d2c0708033046216043aa86750e921a9472f86af0c120a74800830b0d1e215a185c9610ab626c214ec5e70bfa1d5433a817d067a2cec4d64231839e179c2fe87550cea08c40b8817d0a1e2642118c33d167627aa019c0e10bfe13dc019880d07ae15dc47488f302fa408a019c5ff01c2183c2ef85e709ee17f43a48e5f004e0d8c01989b11a9a167a019c5ff09ee03843d086cf0c26179c2fe87550cea1d4c32c874b0dd619c423d876702fa2f1c19e8341167613bc0ae830b0f8202fc20f865f0b72135c45d8449084e00cc1c080e70aa23cac4df829d0461210e036806904951e862ef860f004e0d8c0e78991039e179c2fe87550cea05f43d046cf8bbe183c013836307af073c1eb40e18bfe038440685e70c121b3c55c8a0d0ff51b3e2f385fd0e96175c5ee837f158623ac1b089a881c317fc2c085e709ee17f43aa86750e92397c07086cf0a1e05c434789ad06791b3e07085ff0d9e13da2adc55b1cb11b3e2f386090d9e2ae43fd857312c60c1445587da8d9f179c2fe87550cea2f741bf8ac312c622ac38340e181c217fc2c08843097614542878f5f0b7e408402a9019031616743678a91026e04e2421c5ff09ee179c2fe87550cea216c2b9884290b7216c1ebcab907ad216e2f084bd0a29210e4558b3b1371156e2ae859e89ef17fc2ad84f7039e20342fc8a3d123e182447085771615156e2ff85810bf2009c27b85df0ab63d7c1b183df05aa02d4004455b89ee17fc0e786090bce247c4be85fd0ff61d2c3a486f71cbe210c2ad855110b5156e2ad89731bc225c2421ca35146e210c805485b8ea218ec4bb82bd1139210e51f8551123517fe42d85ff0c12179c2eb88890bfa))) (q (q (ReplayFast.packedGroup 6 0x340e281d3011211bc07f82510eee186425181bb05b60754512821883ab06542ba831507f107160e2808883a70224006846f0bf2070c07f81d305b610aa0e9c46f011203fc0ea850b0afe003410f8027154e070c2fc82db019a0c0c34881d3144a3b3418d83150b1a21f210fc46f001a3e843a580890386175c118821e850b112c339423184620a143098860850b08c43038a251272245c26289028463181c25b8a251272245c2ba857d098a24aa10fcfa10e96175c7408a2514622444549890e83ab11bc04481c30afe00342fc848d06f20e6c1c9821f15a20a8c7bc87f301fe0b6c1a181d4843f244c07f8d1e81130224142846f0bf203fc34640899f8602240138587154e0a1423785f7001a17e410f82db0686313c181886510ee2f9c11889cc86370cf44e686c50e9a17f42f28f070aea2ab2142c0891f86087c2fc800d05b611bc142831b07020d0e01385870aa601a401a8009071204d41a1834c8713009c55380cd02d63dec7e282448703177c013858708de0a844008515123a0c0c3228279049a3e742ce80350c5e0ca421b8316869b177c09a80410d150d0e2e387588637203c4b64089843e0c6c4618f6d0c1202242f289e286372e2c4ed428596ce0a142f18ccc850b175c2fe88f70ff502262eb85fd0ff61d2c56c847f0701003604482910019086624282188377040410a400d801a06ec2da42198916220a10ac39b07260f5a0ddc1bb038b11bc0e1c0ff016106ee00688c3043e107a044c08908de06ec2a881c283770224006846f043e07143bb8a41089606ec12886230c4e086410a835c8377141c0dd8798842b15fc2a8821904a2189c1608358838b087c23780b1011302242c382ff048a003423785f901fe1a340e28fc320063c020e2c58705fe093418f83550e8a0d62044c5f9001a3114237800d1186107c127818d147500362a8800d0522087c006829500be15fc23785df038a29040ea84a300120d0c396808883ab2e2c4f74089843e00342378089038a19e41ab41c58afe177c1a3834d14ea2d9c002862909461b242f1893e81130034148846f001a02240e2821f01e6075440d857f1f860a3424681e9019a0d2c3a187f4838b0754237800d0e860b2c079835310361fd2044c2851d56075439d800d01960d4c1a58d4306fe085440d846f055a0a3439f81e918861dac70a8e23038a157c54280891b590a167558d430c6207540068295051a1cfc0f4837f103604ec621876b137e30dc46541d5801a11bc5218fc314fd00362a8800c83773f2c28385df07fe07544eb8285054606ea142c5f5042e0c6c4c384710b89074e3548a6b15660e22006c00d08de074c0e1c1c3050a1a7c2c382ff048a082c43687071ef51a7e165858705fe093410c85ed002a3e7403f428585fe093c05841d388de00340e9821f050a15fc10c835d0cf3189c128428588de0034058821f81fe11ba0e9c57f03a611bc165821f18862e2c5fc8b0a838b07142f1893a84a3112c4948e1b140d087e17d831f06b208662a1854913e1074e23782cb016200320e2cc4304aa2e2c3fd41a19f460012058c7d30f6e281a024c31f1ef50036024846f148200342c382ff048a03fc7e185ed0a860862006c46f148203fc7e182170afe0cdc04180f30a26087c2a6800d1aba358c6b3802f0342094405882850d3e19e40e241c3863e24da024c57f038611bc246850b1482012417f824520061672024c46f020211bc07f81c308de2904079848d0a12142c0418f9d00be012401287ef0f1e39d40e9424f85962c920e1c57f1f3a1d6428e852308de15fc3188eab1a860cdc04188cd049e085c07f8fcb03852336237857f0106177c53a86310bee350c1bf833705963f2c0ea88cd0542085c0e148cd96ce1754223876b150626fc2f285fb0e961bac22d899a91971bcc465476b8bc622343a586eb0ed5070e10f854d1ace31c46ae81c31ac521b617f824d07960d72127c935049e061c09c42e985360ba2237c86d0aa211bc4ca897f131e03742ba83d118be266a436c47f119a251c06e857508de276443648cd919a15442378fc303d600cc5c580dd08fe0a4428e8575006a193c44f49db9dde21b2466c5e708fe17ec3a586eb13b6227c1c188cc93b700cc2378eef1f8611fc2a881eb0afe276c148851d006a193a4edc0831cea263447989bf00e6076c68c49cf81920932237c9f5006627ac23789cf129a12144fc49cf88de00cc4f585e70bfa1d2c39489fd13ba15440a189db03fe273c06e857507a233224fec9f5006627ac4fcc51d02860a4405a81b10c9d27d62378ec9114a227c22088a3124622ba4f5c46f0b6a11bc5fc8b8b10db2d9c58545b5971615444ed85e517f216d2434c8690afa2772434c48511d116d65b387fa8a8f21b444f446f8a8e16d425c80c900be1cfc237805a8b6b151c0198a230afe177c25c85f905ae002439684fa88df03b423745478066288c01985f905ae16d42bf859d1eae162c2a384c1172221a24f2c587049916d67e5805f1f16031c2da835c93c711fc4ca47458b0e177c5b082ff0796061c0c78349026a1d142e882f293c333f43fd49dd890a260a4edc4851355273e242899c90c33924430852c935b10e4279426184c230ca48ac6270499233e25b8400919b301445140e182fa03823ddc47b0f7522e62fb85d505820012459c7ad085e) (ReplayFast.packedGroup 6 0x1c7c02b81a505620b840ce836906be088419c8fee80af025c02b45a78a5618642c38416895b112425645718b4e2622286cfc70c5104de09b80a90272083c81a43cb8c0e354a1c1c5df091a185c2ea431b88ee114c0c04281891a077c2848c2682933d7c0a481d31eae0e0c27c8f5f09e6188c313814903a63e540ef8c270046005c2a284370b36072c214850c829313cc30c8f571ebe13e4815828102923e5418d83838a560e7218dc31b03bd05261c18281037a13cc2518f571ebe26944c58999079611240a480dc87070a0427986270c463d5c7af84f902e226dc4d2898b133211241c183cb167e23c40e38f95115a166c295855103d215c428681df0ad207d47ed84ef87c2190a1e5cf5f13163d5c4cc838309e62694224860b1ad6128c06e857507a229cc29881450c9a233a140c281079626dc7af8f5705020f2c3ca858b134a262c36380dc879740ac27c84f30c320c6c7af8f57073a077c063805f024e2c3218dcc27161a008408e8161058a0412140c5571ebe3d5c7e185511c6a13cc313862309f2166c14083cb0db221b41268641131622b4478864f126601cc1dd83bf18b90a062798623091a14246138d2a840f00547fd41e781e638dc07b8d70810f138c4dc402b802e0074011860f1106079c15784ef000a0cbc014832d1dee135c7bd82b10502068c2f68eed005609dc38f402b84360ac41ed82070a561a54189808700560c6a277c0170042008c7518d1509dd079e30b8fb1203e079a441c60f016a016c04d8ef50ab521f60de82188a7b0c4429e46418c8240141e383bb191121de5ec8d8290df004447d486d818e1cfa434cc5118aa07c4629486597ca21da431c1c9038e0092430ca9d05f118ce2f4863290b715fc42d848d0e82167242dc3e50b3920ee7f382ff0a19203e0618ee083bb094c0f881dc8ff717542928c468fe72c5c4ba47ef808e010477247e18b2a153a1c0c4a9070110c625d8581086216723ddc5df0f751f5e5e887588f97160c3e547a180261e823e5c0d1139e017a3ddc5851cd11e5e5e18141077a1e5a3d9c059181a289a3d6c8c91182236c45e88d5112a2ba446b41418282366c0a08b1f1a7d1e3e2c38bf5011107a62c38af103d2306404c85908f170e441cc87768513161c00a81c900f60a223bbc10100491dae2c3850b038e12323b1c25b16fd143628685908e8b3a4434c473b85421a2a071c0e3011621ba0d4c57f183206a40f4470b9f12158c385472d8a061f5a385cfd30251115e2ec838708ad1aa6768883a892b1f8424a45ad849209340d580488293052422f45ab8bb212cc385451f8dce0e84235445788ae16ac2d68b130a3d1a7e6f58ded077a14ea1ecc58101520f6420c469995ce1eb2348c47d01b919e658c8189063519de05180a50b3119ce74480dc89d307fc27446458f76342a1abcf2106ad0dc62f683708beb17046d445ed804637322e2c1cd043116d625a895c829b05340194165804e2b3a0a6c14d01ba15cc3048165136233f459a414d8b6a053406e45b582ca266c06e8cfd096a15cc79844318b1605721fccc430a5905967d080dd02ca0bfc1fc858904aa1d42213c2ff0b120952186c20b0f663f9a0b2c3f902ca16d4289830d0862109c512857311f224b449583111bc516d654a85b51f421d2c30385d9157214b22dac513141910c67d0874b0d5e181c2ec857b205e037406b894c861b3e843a586070bb20c3448489070ae640ba186cfa10e96181c2ec857b205e25820b2c3f90b0212ec57e85b50b160c342ce841902ca3e843a586af0bb2144c21885c50e0604c434c88f88b8b037447380d712950596146802d16c2059474685bf004619a2218cfa10e961abc2f18607086212ac77c8a250ae62422218c905143a373c4484165805a0bec0b28431153516d61fc84bb0b023e843a5815d01b9109e25584b1124d08ee11d84268b47150c2a485991e01157e01081388a33286c4a9871287f30fe44a385e703a606f42fe849b8e961c545eb80dc8857076c4d941d3885600345b4838903a51226013830081130224772445f8716117a215c3f9131a21fc1858a24883f01cc59e43f9896e15e41c2829d8bae0a742d285a30f150e264078984870318245254343896625e218dc29113f50c56165831f0415087e7f582ba8433087c00689b9131a086417f831b13620d0c42a84890c021d4418a80dc869b3c042c5851886872d9c07f8579096e278218dc21f131a12dc00689b90432037418d88550ec6266c4da847c829b33f40a6431b801a26e40c680dd131a0bfc14881430a3a3f9c12781ff04de0c6c2f68335002a250a18dc58305fe183c46c899b1e020e2c2c584e8843f086418d821e86773cdc805431b81ba3e843a882ff062b160c12ac2911e6e1462118c58b0f95087e0068985101e30aa0dac1b510b61fea10cc00d043e0864457849b036a263447986770bae12dc7498f468433087c10c8fa10e96181c1858ef88433238c2bc8218843f00344dc800d11d6178c303821f16d21fea10fc57d1309086612a8a2483ab223c44941d3944a26e2006c551001907167c880f8811300f4459400d8bf200340e281d51e0e17f43aa867503a602242bf846f089603fc12887770c32189c25181bb16ce1234383846b0ff60b6c4348101068624dc4098303007a093413c833b145a122443141d58bf2)) (q (ReplayFast.packedGroup 6 0x2abc01985f91f5e0c5a040c58b06b5014606e858d138900b60058405097615fc2ef802d0aa2014431485f50b9617242e680290706097c1254051801610142a884bb004e092c2bf805111762012028c00b080a15fc1ef402d805a14ac3e8402d805a12ec11f82de805b12ec2bf85df0059002e2bf85df014214ac00584bb0fa21b44016c62900520b7a005c00b0afe13c40a4859d091e01442bf8551014214ac00584f1029216741178279101e3e542ab8737030a02044de802d0316032c07f80da8197189c17882f5055204e2016c3030662038c01683ec8167392c17b408180a200cc005857f09e205242ce80ff0e6d0146005857f09e205242ce80a109723e542958557031a3c041a5835301e6079c02889bb1589014625c84a310ca34f441e400b801602847ca818f1dc202041198050810329d4017405181423bb42a88f950a5613cc55781de801702842a8857f0bbe002c2ce80510a2a071c8018f9d004e1642028c57f001616740508f950a563bb461381de8017028426f852b1f2a08bc2cd857f0aa23064040800b074e08e439280cb0aae0c041d382391e323c9c2cd85510eba3bb409c83b3030d002e7e48f2916920c4c1af819d0562069c1578e6f07f6002c02880650166013422240a18aae154405084f31eae3d7c09681919ad6029e05389bc8317388465483c71c45038e53e8a81146616342f486fa814302840c68185031615442bf84f10322027c21c80c10b9e2b2c13289bd044207142b1855b074e0c040718d6b014d07162a8809f1596173c0e242218aa202840c281910316173c04f8acb044109960068221901a07162bf86b0832315fc2ce80a1030a154426c81c503222abc36b83770919071657e87eb101906462bf859d014206140c584d9182613c40c68e6f1f920e9c01384890e4a061c07d8138830f15fc2ce829705f20a6c2e882d510b61412071c0e3038a0e6c1c98860819b142424640a79316271411089a4814302847ea80a101961c8c05380a1019630341a8857f0bbe002431487bb11b204b431889bb1ae235bc1e38c68814f02841a583510bbe15fc14880cb0aa2123460c85c90a12166c06687bb11b239dc1f3891b08de03cc4dd83a51ae62a02050c57f0bbe06440c3818f0652017c050800d025a2bf42ce82650416029c1ec848d0fa209d45b880cd067b004c082426580120d12053c19106520284006812d15fa063c0c3835504160f644e980a704c90ca62bf8349069e167419483a70b92001424683ff080e36943ab40a18afe16740c8818f00be028413a833c8143154419489ad0b31027e04f80a10b310d6e2bf859c832315fc0c8859c867b2e4445641918aa215fc7ce867703210ce627881490b390ca62788148863b06f40e943078bee3eda182c5df1cf90b7e2c0852b0aa23ce401f88be85370ca475642839ffa2262130c6a91099092e2c084131176106211aca5314a23c3c23e422981d22522018c131178e05f43b287610986131c19e8341060e08a401842338bbe2ac2110c38101b908060958303171106960d28673004e1aa20d2c4ab1091057642680dd0a0621542c685e90b0206940ae87210a6e0ea42ce8b05112e33441de8e54834b14bc5bb805f1092037442682010a0621542c685e90b020574390874b0a6e3e841d488530bba213411080270a2a3c344208131034908860e686a90c81080625e84bb03c3211c42484ad1095057638a815d15ae12f442341a38b0216720b6c5571099056e25d8da082b30c2415d412d8976074a08dcc751b3e07d46d140f18aee080414d853c8133009c4f240939c0e024c0ac8c8e8127024c7018e070782382201dc0991b7a381401d868e818310e47c740998182358409f80988127024c39f403b9c12024c08d805900760edc70140c1825a380c70480c117ca03c41e28c8e82b30f1c704412d9c12381c09683c7191d04b6022809300b503060608b0d188a3822060ce091c0e024c1e083c71c06323c2318465022e1eca05fcaf506e102667258da68127381c04d8bab175a38241e083bb1c0638141b58093013211c429f40939c0e38241dd80928133381c70483c11c060f1c647803b077638141b580951ef22a740638dbd09ce032427c809906b60c147004099812e026404a8a9d1ef20cd2049c4731c09015e2d68354805f1dec00240298c32161c02b80290a5608d420b40298c1e015c6878f9716a2186c2e685c90b82172c1f5858704360e0c1c887df034a0a1c157804d012609340d38029005e3bf45a9835f07b6056c13040938c1e343c157804d00da0fac049807904660014197835f05c2106c05f82531e6e0f6c61386f1063a0da41b2842502b60a0a02bc5c916ae186c2c3805704962a6409e80930e8200a202bc6190b0e14ac20b805700f23eec2c386190a56105410d840d025a078405a8ea31ea20f340d282b105c20d7c2118f35055e0f6c20e81a3086603040ce82df02b22b02096c58702d9015e02b80b502a5015e7dd858700ae01e410d82210c3214ac2068ea3079a05b40f08f51016a0b840d282b1033a0d7c0968423055e0b7c20e8adc83c3078435383da84431864295840d06723eec2ce415382a6088219cc2771e2105b67dd8f3680af028c2c385c916ae186c2d38fbb02c2015c1ae8f8306b1015e2958fbb02c2029404b80a30c321054307850f02da) (q (ReplayFast.packedGroup 6 0x1ee41d940a58bde11c41668b0d014a0974010812084bb2c3416882cd03023e047f340a585a2059c10485dd04ba04147c080a3014a0ecc1ba82fb0f91097610485dd003e008406f85d50aae1442125c013002e3404082423f840e01146dc421f843e03ca101c05f00ba026c10142399452148c28f42338c9e042c0fa422f81a210ec1264121984e3c0200cc01904d9015e2c182911632015c0908435001216820fbc2a10cd212420fac7730fb607dc0fa8d548237046c63c81f118ed08865ef8cae843f112c39e41e79f963e2c4e541e199ee29dc54b8aa907022aaa00cc01f00320e5c3d041d7894a131431c41cb8ae63cba0e2c0e91141070e259845e833b12dc0ce41a983ae17fa0d2c4a707ed06762be840281cf160407341918aae07320c5caa113ed0576295862f0a39032e071812d02da26bc0ae8107114a03244a6814d05ae26a42a889ab03b6062a064c15d020e05b44d7812d01c606444d585e5033a26a406480cb152a037434085fb084e1d420cec12d01c63fac071812d05fe057408381a702da26bc0c889ab0bca122c2fd874b0e522294029819d034a33420cec0e3005206720d2c0e3025a05b44d7858305fe222c0d2800d0a3a102c14041a582da05744d781910916177c29581df158e0b145bc419d933a260c06e85030f4d06462a8816d135e04b44d88fa10ea2038c148858305fe26a41a680dc82bb212c0b689af032206740a6815c833b05b44d780e3025a0b2c4d8820b0606087a0c8c84b032222940b689af13560674096814d1352038c10c894d03b6062c0d2852b035226ac181816d135e26c406e858d057506760b689af01c604b406482cb043219e44d4820b038e01220c8c16d135e038c0c8860f0052032c4d4419181c604b417f884b159e05b462289af13561794452819d129a06940ed85fb03161d2c3a887490dd618ec3528fa706fe06440d4cfe7024e15a20c8c1db06060ad42d88aa482db04b40b680e3025a0bfc0838191034f0f743e541a5987607bc0a1419181c604b42aa88a500a60b344d5894d03b6062c0c88fe7020e168a0c8c34904e631f464b810b07e231920c5c20b04e6024a096c12d135e00cc06e818b135615444d481910916067607f884a832315cc3048cf5161504b6096818b831626bc019818b135e26c44b980e301ba16340ac82bb12c20c0c49b418b9362062c2ab89a901ba16340c8819d15a61db438a825d120213dc4c1419d81c60c0c49b8a9e83232ae422e8990831725344b989b1114a061e01d80dc82e715d43ce416d8f1a212a0aec551135104b62aa89aa81c704b40718557135d04b606e89a91f5233d474440e391d233d406e8577144a26c2065cf710e9621fc4b085d70e062672064c98301ba14042bc89af136221f469b40c18082154a05ec0c1017a213400580e302da02f605e88530a2615540ae884e8183030442a8845025a155c06580c9109d04b6060885502e60372060c12d01822112096c18510a602f4426800b01c503061f580c11096002c25c884d017a0a7c42940c190aa0fac060884d025a155c429412d8bf2214c09680bd109a002c425888d0ea619640c380e31089061e33684c5109105ce42980bd109a002c423884b0c0e038c42285750685038e42580dd02e6213442a80e310a6178c2fd87491cbe1544427858d201621220b9c85501c602f40d2885303c2112c3f683ad1f960d9a071c12d10a6155c42681730172038c0c2c4bd0d7105ce09688530aaa213c2ab815d025a214c2aa884f0aae211406484b9053d04b605e8485109a002c42540e39096030642284af0a26181c06080cb909a02f42aa88528193213442384b3092d02f62fc80bc8183280c42740bd90aa214c06e85730c12178c399837f070e211c5f28b351095028627480dc8107159406e4081836220cc122403b8b1a217c3b8859e803b05dc32d400b803a002c27c402d8a560df4431401d803a002c2a8802d105e13ec005857f0c4e0d64060859c805b130401d84db09b20074040857f005a15442ab8083017a1c1405080c90016287c6b584fb019614ac77683b303bd032e313802d0aae24f448f89bd0e0a04b47e18a7f01c6032c134833302021c02071c7ad125e18cc4a040c98aae002c0648b0510b6016c55b8c1301c502f6016857f003a02042a8855709b2020c26d800b0b3a3e742148f8f017a0fbc39f805f00b6003424680e381fe03ec01b85d109f604e46c680db0f5102f60058a1f0aae00b42a880bd001a064205ec4d9005a007404085510afe020c26d800b0a562f943ae8eed17ea04e41d987968103136426d857f0fd6020404ac5511f39020626c84db0fd6009c016857f015234242c8401d805a39bc2bf801b0022006400e8069012a016c0408027005e23641cf855116f6077a040c02d0aae004400d81cb001a1efa01dc03b0b1615fc2ce85510aae004400d802d001602040068fbd00660a5c7d78027100201a400c801b00d6070c3c78652810320a4418858d105500ee04080a101c6155c26c84db0fd606142a889bd005a39bc00584df02e611cc2c5803b0a6a38bc6e28e2d084202f449041738aa200b42bf8b0104ce070c0d440bd80ce02f440d8d2307e629f43fe858f02e611120c2c0e30aae3212096c2670351038e41780808143028426d84d90fd50286016800d07ca20bc2a8852b1dda) (ReplayFast.packedGroup 6 0x1d1401283af006633dc05340c588ea0c5a020c02102320b6200cc0690042112c3e980c505b2272c04480190dbe0104523802506d60c8c2ac40c58fa600d401080c510f6272a062c035032a031405f84d0818b09b41328758818322ac0f040bf827a0534433408b804e112c00b8e1b050a188c6a540898fae272a02ccafb0abe0bd202bcfe5049901262c182911075010e0128a9d201d008602b815b0092008402380431395008622585e10042015c2fb86e30091008607f804900b2022402480ff0896186402b83dd0012008480682bf201211b2010c04901fe112c30c8059017e015c060802107ba008c2e486170c1e17dc013854f0b36400c3a7824908da0db404540c1889618641f185c90bc202247c98c1d018102262e485f7013610ec00482c30fc1016630c844b075e119c22580490c320f8c30b805707421f1c22585c901fe02fc2fb823f1451012607f805900ae022415680270896012430b861908da03140b2824d0e82347a0b2c2ad018a034468f40c58c2e086c19b8291048a09347e880d106da0abc143800905c200140ee825306923ddc7b28f1a8093160c01380590092113412280c502ca1d644e54049804e210c0c080bf15a2150422585e1087a015c044805919ee1f4c080885102d20bbc0b7830300922d9c0e98bf91d7a04f435f89cb06fe08d20b7c5f70592040c58e816e82d3009c02c81690499060602b815b8112156202cc58300b201160228a06811700247c0800480ef1a7c29d83c3077101665f28103004e02240458a07002a00f401b8ee5049a2e2449a86d3058201640e9813d09a1016625e8ade80af02fc02c8ad101fe056c2c380271086040428483d70f6e015c7c081030a16022449b8ee500ee064c0b7415b817e016456880570a12022416d81010f4a218a02bc0bf00b22b44284850b08960c142c38089004e03fc0808181097212f41bd81ad0eee08544318aa7034e06bc01e805702b506be01380bf00b22b4407f8101035a08544e541ad8b0e00444378843089e149c18b418180b2009c44540598c3217246ba8029017e112c23383ff00b1030645c80091de6016a02cc0050896178407f80c100123bcc02c40c18b9222e2044c0bf0896178404480c1072a06042e4849307fe22e20c0c0c10b0e022405f802715a2149c42181ba818303fc1288089017e17dc013844b0bc2188c30c84bd08ca124c2088ad106de060421e80c10fde147a0c0c5110e72005434c40c182023e0449b4089817e009c22587270fda272c3118619092610445688207035e02241f88936817f02fc06085d11aea03fc15280ef139505be7f382da817f030415282a3054217342fb8027089617845ee89cb08ce02fc31180888183030415182a502de01a401285cd042a17b41c782a1004e171c03f416f804e030415182a11546154a060c2a30542009c02380c082d301044e5415b83a6065416d813d0126370c6da8c811b8e341c0f983f5118905164dd8d48827b220443541218fd6026208dc26116c615340df81c4821706b40d581691d51037e090821e80fb01f458685ef05a20b3406f821f0aaa048206fcb0d02160b4405e82cd0236037c45081c5090231c443b800f06d61b2c6ae85550aae3c045ac859d155e0dcc443887506a6139432840df8bde2f443e9889f02da11040bc84871ba6037c0c0411b961a0b4405e89cb114207142408d7f070e04362ab88a682172c3416882cd040501f62aa807c81870e741d180410e1d02960f781b304e6158203ecb0d05a20b3405280e502de01f41ee810b018614ac02386970399042e03e80e5007e042c29585ed1881042e586807d05a20f740b780e5059a030e4e5856b0216076c2b4407d80fa0a4408680e50bde2c3416882cd018624a44e5862f012e041406fc0df0235030e0b78b0d05a2043403e82cd0ad6030c085c229107d030e58682d101a2193c16681db055e042c01380c303023f84009813d00fe08dc0ad407d961a0b4408680d102de0b3403e864f028a042e08583e8828b2dc400981808217042c05e407d961a0b4406882cd018a01f4607824b03bd0436586810d06a603941688b0502de0b340b386f2821b05bc58682d1059a043208dc4530042004c11c89ca821b059c07280bd03da004c02e864f021a046c0a2886883db0604082809700be08cc1f4416f961a0b44166816e814b2c3416882cd014a05be0f581ed003e028c082413d80fa01fc013813c814b17bc58682d1059a1774052821f040608240b781f504b63d8c06f825c84b700fc7dd82cd161a0b44229825b05fe01f4132c0970209096e1668b0d05a206047c0835883eb05bc1668b0d05a217bc10f820303ea03141488c0f03bd05be1668b0d05a217bc10f820302de0d4c12d8e4b0de5096e2ab8191852207320b7c2cd161a0b442f7821f040608242ee81f504b609d4132816f08ee174c0c8416f961a09d416682d1050205bc3ae871682df17bc292852b161a0b4416684510bba009c3f1876b039209241ac861104de05bc19a4281961a0b441668c470e2d09962f78b0d05a20b342ee8265063509d62948583039909961a78e76832317742f782cd161a0b4410f820904ba114c0c08f8106b20bfc0c8425d8ff63d8a12dc21f03ea082404b810508a6037c3fd420380be017404b833c814b2c3416882cd0242080c052412184b6))))) (q (q (q (ReplayFast.packedGroup 6 0x76c4ef84410441023e2a8876b03d6155c01682d5001a024c02dc9bd00b322b40ed8954808335dc06584c512e205644af403181a61d5433a87530cb21d2c37b86eb0ce22ae407389a71336032c4be896b0f8211ec0188c04805b002c2c385df0f4a0bfc016805900b60244020808f0a1902462c382910129023e01084be80b7161c148859d005a056c02d828f00f23bf428e852b081d016e01687a500b2002c020820b1fce0b2c2a1808e80b3161c148859d005a056c17f800b0bbe026c21b805900520a24314805b02ba0c5c165854905823f9a02cc5912006005403f8056805b3c042ab8551005a0bfc138816305ae01642958091074e19dc7c3813681230164295851d0aa2161c45d815c80b3155c0b182d70b0e0a44016855100b209c417f87a50016177c3b58199024a02d428e8091081e07243148b7d097d0666016855104e2077c21b859882c7161c016855104e20bfc2ef820b1632058c19a8b6105da13545bb843702ba0c5c7ca80b3816a147202cc2711b4a1662016c29105fe161c0a182490aa200b445d8ee0805b050c2a8858705fe0a440e487a50bbe00a4147859d0cee02cc431802d121a016423a8374805b161c14885df05fe0924014859d0aa218a42048677016604e40a185570f4a0664016827705ee0cd2059c587052216742a886770aae066413b8335055202ca0ccc20b1fce047416b40e381ba23b42bb80e301ba182479789be81c7002c25880e28303182c38640e781a61d2c2eb852d144a2d7a069c1991ee206b425d85811ebe039c28780d309b21d7c2cb81e50b3a060414589d3081906b60d68fa1033218040d78a8308fe298454683850db506be005802117ca1b840e941ad8332002c3008fa1091603fc44241998c02066401081a1890a038a0ccc6011f422a1a0c9cf7d0ab505e62f08e910dba3b0c23541758b0a384a030c0610cbd05be03083ce82db0184738414580c21a8209bc58700520682082c07d057103e602b866081d7002c75e40c9968604da062c00b0399029e16d80f3032a04f40a24067931601cc4784065896205d426584ea80c715dc351406180ca05b407587f902f21d2c33d806102de2022030c06502da03ac3fc857900ce018433d806306fe1004254881480c71bdc03180f9014d018e0b680eb0ff2018c0338447102a12a425040a780ca05b407587f9018a032419b8033014e207c3c982eb020903ae0b68065018a0c74075416d80ca03140648337006603743c2872b0e9a19f47d0860112020dfc5ee880b090603fc3bc410580422022032c0c5019201944168fa10e9619c4412800b0ece207a032c0c500ca1cac3a68fa10bfa209c2f2816c80cb03140c987b500c6019c03281050aa2209c3fb8fa10aea1d2c2b686f70b5e399c4084105818a032419b803303261ed408284fd0b4a16c42fe874b0d5e1bdc2a880c900c6019c03288271bf61f64408876106f2201a082c0c503261ed403380650ada15dc2a888270f2234ec08285810192018c03380650d5e1bdc4ea87d905fa20443b086ab100e236440e4193818a032403380650bca365c2fe88270e96002c338876710450606751856f05cd03260648179818a3e843e1416d8aa21ed2064c7a3019205b20b7c06700c215e44f6416d8e961ca43d8878501b90326064874b0dee177c2bf8b610946002c065806300ce1eac24f84c50f8505a624c87ae82b7002c18f857f05420bec1488fe7062a15242ce855109a903263a5815b00161d2c064867100c60184258814b02f2058607f80bc82b71abc03180650f360ba43cf40eb97ae28243c240c582b603143c487bd0aae1e0403081610f6a3bac3d840c58f861ef40b4816d1032018c033806100ca0314398872f0cba19ac32b8181001603ac255849f098206e4694814b0aea2c0c3fb40eb8f7a1774075806300ce01943f2881113aa34a43ea84a3096e285c3f840c58f7a05bc062818180c6019c40a84ab0ec2127c40484c11ead03160338065018905be3de806700ca1bfc32b866b001603143de85dd020a03ac03180650fd2205441289d5095617643ee853105fa15e41b187f882d31f0c031806702b61d9c33786f50d561eaa0b2c5d90acd05862aa87bc82b703ac3d141059f2e2d42074c0e9017903ae03e87bc818b365c2aa87b4817f2844517896714f5029e2bd80a7037e33d414e837f037a33d40e98bdd15b62c2c30588a2814f15ec67a81b481170c842a18b98808f17843468bfa80830c94193402580162f9425c80191ebe097c0454019804200940aa802105aa0094023801908ca3c8c020808b8042009c2f0885915ed01060128021017e010408b85048033011c012801900422f9405f808b014e0fb4060ca3302fa29c2053c0210065022e1f08117062d011e0128dc9008e37141dd8dca808f37240208dc30782372a020c36b1e2500964e5826d0896008400c87d3008204e423484a3020a022c0cb8047018a065c012404786fe0dac1d883a1008e074c71289bd1d7a0302045c02105aa272c136844b004200643e98041020a1b7c36080c5107206644e4808b014e147a062c9cb04da04e4329404181fa059c0b082d90ca5009608f87968033008400c842f012e3c7400c8041006a009478980a786d61412012c0210032010401a80eb001210bc01e8069004e112c2f08be508ce188c52380c508ee) (ReplayFast.packedGroup 6 0x7644c78259070e120432d4047810e155c4cf89a70c0e33d4023898f0aaa268450181851301011e0438557133e02b44a589a70196011c05440ad810e02b420880bc815b01640838195114602a4065817d090e014c64180b500ba3e2c02f80138026025c09c87f4815301644b84087810e269204cc00d02d23ac2043c3ab00b233d401980dd16ce034c3a5852d013215cc006899e80b3037403e89a5134e016447380870196178c005899f1b9e228a053c00f0efd0166053805900fa2694069874b005a0a444cf80a908620372054c07d134a016418589810af2039a053c0870195026606e857711cd021e26f807d134a269c2f1860719ea037459a81cb0aee267c01688e680b301f44d2814d133e00b4473894b010e263c00580cb134e181c2f380591bf9021e0058cf5019600b447389a7010e2604242857d1ce9021e4d38a950aa2257c4d0869d1145018602988a280af0a4402e82e080ab06fc7d5404788f205f42f584b5070e0c3c59d86c30d8a1bac33f845b0b660ada01cc2ad006500c63018061009a0aca007c08700aa1874310800f0062177c0e680390e8e011c0998056806302645668031001e015402385df0c42177430e8b9f202e04cc12640998062003c02a811f00aa011c2ef86210bba178430e80d101e6093405f4031801e01540188127018e011c30f85df0c42177430e822f01a2303416d84170b8900c62f0858b0062130404c8d77014e03da04cc03109821784007858b0c3e02645a280a71aee13ec32240a7801e047c02a409980aa178409280f2806302642f08c3d0061026630f84f4801f2fdc5fd800f07762fc2007c00f07822fba043c0470c3a167202ac09900aa021c1df83c71849026602a8087008e18742ce800f2051021e02a80470c3a167457583bb07822b940078ae080ab2bbc02a847318520ef461c4055810e0154577408780aa30e4023861d0b3a01542db85bd0786306c007847680ef15142ac405580aa01dc5668b4080ef03542f0808701ea01da043c11917ed01de023861f0bbe18842ee85e10c3a2aec7538bf717363ce412682db0432405a02ac61f09e617841e38af300aa2b3456480f3008e046408a86ac80ab13840964047808e02642dd80770152029c02a85bf008e16dc04382c906a6040c07f80990c3e177c2ee85e1076211cc14884f5039a3ad43468b9f0f061df438c81a9177902a605380550b7e011c2db808705920d4c07f861f0bba17840548473160a13d43468aee8153011c04c85bb00ed021e02a80a7068e03fc2f080f3015901de2cd82e6808f015405385df0586011c0c88b8c808f01541618077020e029c2ef85dd0522011c80b880d0b8901de0b08055814e02642dd8055051a0a544f9859b018601dc17383b1016e02a203bc0a7068e177c0e680990b7e17742f081b11f6204bc2a58561002a008c1d180770d9e405c1418087062205344b140c38bbe01540e685dd0bc22e3480b814d132611fc5fd40a7814e015450c85dd05aa177c0e68b8d0fe60a0c1998087061e2faa053ca190b6e16fc2ee80a704d2099c7db40a780aa3aec14b8f1911ea03fc2ef81cd0bba0b6c5ed815116e6029c13040bfa02e2cc205bc6210bba03f408182d708b1029e0878bfa8133177c2ee8558812b0c2435f40838612131429987c51312075c33585a901060b8a049c58d01b902463098ad30a321bec3b781f10d0614e2037c1d907f101a62eb83f880b7037407182bd11b901662bb80dc8083182c7f4403195aa032a014ce6b018500362ab802d001a154402d8041001600b42ab80290aa2008455c8d6b11de310c7b8874b0eaa14b433a812d01ba00c42ba80bf131a25b42c681588083003429281c70392177c30780990aae003401680330aa226f4014852b038e0bf40f482d500b2024a018c95b01c22562014c095001600b40068091014e00a42958525038e07242a885df00422ae4073803100820a64345806900de103a020c0d30e961abc06e80411d9a16342ae8dfb12c9029e0488029001a14940e381c90bbe026204ac0910052003429281c70392177c04a809990021cea04ac5510aae26f4016800b019625ec4b489c500a22342048c557005a00342a8805b987600ee16a80930066016a006c02d001a00ec17e80910d36174448e8e4b02d6283a006c0910d36161c01d82fd1086003428487af081e01ec04a40919c9600b4006803b0b0e0bf4421839907222a7417b82f30422083c3c58c20811f0a4c813403b801a026400f85870aa200ec38380a70e82009c09d844d036e2bb4016850b0046006c04885570016192c047868d016e03f409040b7832e3214094408f811e0ecc0cb87f4811f023c16a8e30814f09341218627041a167435b8412813300ec0138552812300342c384bd1c2500ee048803b001a01ec034869b012b04044094091804e00342058029074d023e7ba83068077155c016803301b60cb405a800d0052161c2ef803b047a0b547108e1f078632a201dc5510b0e2c042ab802d0066036c0068551137a0cb4005821b006605ec0478a8f13d228f47c2803b11f9023e65c864f1c2e382c720804b11b622d446088d304a602dc21f827b099605b2006c08f001a155c016800b004203fc053408f8aae00b416a85870aa22c0404780910e8202d404c4091801600342ab85510126062c4568093137a)) (q (ReplayFast.packedGroup 6 0x1cb2002c2fd008e182c053812d001600043078af701ba03ac280813311fd000e14887a5000600a408781a3000a3ccc03c86f1029100160018029021e160c00482911fce082c002818d1b4a35e409080f307aa0822014c00300120a44016858302520e740148fe70416012419c80d1015e0c4a014c02d00120e7409480030b060bfc148859d04ee00a404b818f0fce00ac0a18249007e156401a81d1188e15140858bf5066a1254165812080570a442c1859d0b1600b4050800080530a442c1859d0b1600b4004812900020bfc05085908007000c004802d05fe160c0148129073a0c4c25f80be8053000c148802d0b0600ac00482ff052200b42c180290046005c2f6860d0d2e023c317859d01c21ba2001c2ff005a160c00180b28057167403b81de8013008417f807f09722bdc07080dd061a00ac02382ff05220cdc2c1821b1e66135c04080b5183a002417082af065e0d24129804d07a63d940a9814480ff0a44016858300fe16742ac8545186a2a2a03fc20b1fce0bfc16b812300fe2b3c2e586e680ff082c7f382d7031202b401680490ab2058c28e807f002a05820b1c1ab02c3295c78040ad84163f9c3d2802d05ae156405685951e01057600680dd000212f43938113106d000600089b682b7000427640eb800203aa033c00100cd030600080c0827b000409e4051800201420acc001137905460009016829b000464f413780022f8a099c0011c5504be0008ebc825b000448f412980021e52093c0010be1049600083fc824300044dd411580022502089c0011db504460008eb281f300043ff40d380021efa05bc001104102a6000898a80f70004519406f800229c2034c00112f50196000896880c300044aa405d8002266202dc0010f0d015e000893080830004485403980022712019c00111e1001e00088ac800702d41f280f880030004001802d008e016c069874b0bae01040038003039e2e2a003c05b0002000c01680d30e9600e455c85d7000e03745b3824111e5001e06e80cb005a034c3a585d706c223940038046800300e4001803301a61d5433a8057000204b400680dd0aee045446f400180ae00e40018001001a011c09680dd000e02a2000c003001a00cc06987550cea1d4c32c80390002017404c8047187a25bc4c8817d1f6a2804492405d800600345c58057822200ca027c09b0c1e064a01cc00b000700e40258003141a2892025c4ab008d000e001803980de26e2001c06f0072009c02e804f00960a441278001034e000c0e981430a3a003c687807b0ed2015a025c58300ba012c0378962809701bc0898974800706f47d087510d1200042fc85ed0096003c001855903fa09e40d1858b0b2a270c15d404b9f421d2c0378b69009601a202ec04f1f421d3403780a700c2011a027c0cb008e13140e0805d0179012e0378388800322bc092800d0001001e23d888d0ea619643a586f70dd608ea000c6070242175c000805b01a61d2c2a3888680033e843a986590e92397c3a8862d0e961bdc37583eb024212c405b82dd00de1214264806500b60ab402384c51246378c8058bc70886098c18c86bb1fee1b340b7899700960004003804f071a0f2205bc8af00b6034c3aa86750242226c4b3889d00b6034c3a581250242175c01680b701b9049603788a68243032c037800b114d01be0a6812100de074a090c1bd0936034a089c0d30eaa19d47bf87cf02b101be0a680d30ea2044c2c480dd024a0954037814d01ba15cc069874d0242011a037c14d01ba15cc08984bb01ae01ba092c027022501be069874b0bae008403741218bae0604096411591c2259c47941138a2628340a6811181a61d2c2eb8041008d017607f805c821f162425d80d0820723cc457895712fa07e44df40f5990e087464c40e7838a20d2072c20509f5038e3118914801f003c1b140e1801e3f8a06cc00f01b1036e0078ae281af003c28a40d1801e3a62064c00f15cd031e007836e8187003c74840bf801e18a2056c2ff0312060c37e80c880b701742a8805d001a02b40058c3d0bae27fc2fd874b0ea218ec06580dd016e0d84792805a816f0d8444340ad80ba02b405f80b7097a27446008174816f0174056800b03420174056855113fe02da05fc03300ba15442bf82951f3902de5b3830b0d9102b6006805c815315dc4794075861e0aca02ec14d0073017401c894e80bb003c0a6894f00ba26e47d0874b0d5e01d42e288eb0b0212ec5b08963010f035c06e4075829a26e47d0874d129e0a440238061014e068c118896280c3175c4c283890e2101764dc8fa10e92397c065805d0522160c19d804680bb26e406586070bce283459a40478152017402389a5114610444a58555134e061c4d04059801e01d41b14047808e021c03081d900b225c44d38047029a034c07387490eaa15ec2bc8e5f0cea239c4c084bb014e257c24e8e3880c302b405b806080bb017405e40b7808e12e402c89710a1e02dc0b889a70d6a257a05bc00f0a2a2032056c047010f002c4cf4061934e09ac303830b102e260202ec05d00c203943e9804680c3021c4d2826b091601644b885fb0ea6191c0bb806102250176043810700b209644b889a502ee09ac24585fb0ea6191c088401398e2034402e805f1b82004a043c10700b22c34169804700b225c40bb81071146014c005899f0162) (ReplayFast.packedGroup 6 0x562008c02b009600346b580390c0e1d6c30a86051cbe004417d80dd002e001c0ac89c705420af40304017809600b200ac3870a4100460068d6b00d200ac02580390c0e134c29986630cea00346b5807909820174015803300de05c40be80cb0016011c000850f019e1124054813f0385003600a804b001a0004008801f0ce5004600a8011001a00040258019006a2f72008c011002a2f741bf8003152a00ac00b4011802a0034000801b0021005e00a81270096003400b80008023012c008401f802a00340a8401b870a02a2008c6910001003600d89d10aa20084011800d002a007c59b852b000e004400a80470fa603ec07e811d023e032c09c806105aa00e437982e5014a0192011c01b008e182c006801513a2007c59b837f0fa600cc06580a900ce11045878b4e8043007c00a801b0fa6004405e8fcb05ae001c0298cb1090e032a00fc9cb0037006c00f852b0e4d006e0088021004a03f406a8139002a037400f801100420094393839301da045c01180d5089600a400d8a55008611d459b804707ce00bc05483d100e634bc62d83bf1a5900be00a803280531c9c1c9801501a621e2012c0d502ce091c78e80a3040e03bc1cd808d0ba2123409a86250f91008e04c80218aa200540118011004e00840ac402380220054011811905ad008e00a8023072a004406a839b001a3f4c3a1815501de03f41ab832d11121f32011c727003f004422586230c4e119400f8799019a17442e1850b0a0e008c04e880301bd008e00888571a3a0a1200fc6270046007c00686928047003430c852500461af400881550c4e00543498c3b040e00ec07e83568047004422585f3058e036401f401f803e0a9c75481ab1d2d008606e850301ba0184019803900ca0144078401782a23a5200ac021002e272c3e9855501fa005436b84dd067d00562ab80210926005c07e8bd1139609b409c811f023a026c0448014804300442f781e30209005e03e801105a6124a00ac7f517860f1c0a040118046155c07f80110046008405e8015072a0e4c7e580b1166e009400b83e7005d0096035806d0aa202dc07c805b013e24d40ac844100a6010200bc1bb004500564e58a070f6e008c1cd8015002200840458025002e00f44e5402580460e6c01080150d26272a00bc39b002a085c012855102b215fc00b80bd006e00a42cd804100a6001a020c0dd199e326c2c68114805300dc2ce8b7903bd00962a8857f017a00940a68053005200de5828f9d00bd00a60148c871932315c05482230882015a014c3b500ce316427780a88023008c01480150022005c1cd87b7050a02f40208037007a065409e8045004a0b6c5cb814c808b04f40ca82db1b91010601480230736272a014c023005227443e980ff017a00840258195027a021402080330152032c01c857d090e2ad403f8068808302a422080ca8053040437640238bee008422580450c32128c25c8047097a00a403e841102f2065401181e7017a028402080ca81431fcc33940418bb2182c243817f1b6e320c2718053098a07545954023804600a4022841100fa12f402384b9094618642fb802108961554050815f0542010428840a19232219c0ca860b042e032c4c289b9088213147658b6d11d621c44b14041818e1d8a011c0290822112c00a8023040e147a014c045097a011c25c84a30c4e18642fb80210896028415180c3005203fc092860b19ee14c431f8015010a081c0578195025604c40a380db008100a6050801f002a112c0228619004212f404285f701860324521813b0051028602280210c3217dc2258179008a12f4010812519ee011c30584b90946028409585310c7e02b407f80af827a019c0a540ad8e86022e07f8a4303ee022c10940a1808a12f401080a1166e3f4c4e540a1804200a60a88045097a008402384b90c4e00cc0928cf70c16028403282a105e624d474d830303fe067c01440a18262019c678404182b60102022c9290e4e03fc0224097800200ac28d862b0c6e169428b408f8e2a1cd2041cbff010601f40c6800b000600040a88033039a15ec287839d025237bc290871b0e3a19343338067015206741168d1304560f1c05a81ff01e9020e5ff807d02410206002815080ff019c0be8afe80f3001403f80a900f200cc025800b0072000430381650cce107c003407f80f20014019804b001600e400086071df21b0c202817100dd01e603c807b8c0e00e203cc0050066032c0be802b205e01de361806e804b12f40ba4005800a019406e804b008e00ac01c86070006003467b851b0c5601a41848025019615c4041402580060034000802515ae0172037cfb5000d00ae06e85770ae600ac019400581ba182417e860f0006003401c8069000233dc2b98501009614b428d87090c7a00140ff804702e602a4007815d019605f46228a00800b000c67b8609000215cc02584d30a0201a401c800505fa0bc414c82a100c217ac1878685008e00e417e860f131211240658af700b9013622a8201179901260868006807f030c1554035906e0372016c55100020544339402b801a0002014c07b179a01ba002c0dd0c1200141818003005600340008cf7025e14040888029070a23fa015c0050606011c089800301ba1824006815d000233dc2b984d30cc6032c67b80011d5e2f344b7402981821afc03d400980a2))) (q (q (ReplayFast.packedGroup 5 0x86c079802d0012073401b800b115e120430384b502ee00d46ae8227044a053a01ac4b502ee00d201bc21b0012073405e8033005e03cc13e8053006e06fc4c9817709023d247da40379aae2c14631403586821b0c77c88a6806702f4012802f01e600840298481002500be01780070ad6002405e80e704fa086c5b1811b189a1c7433a8665021100be0748024805b176c0054005800a040a015c005162d00a60028ecc80030b3c0004025800a25ba011c00512ed0086002889c803f00144ba401b800a25f200cc0051289005e00288e0802b10ac4a74011800a28ac44e400f800a0652005c04b001600244c9400b8016264400a80010822000400280470c1625bc45080bd02ee00442aa88e5132a009c501897f0976003c31a80e5009d0056002800b1322011c30585d912de266c4a4830f0bd6005426084cf099a13cc25d897f0af205941e586b31382192405d825700ea00c445081db03e23a242c94015800a25242f5896f061e176431b85790ae625fc002896f0a1e3d7c0b884c1173a279a005c99b000a181c4b7817d0016228447280119df239e2005c5d90016004400a8573118d0056002896f02fa1acc4584011800a0004005860712de05f42ec88c7082215cc0738095009a22da005c00512de05f426f80111292002c00085d90c0e15cc298865909be104402380b91401002e0008005004e10440ca80f3034e21cc7d9800a8023176443f86b28017014c63040098aae0002003c5550001001603e800080072c34000c00d000a000c0038ab9000235ac0158009024200cc01c82cb0c0e0184299866b010e00440324009800a000c003802b0022019402e80cb034a011a003c00b000a000c00081cd02a2020c00380091666003c1a7850e8013002c05585b910b9001e0058005000607340a8808302520e746ad8fd300ce344a000c04b000a000c0088015000a000c0628015001206f40038551000100266b58005000600ac0ac80dd026e002200ac017002a032c02e84791bd1005e002800302a215440ac80390c0e00540198ab91ad600ac28d863d002e037409b8062802f00140018010802b002c04080050106356400180f313461c2c0338d10800f01740158c4508ad00160158d6b00d2001c55c80390c0e14b436180cb000a00e4008896700c9001e03480071ad60054025803900ca0c2403d800b012e130403c4015800a0042003c0691ad600ac0028007019600e40198607205e05f403b400780ba0014025837f1ad600ac0058001071602a4019800700f616040cd853300e2199c59e40118072181c006805d005635ac025851b0c56004400b85510002054400a401780a2) (ReplayFast.packedGroup 4 0x266a00cc00d0016266c1c3801f001a001c00589bf00a602f40008957000a266c1c380170e261a9477f80230d210016006800b13360e1c003801711e60014012800100a602f2005c00d000e005c00d8001017a014c005802711ca265400c8c4c804f002c00d8001017a014c0038017070e120401288ed09fe009c28b861300620072013c001017a1c6c32a8460804b2cbc00cc68700a9002e003800b0096003400c89948017003401280190015009604985e9002e008c18480908047003425180d70b69006e025800d0a2600bc00b80070036167c3b6876f0e2a1a0c50a899500430e1c00fc90101b9006e006894900330e1c3484017802e002400f4017800e008c00d800d09fe00840128387004e005c2bd802b0a421c4c30280930df20064000802c804f0024006801f01ba0084012838712021c4c3028501000e008c01486f90032000401380bd0b362c1401a40278002003405e8583003e0084012838700a6120401381a706ce330405f86e5073a102c071403580a612046684033915e3dcc0104031801a00b42a6402f800e024c4d98093115200bc43f85d90bd6024c3038033061e012c3ad83cb0c6e1afc3528257017610b40ab80310b263a240f882b28067024c011402f8126001c4a84003870e002a000c001000500b605e8033005e)) (q (ReplayFast.packedGroup 3 0xbc001859f0eda1c5400f400f801a002c3038005020e001c02488a11152003c01685ab110e029c44f400f801a00140838017019605fc00780e70655000e0068002801722bc002c00b000a002400389b28017003400b800b000a00244dc8187129e000405e805316c603cc009400b801a001400489b91326002c00084810179002e00b8005129e0c3c003802f136600542cf827f0ede16c436a4005801a005c003800b133626fc1c384ff0032001400080bd0902006c377862b0a2e184c07b801c80370034230899a800b006400285830016001c4df895703b6006c389871d0c0a199450a87cf03f5006e006800b0042) (q (ReplayFast.packedGroup 2 0x4444c8ad300b21db4047889e801f003400180170016181c00285e90126228444d84791eb2012406581710b56143c44f4009800a22a2001c00d0006005c0058607000a2284019889b000e012445485ab0bd2024c44f8f5915a605c43ba850f0cea259c06540038016001400b800f017a000444c80090092) (ReplayFast.packedGroup 1 0x1a00140038009001e183c00580930006005c450848108f2012405e80cb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30316 : (runProg 6 (evenMask 217) (s30316,get4 s30316 0) p30316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h36 h64 h75 h78 h84 h90 h104 h107 h108 h109 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s30316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4552 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R (R Z5505 u117 117) u127 127),Z1032,Z1032⟩,⟨Z1949,(R Z6568 u28 28),Z1949,Z1949⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7588 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4887,Z296,Z296⟩,⟨Z1203,(R Z5752 u127 127),Z1203,Z1203⟩,⟨(R u36 Z2257 36),(R Z6783 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3500⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z5224,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6044,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6928 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨Z783,(R (R (R Z5365 u26 26) u90 90) u109 109),Z783,Z783⟩,⟨(R u36 Z1714 36),(R Z6334 u108 108),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7153 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R Z5571 u127 127),Z1080,Z1080⟩,⟨(R u7 Z1987 7),Z6628,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),Z5845,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2320,Z6831,Z2320,Z2320⟩,Z3550⟩,⟨⟨Z583,Z5270,Z583,Z583⟩,⟨Z1581,(R Z6082 u104 104),Z1581,Z1581⟩,⟨(R Z2586 u52 52),(R Z6993 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3786⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),Z6392,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2936 57),Z7308,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4785 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5625 u109 109),Z1121,Z1121⟩,⟨(R u36 Z2041 36),(R Z6688 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3322,(R (R Z7787 u104 104) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z5125 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u75 Z1373 75),(R Z5934 u104 104),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2401,(R Z6859 u108 108),Z2401,Z2401⟩,Z3614⟩,⟨⟨(R u14 Z654 14),(R Z5312 u127 127),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6150 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z7064 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3837⟩,⟨⟨Z880,(R (R (R Z5413 u26 26) u90 90) u117 117),Z880,Z880⟩,⟨(R u36 Z1829 36),Z6440,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2954 121),(R Z7444 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4309 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4812 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5716 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,Z6733,Z2162,Z2162⟩,Z3434⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5195 u26 26) u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1464,Z5998,Z1464,Z1464⟩,⟨Z2459,Z6892,Z2459,Z2459⟩,Z3675⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5333 u26 26) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u1 Z1663 1),(R Z6276 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,(R Z7097 u28 28),Z2729,Z2729⟩,Z3876⟩,⟨⟨Z942,(R Z5465 u109 109),Z942,Z942⟩,⟨(R Z1919 u109 109),Z6508,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4575 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R Z5517 u117 117),Z1047,Z1047⟩,⟨Z1959,(R Z6584 u104 104),Z1959,Z1959⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5058 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z5777,Z1210,Z1210⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,Z3512⟩,⟨⟨Z557,(R Z5231 u117 117),Z557,Z557⟩,⟨Z1557,Z6052,Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6937,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨Z801,(R (R (R Z5369 u26 26) u90 90) u117 117),Z801,Z801⟩,⟨(R u36 Z1727 36),Z6356,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u126 Z2818 126),(R (R Z7163 u104 104) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1092,(R Z5586 u127 127),Z1092,Z1092⟩,⟨(R u7 Z1995 7),(R Z6638 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7743 u28 28) u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1280 121),(R Z5858 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2356 62),(R Z6839 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3575⟩,⟨⟨(R Z598 u108 108),(R Z5287 u109 109),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1590,Z6098,Z1590,Z1590⟩,⟨(R u116 Z2599 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R (R Z5397 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R Z7333 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4791 u26 26) u90 90) u109 109),Z87,Z87⟩,⟨Z1126,Z5632,Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7809 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z366 71),(R Z5155 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨Z2409,(R Z6869 u104 104),Z2409,Z2409⟩,Z3619⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5317 u26 26) u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1638,Z6168,Z1638,Z1638⟩,⟨(R u116 Z2647 116),(R Z7072 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨Z909,Z5424,Z909,Z909⟩,⟨(R (R u36 Z1842 36) u52 52),Z6460,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2958 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4834 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5730 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),(R Z6738 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3445⟩,⟨⟨(R u14 Z453 14),(R (R Z5201 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1472 u30 30),Z6008,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2475 u64 64),(R Z6896 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3707⟩,⟨⟨(R u71 Z745 71),(R (R Z5338 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z6296,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2740,(R Z7128 u28 28),Z2740,Z2740⟩,Z3880⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5471,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6532,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4627 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,Z5537,Z1054,Z1054⟩,⟨(R Z1973 u104 104),Z6602,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z3181 62),(R (R Z7623 u104 104) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5065 u84 84) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R Z5818 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,Z6810,Z2304,Z2304⟩,Z3522⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z5243 u117 117),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1566,(R Z6062 u28 28),Z1566,Z1566⟩,⟨(R Z2556 u117 117),(R Z6949 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3764⟩,⟨⟨(R Z805 u78 78),(R (R Z5375 u26 26) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1744,Z6368,Z1744,Z1744⟩,⟨Z2840,Z7294,Z2840,Z2840⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4732 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R Z5604 u117 117),Z1104,Z1104⟩,⟨(R u71 Z2018 71),(R Z6654 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R (R Z7750 u28 28) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z337 7),(R Z5092 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,Z5878,Z1359,Z1359⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6844 u28 28) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3593⟩,⟨⟨(R u14 Z609 14),Z5296,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1603 u127 127),Z6114,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2626,Z7053,Z2626,Z2626⟩,Z3809⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6418,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2946 57),Z7398,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1132 7),Z5641,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6717,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3372,(R Z7824 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z404 1),(R Z5172 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1439,Z5972,Z1439,Z1439⟩,⟨(R Z2423 u43 43),(R Z6880 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨Z705,(R (R Z5322 u26 26) u90 90),Z705,Z705⟩,⟨Z1646,Z6244,Z1646,Z1646⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7078 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3862⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5435 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z6472,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z7465,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4364⟩⟩,⟨⟨⟨Z247,Z4861,Z247,Z247⟩,⟨(R u71 Z1171 71),Z5736,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6744 u108 108),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3452⟩,⟨⟨(R Z488 u78 78),(R (R Z5206 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1495,(R Z6016 u108 108),Z1495,Z1495⟩,⟨Z2484,Z6918,Z2484,Z2484⟩,Z3713⟩,⟨⟨Z758,(R (R (R Z5344 u26 26) u90 90) u109 109),Z758,Z758⟩,⟨(R u65 Z1695 65),Z6308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2772,(R (R Z7133 u28 28) u108 108),Z2772,Z2772⟩,Z3884⟩,⟨⟨Z971,(R Z5486 u109 109),Z971,Z971⟩,⟨Z1927,(R Z6542 u28 28),Z1927,Z1927⟩,⟨(R u121 Z3048 121),(R Z7547 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4523 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4647 u109 109) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u117 117),(R Z5560 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1977,(R Z6612 u104 104),Z1977,Z1977⟩,⟨(R u126 Z3198 126),(R Z7707 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5828 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2313,Z6821,Z2313,Z2313⟩,Z3534⟩,⟨⟨(R u75 Z575 75),Z5262,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1574,Z6072,Z1574,Z1574⟩,⟨(R Z2582 u52 52),(R Z6967 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780⟩,⟨⟨Z809,(R (R Z5380 u26 26) u90 90),Z809,Z809⟩,⟨Z1757,Z6380,Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),Z7300,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4253 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4761 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,Z5612,Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R (R Z6674 u104 104) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3235 u64 64),(R (R Z7765 u28 28) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5107 u84 84) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5918,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u126 Z2386 126),(R Z6852 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3608⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5302 u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1614,(R Z6130 u28 28),Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R Z7058 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),(R Z6430 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2950 121),Z7408,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4803,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5709 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6724,Z2151,Z2151⟩,Z3385⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1445 u84 84),Z5988,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2432 107),Z6888,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩,⟨⟨(R u7 Z719 7),(R (R Z5327 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u128 128),Z6260,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7085 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3868⟩,⟨⟨Z921,Z5454,Z921,Z921⟩,⟨Z1894,Z6484,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7494,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4399⟩⟩,⟨⟨⟨Z289,(R (R Z4882 u109 109) u127 127),Z289,Z289⟩,⟨Z1182,(R Z5742 u127 127),Z1182,Z1182⟩,⟨(R u36 Z2253 36),Z6768,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3469⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5216,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6922 u28 28),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3737⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1703 65),Z6320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2789 62),Z7145,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4047 u127 127)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5493 u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1936,(R (R Z6552 u28 28) u104 104),Z1936,Z1936⟩,⟨Z3071,Z7577,Z3071,Z3071⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4560 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5508 u127 127),Z1038,Z1038⟩,⟨Z1950,Z6572,Z1950,Z1950⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7589 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4888 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u56 56),(R (R Z5767 u109 109) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2258,(R Z6789 u108 108),Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z5225,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6932,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨Z790,(R (R Z5366 u26 26) u90 90),Z790,Z790⟩,⟨(R u36 Z1723 36),Z6340,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7154 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4671 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5577 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3207 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5846 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,Z6832,Z2348,Z2348⟩,Z3551⟩,⟨⟨Z584,(R Z5273 u117 117),Z584,Z584⟩,⟨Z1582,(R Z6084 u104 104),Z1582,Z1582⟩,⟨(R u116 Z2589 116),(R Z6994 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z6398,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2938 57),Z7309,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4786 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z5627 u109 109),Z1123,Z1123⟩,⟨(R u36 Z2048 36),(R Z6690 u108 108),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3326,(R Z7798 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R Z5142 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u75 Z1375 75),Z5942,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2403,(R Z6864 u104 104),Z2403,Z2403⟩,Z3615⟩,⟨⟨(R u14 Z656 14),(R (R Z5313 u26 26) u90 90),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1634,(R Z6152 u104 104),Z1634,Z1634⟩,⟨(R u116 Z2644 116),Z7065,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3839⟩,⟨⟨(R Z885 u26 26),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1831 36),Z6448,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2955 121),(R Z7445 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5725 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6734,Z2171,Z2171⟩,Z3437⟩,⟨⟨(R u65 Z431 65),(R (R Z5197 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z6000,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R (R Z5334 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z6280 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R Z7114 u108 108),Z2732,Z2732⟩,Z3877⟩,⟨⟨Z958,Z5466,Z958,Z958⟩,⟨(R Z1920 u117 117),Z6512,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3019 57),Z7515,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4587 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,Z5519,Z1049,Z1049⟩,⟨Z1968,(R Z6588 u108 108),Z1968,Z1968⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7601 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5059 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z5784 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u36 Z2262 36),(R Z6801 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3515⟩,⟨⟨Z559,Z5233,Z559,Z559⟩,⟨Z1558,Z6056,Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6939,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨Z802,(R (R Z5371 u26 26) u90 90),Z802,Z802⟩,⟨Z1729,Z6360,Z1729,Z1729⟩,⟨Z2825,(R Z7164 u104 104),Z2825,Z2825⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5598,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6640 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3228,(R (R Z7744 u28 28) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z334,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z334,Z334⟩,⟨(R Z1282 u90 90),(R Z5862 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6840 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3579⟩,⟨⟨Z599,(R (R Z5288 u109 109) u117 117),Z599,Z599⟩,⟨Z1600,Z6100,Z1600,Z1600⟩,⟨(R u116 Z2602 116),(R Z7005 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R (R Z5398 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1768 36),(R Z6410 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2942 57),(R Z7353 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4792 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,(R Z5634 u117 117),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6713,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,(R Z7812 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5156 u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1426,Z5960,Z1426,Z1426⟩,⟨Z2411,(R (R Z6874 u104 104) u108 108),Z2411,Z2411⟩,Z3620⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R (R Z5319 u26 26) u90 90) u109 109),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1640,Z6233,Z1640,Z1640⟩,⟨(R u116 Z2649 116),Z7073,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5427 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6462,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2959 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4836,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5731 u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),Z6740,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3446⟩,⟨⟨Z470,(R (R Z5202 u26 26) u90 90),Z470,Z470⟩,⟨Z1475,(R Z6010 u104 104),Z1475,Z1475⟩,⟨(R Z2477 u64 64),(R Z6897 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3708⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u65 Z1689 65),Z6300,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2741,(R Z7129 u28 28),Z2741,Z2741⟩,Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5472 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1924,(R Z6534 u28 28),Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z7539,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4632 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z5544,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u104 104),Z6604,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z3191 62),(R Z7639 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5067 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z5819 u109 109) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2306,Z6811,Z2306,Z2306⟩,Z3524⟩,⟨⟨(R Z572 u28 28),Z5258,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1568,(R Z6064 u28 28),Z1568,Z1568⟩,⟨Z2560,Z6951,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R Z806 u78 78),(R (R Z5376 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1746,Z6370,Z1746,Z1746⟩,⟨(R Z2848 u56 56),Z7295,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4751 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5606,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z6656 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3232 u64 64),(R (R Z7754 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5094 u84 84) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5890,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u62 Z2365 62),Z6848,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3594⟩,⟨⟨Z615,(R Z5297 u127 127),Z615,Z615⟩,⟨(R Z1604 u127 127),Z6116,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2631,Z7054,Z2631,Z2631⟩,Z3820⟩,⟨⟨(R u65 Z851 65),(R (R Z5403 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6420,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4797 u26 26) u90 90),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u7 Z1135 7),(R Z5648 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6718,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3373,(R Z7826 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z405 1),(R Z5176 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5976,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2425,Z6885,Z2425,Z2425⟩,Z3651⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z6248,Z1649,Z1649⟩,⟨(R u116 Z2694 116),Z7079,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3863⟩,⟨⟨(R Z915 u90 90),Z5436,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z6474 u104 104),Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R (R Z7479 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4864 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1172 71),(R Z5737 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6764,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3454⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5207 u26 26) u90 90) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1496,Z6018,Z1496,Z1496⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6919,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3715⟩,⟨⟨(R u14 Z761 14),(R (R Z5345 u26 26) u90 90),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1698 65),(R Z6310 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2777 62),(R Z7134 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩,⟨⟨Z973,(R (R Z5487 u109 109) u127 127),Z973,Z973⟩,⟨Z1928,(R Z6544 u28 28),Z1928,Z1928⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7548 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4648 u109 109) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5561 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6614 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),(R Z7708 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5831 u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,(R Z6824 u104 104),Z2316,Z2316⟩,Z3545⟩,⟨⟨(R u75 Z577 75),(R Z5264 u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1577,Z6074,Z1577,Z1577⟩,⟨(R Z2583 u52 52),(R Z6978 u108 108),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3782⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1758,(R Z6382 u104 104),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7302 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4768 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5613 u117 117),Z1114,Z1114⟩,⟨(R Z2024 u104 104),(R (R Z6676 u104 104) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,Z7769,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5111 u84 84) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z5922,Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z6856,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5306 u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6136,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7059,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩,⟨⟨Z859,(R (R (R Z5408 u26 26) u90 90) u117 117),Z859,Z859⟩,⟨(R u36 Z1823 36),(R Z6432 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2951 121),Z7412,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4805 u109 109),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1143 7),Z5711,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z6725,Z2157,Z2157⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R (R Z5192 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5990 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2434 107),Z6889,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3668⟩,⟨⟨(R u7 Z720 7),(R (R Z5329 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),Z6264,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2722,Z7087,Z2722,Z2722⟩,Z3873⟩,⟨⟨Z926,(R Z5456 u109 109),Z926,Z926⟩,⟨Z1895,Z6492,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7497 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z292,Z4883,Z292,Z292⟩,⟨Z1187,(R Z5746 u127 127),Z1187,Z1187⟩,⟨Z2254,Z6779,Z2254,Z2254⟩,Z3489⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5218 u117 117),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u126 Z1530 126),Z6032,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6923,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3738⟩,⟨⟨(R u14 Z773 14),(R (R Z5350 u26 26) u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1704 65),Z6324,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2790 62),Z7146,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5495 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1937,(R (R Z6554 u28 28) u108 108),Z1937,Z1937⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7578 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5513 u109 109),Z1044,Z1044⟩,⟨Z1955,Z6576,Z1955,Z1955⟩,⟨Z3124,(R Z7590 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z298 u78 78),(R Z4893 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1206 u56 56),Z5772,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u36 Z2259 36),(R Z6796 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3505⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5227 u109 109),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1554,Z6048,Z1554,Z1554⟩,⟨(R u57 Z2525 57),Z6933,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3757⟩,⟨⟨Z791,(R (R Z5367 u26 26) u90 90),Z791,Z791⟩,⟨(R u36 Z1724 36),Z6348,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2815 126),(R Z7158 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4679 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,(R Z5580 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6634 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3208 126),(R Z7741 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5848 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),(R Z6834 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3572⟩,⟨⟨Z586,(R Z5276 u127 127),Z586,Z586⟩,⟨Z1584,(R Z6088 u108 108),Z1584,Z1584⟩,⟨(R u116 Z2590 116),(R Z6995 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,Z6400,Z1763,Z1763⟩,⟨(R u57 Z2939 57),(R Z7310 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4788 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5630 u109 109),Z1124,Z1124⟩,⟨(R Z2054 u56 56),(R Z6692 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3333,(R Z7799 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),(R Z5146 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u75 Z1377 75),Z5950,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2404,(R Z6865 u108 108),Z2404,Z2404⟩,Z3616⟩,⟨⟨(R u14 Z657 14),(R (R Z5314 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1635,(R Z6154 u108 108),Z1635,Z1635⟩,⟨(R u116 Z2645 116),Z7068,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3840⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5417 u26 26) u90 90) u127 127),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1833 36),Z6452,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2956 121),(R Z7446 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4312 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5727 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,Z3439⟩,⟨⟨Z440,(R (R Z5198 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1470 u30 30),Z6002,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u71 Z740 71),(R (R Z5335 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z6284,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7118 u28 28),Z2735,Z2735⟩,Z3878⟩,⟨⟨Z961,Z5467,Z961,Z961⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6516 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7518 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4588 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1050,(R Z5520 u127 127),Z1050,Z1050⟩,⟨(R Z1971 u104 104),Z6592,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7607 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5060 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1217 120),(R (R Z5785 u117 117) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2297,(R Z6802 u108 108),Z2297,Z2297⟩,Z3517⟩,⟨⟨Z561,(R Z5234 u127 127),Z561,Z561⟩,⟨Z1559,Z6060,Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R Z6941 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨Z803,(R (R (R Z5372 u26 26) u90 90) u127 127),Z803,Z803⟩,⟨Z1737,(R Z6362 u28 28),Z1737,Z1737⟩,⟨Z2836,(R Z7167 u108 108),Z2836,Z2836⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4719 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),Z5601,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),Z6644,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3229,(R Z7748 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5865 u117 117) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2360 62),(R Z6841 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3589⟩,⟨⟨(R u14 Z602 14),Z5292,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1601 u127 127),Z6108,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2611,Z7016,Z2611,Z2611⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z6412 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2943 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4793 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7822,Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R (R Z5168 u84 84) u109 109) u117 117),Z387,Z387⟩,⟨Z1427,Z5966,Z1427,Z1427⟩,⟨Z2415,(R Z6875 u104 104),Z2415,Z2415⟩,Z3635⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5320 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1643,Z6236,Z1643,Z1643⟩,⟨Z2658,Z7075,Z2658,Z2658⟩,Z3860⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5429,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z7463 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4837 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5733,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,Z3449⟩,⟨⟨Z481,(R (R Z5203 u26 26) u90 90),Z481,Z481⟩,⟨Z1484,(R Z6012 u104 104),Z1484,Z1484⟩,⟨(R Z2478 u64 64),Z6898,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3710⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5341 u26 26) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u65 Z1692 65),Z6301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2744,(R Z7131 u28 28),Z2744,Z2744⟩,Z3882⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5481 u109 109),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1925,(R Z6536 u28 28),Z1925,Z1925⟩,⟨(R u57 Z3033 57),(R Z7541 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4635 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u117 117),(R Z5550 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1975,Z6606,Z1975,Z1975⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7648 u28 28) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5071 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R (R Z5822 u109 109) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2308,(R Z6813 u104 104),Z2308,Z2308⟩,Z3525⟩,⟨⟨(R u75 Z573 75),(R Z5260 u109 109),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1571,Z6068,Z1571,Z1571⟩,⟨Z2579,(R Z6955 u108 108),Z2579,Z2579⟩,Z3776⟩,⟨⟨(R Z807 u78 78),(R (R Z5377 u26 26) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1755,Z6374,Z1755,Z1755⟩,⟨(R u120 Z2857 120),(R Z7297 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5609 u109 109),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6664,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3233 u64 64),(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5100 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5898,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6849,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3595⟩,⟨⟨Z625,(R Z5299 u117 117),Z625,Z625⟩,⟨(R Z1605 u127 127),Z6124,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2632,Z7055,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),Z6424,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2948 57),(R Z7401 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4798 u26 26) u90 90) u127 127),Z162,Z162⟩,⟨(R u7 Z1137 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨Z3382,(R (R Z7845 u104 104) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5185 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5980,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),Z6886,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3656⟩,⟨⟨(R u7 Z713 7),(R (R Z5325 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z6252,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7082,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3864⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5439 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R Z6476 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z7487,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨Z270,Z4866,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5739 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6765,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3456⟩,⟨⟨(R Z490 u90 90),Z5208,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1497,Z6020,Z1497,Z1497⟩,⟨(R (R Z2503 u108 108) u128 128),Z6920,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3733⟩,⟨⟨(R u14 Z762 14),(R (R Z5346 u26 26) u90 90),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1700 65),(R Z6312 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2780 62),(R Z7136 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩,⟨⟨Z976,Z5488,Z976,Z976⟩,⟨Z1931,(R Z6548 u28 28),Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R (R Z7557 u104 104) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5562 u109 109) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6620,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R (R Z7723 u104 104) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2318,Z6828,Z2318,Z2318⟩,Z3546⟩,⟨⟨(R u75 Z578 75),Z5266,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1579,Z6076,Z1579,Z1579⟩,⟨(R Z2584 u52 52),(R Z6988 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3783⟩,⟨⟨Z811,(R (R (R Z5390 u26 26) u90 90) u109 109),Z811,Z811⟩,⟨(R Z1759 u100 100),(R Z6384 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7303 u108 108),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,Z5615,Z1116,Z1116⟩,⟨(R u36 Z2031 36),(R Z6680 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3319,(R Z7771 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R Z5113 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u75 Z1370 75),Z5926,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u126 Z2391 126),Z6857,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3610⟩,⟨⟨(R Z651 u109 109),(R Z5308 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6140,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z7061,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3833⟩,⟨⟨Z864,(R (R Z5410 u26 26) u90 90),Z864,Z864⟩,⟨(R u36 Z1825 36),(R Z6434 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4806,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5712,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R Z6726 u104 104),Z2159,Z2159⟩,Z3388⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5193 u26 26) u90 90),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1447,(R Z5992 u28 28),Z1447,Z1447⟩,⟨(R (R Z2451 u109 109) u127 127),Z6890,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5330 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u128 128),Z6268,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2723,(R Z7091 u108 108),Z2723,Z2723⟩,Z3874⟩,⟨⟨Z938,Z5457,Z938,Z938⟩,⟨Z1897,(R Z6496 u28 28),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7508 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4884,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1193,(R Z5748 u117 117),Z1193,Z1193⟩,⟨Z2255,Z6780,Z2255,Z2255⟩,Z3491⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5221 u127 127),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u126 Z1535 126),Z6040,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,Z3739⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1706,Z6328,Z1706,Z1706⟩,⟨(R u62 Z2792 62),(R Z7147 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5498 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1943,(R (R Z6556 u28 28) u108 108),Z1943,Z1943⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7581,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4567,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,Z5514,Z1046,Z1046⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7592 u28 28) u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),(R Z5773 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u36 Z2260 36),Z6798,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3509⟩,⟨⟨Z546,Z5228,Z546,Z546⟩,⟨Z1555,Z6050,Z1555,Z1555⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩,⟨⟨Z794,(R (R Z5368 u26 26) u90 90),Z794,Z794⟩,⟨(R u36 Z1726 36),Z6350,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2816 126),(R Z7159 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4691 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R (R Z5583 u117 117) u127 127),Z1089,Z1089⟩,⟨(R u7 Z1993 7),(R Z6636 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),(R Z7742 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5852 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),(R Z6835 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3574⟩,⟨⟨Z589,(R Z5285 u109 109),Z589,Z589⟩,⟨Z1585,Z6092,Z1585,Z1585⟩,⟨Z2596,(R (R Z6996 u28 28) u104 104),Z2596,Z2596⟩,Z3801⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1764 u100 100),Z6404,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4789 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5631 u109 109) u127 127),Z1125,Z1125⟩,⟨Z2083,(R Z6700 u108 108),Z2083,Z2083⟩,⟨Z3337,(R (R Z7808 u104 104) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5153 u84 84) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u75 Z1384 75),Z5956,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2405,Z6868,Z2405,Z2405⟩,Z3618⟩,⟨⟨(R u14 Z663 14),(R (R Z5316 u26 26) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1637,Z6160,Z1637,Z1637⟩,⟨(R u116 Z2646 116),Z7069,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨Z897,(R Z5423 u109 109),Z897,Z897⟩,⟨(R u36 Z1836 36),(R Z6456 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2957 121),(R Z7447 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4320⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4832,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5728 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),Z6737,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3443⟩,⟨⟨(R u14 Z447 14),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1471 u30 30),Z6004,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,Z3696⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u1 Z1677 1),Z6292,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2738,(R Z7124 u108 108),Z2738,Z2738⟩,Z3879⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5469 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6524,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3022 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4624 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z5534 u109 109),Z1051,Z1051⟩,⟨(R Z1972 u104 104),Z6600,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7608 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5062 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R Z5788 u127 127),Z1222,Z1222⟩,⟨Z2299,(R Z6808 u28 28),Z2299,Z2299⟩,Z3519⟩,⟨⟨Z564,Z5236,Z564,Z564⟩,⟨Z1560,(R Z6061 u28 28),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6942 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨Z804,(R (R (R Z5374 u26 26) u90 90) u109 109),Z804,Z804⟩,⟨Z1743,(R Z6364 u28 28),Z1743,Z1743⟩,⟨Z2838,Z7293,Z2838,Z2838⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4720 u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z5603,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3230,(R (R Z7749 u28 28) u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R (R Z5871 u117 117) u127 127),Z1352,Z1352⟩,⟨(R u62 Z2362 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3591⟩,⟨⟨(R u14 Z606 14),(R Z5294 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1602 u127 127),Z6112,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2613,(R Z7023 u108 108),Z2613,Z2613⟩,Z3808⟩,⟨⟨(R u65 Z847 65),(R (R Z5401 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6416,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2945 57),(R Z7366 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4794 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z5637 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R (R Z7823 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1430,Z5968,Z1430,Z1430⟩,⟨Z2417,(R Z6877 u104 104),Z2417,Z2417⟩,Z3645⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5321 u26 26) u90 90),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1644,Z6240,Z1644,Z1644⟩,⟨Z2665,(R Z7077 u104 104),Z2665,Z2665⟩,Z3861⟩,⟨⟨(R Z913 u84 84),(R Z5430 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z6468,Z1876,Z1876⟩,⟨(R u121 Z2961 121),(R Z7464 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4860 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5734 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),(R Z6743 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3451⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R Z6014 u108 108),Z1487,Z1487⟩,⟨(R Z2480 u64 64),Z6900,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3712⟩,⟨⟨(R u71 Z751 71),(R (R Z5342 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2745,(R (R Z7132 u28 28) u104 104),Z2745,Z2745⟩,Z3883⟩,⟨⟨(R Z969 u67 67),(R Z5482 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1926,(R Z6538 u28 28),Z1926,Z1926⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7542 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4636 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),(R Z5559 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1976 u104 104),(R Z6610 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3197 126),(R Z7701 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5072 u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5826 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R Z6814 u108 108),Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u75 Z574 75),Z5261,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1572,Z6070,Z1572,Z1572⟩,⟨(R Z2581 u52 52),(R Z6961 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1756,Z6376,Z1756,Z1756⟩,⟨(R u120 Z2858 120),Z7298,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4755 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,Z5610,Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6672,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3234 u64 64),(R (R Z7763 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5105 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5910,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6851 u104 104),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3596⟩,⟨⟨Z637,Z5301,Z637,Z637⟩,⟨Z1606,Z6128,Z1606,Z1606⟩,⟨(R Z2634 u52 52),Z7056,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),(R (R Z5406 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6428,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2949 121),(R Z7407 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4297 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4802,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5652 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z6723,Z2145,Z2145⟩,⟨Z3384,(R Z7847 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5188 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5984,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),Z6887,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3658⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u128 128),(R Z6256 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7084,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3866⟩,⟨⟨Z917,Z5441,Z917,Z917⟩,⟨Z1893,(R Z6480 u108 108),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨Z285,(R Z4867 u127 127),Z285,Z285⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6766,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3458⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5211,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1498,Z6028,Z1498,Z1498⟩,⟨(R (R Z2504 u104 104) u128 128),Z6921,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3735⟩,⟨⟨(R u14 Z770 14),(R (R Z5347 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1701 65),Z6316,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2781 62),(R Z7141 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4024⟩,⟨⟨Z982,Z5492,Z982,Z982⟩,⟨Z1934,(R (R Z6550 u28 28) u104 104),Z1934,Z1934⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4659 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5565 u109 109) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6626,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),(R Z7733 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),(R (R Z5837 u109 109) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2319,(R Z6829 u28 28),Z2319,Z2319⟩,Z3547⟩,⟨⟨(R u75 Z580 75),(R Z5267 u127 127),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1580,Z6080,Z1580,Z1580⟩,⟨Z2585,(R Z6992 u28 28),Z2585,Z2585⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R Z6386 u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2935 57),Z7307,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4784 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5616 u127 127),Z1119,Z1119⟩,⟨(R u36 Z2035 36),(R Z6686 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3321,(R Z7777 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z5120 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5930,Z1372,Z1372⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6858 u104 104),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,Z3613⟩,⟨⟨(R u14 Z653 14),(R (R Z5309 u117 117) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6144,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R Z7063 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩,⟨⟨Z877,(R (R (R Z5411 u26 26) u90 90) u127 127),Z877,Z877⟩,⟨(R u36 Z1827 36),(R Z6436 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2953 121),(R Z7419 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4807,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R Z5713 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z6732,Z2161,Z2161⟩,Z3390⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5194 u26 26) u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1461,Z5996,Z1461,Z1461⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3672⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨Z2726,Z7096,Z2726,Z2726⟩,Z3875⟩,⟨⟨Z940,Z5462,Z940,Z940⟩,⟨Z1898,Z6500,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7511,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4885 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1199,(R (R Z5749 u117 117) u127 127),Z1199,Z1199⟩,⟨(R u36 Z2256 36),Z6782,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3498⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5222,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u126 Z1541 126),Z6041,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6927 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3741⟩,⟨⟨Z777,(R (R Z5363 u26 26) u90 90),Z777,Z777⟩,⟨Z1712,(R Z6332 u104 104),Z1712,Z1712⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7148 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,(R Z5502 u127 127),Z1023,Z1023⟩,⟨Z1945,(R Z6560 u28 28),Z1945,Z1945⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7584 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30316 ok30316)
