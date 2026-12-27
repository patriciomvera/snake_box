import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31425 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 123154631229498) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 900825483422728250) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793800333) (lf 1130525562596212762) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107185) (lf 891794094777614356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7526974222789667537028) (lf 16107233392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564880016) (lf 125357211287616) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641372183) (lf 138001460625470) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 891820483057057814) (lf 3227907) (lf 3227907))) (node (node (lf 5972959241) (lf 8412679153700431380508) (lf 5972959241) (lf 5972959241)) (node (lf 864796144030826654) (lf 14362165334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 122052099096584) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 101166881308708) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 963864885371519020) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 8255045640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 104458973855752) (lf 16577781959) (lf 16577781959)) (node (lf 3506553) (lf 999906875724660804) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (node (lf 96768634470540) (lf 112156226453562) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 138000520839204) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7305658332095684329492) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 774704905868115996) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 125357748158536) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568553951430) (lf 1130534361910591562) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 7231871359099246788634) (lf 3260687) (lf 3260687))) (node (node (lf 85772310036618) (lf 126454307012636) (lf 85772310036618) (lf 85772310036618)) (node (lf 869299194036617376) (lf 16107044954) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517664) (lf 792721498568917000) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457357) (lf 1071978764487606308) (lf 3457357) (lf 3457357))) (node (node (lf 1008911880453079184) (lf 1026915281094344748) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 1130512367516958732) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 118753162035208) (lf 61030211084331) (lf 61030211084331)) (lf 819740903148535836))) (node (node (node (lf 1105927) (lf 1080981567373705302) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 15033172026) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 137999850012710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 855768595756695574) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 1008892084880883740) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311014) (lf 8412724216084984234060) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123159866687688) (lf 891789696731021320) (lf 123159866687688) (lf 123159866687688)) (node (lf 3490077) (lf 999887084515000352) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663780156267462668) (lf 1008900880973905964) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 15301804132) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 118753161674760) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 891803991053746214) (lf 3375457) (lf 3375457))) (node (node (lf 3020201989) (lf 8265006136212335362102) (lf 3020201989) (lf 3020201989)) (node (lf 14564270277) (lf 1130514567077117972) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 6272586616372495335436) (lf 7315693613) (lf 7315693613)) (lf 10469212171))) (node (node (node (lf 1269899) (lf 15033524320) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 112163071557696) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836805) (lf 1130511270421233712) (lf 14832836805) (lf 14832836805)) (node (lf 761917) (lf 765703198936973334) (lf 761917) (lf 761917))) (node (node (lf 1220741) (lf 105563585773596) (lf 1220741) (lf 1220741)) (node (lf 4094124061) (lf 1008923970718351446) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 972858889278226440) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 882793493264105504) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 81371712356360) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676963) (lf 101166881308680) (lf 15906676963) (lf 15906676963)) (node (lf 3441003) (lf 972874282441506864) (lf 3441003) (lf 3441003))) (node (node (lf 3288653833) (lf 117659958689846) (lf 3288653833) (lf 3288653833)) (node (lf 112163810721930) (lf 138003205521430) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503521126143666798638) (lf 7010555458514021908492) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 11543863340)))) (node (node (node (node (lf 548899) (lf 9329115194) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1008911876090232890) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1130496975696117792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248952497) (lf 6125012668180596998164) (lf 17248952497) (lf 17248952497))) (node (node (lf 81605370723245044590002182) (lf 6715389547731715719196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 131954281152576) (lf 1499315) (lf 1499315)) (node (lf 103367511432038939215052822) (lf 1130512371275055172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 118753162035222) (lf 3318163) (lf 3318163))) (node (node (lf 1261056276323008520) (lf 1026906483659063324) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 35738356162593) (lf 1026943867054456922) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340830) (lf 747682203089190920) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211591) (lf 972874282441244708) (lf 3211591) (lf 3211591))) (node (node (lf 6510092321) (lf 1026915279752085548) (lf 6510092321) (lf 6510092321)) (node (lf 127007083520195) (lf 138004682096648) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 107757508788232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375485) (lf 8191327255104513048646) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 1035940073541779532) (lf 872488965) (lf 872488965)) (node (lf 129754184654988) (lf 1008923970718318650) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966972619) (lf 138001997414436) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 101165002522644) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 7527091322972686172188) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 13422755912) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510288983) (lf 1130534362850115672) (lf 6510288983) (lf 6510288983)) (node (lf 3227927) (lf 7010528444612839030810) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 1080949680529866780) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027619828400288) (lf 125359358771296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490649) (lf 909815090625380360) (lf 141302345490649) (lf 141302345490649)) (node (lf 3342673) (lf 7453250308979743342630) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 11543593004) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 1071975465952673800) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 900805696441352220))) (node (node (node (lf 581639) (lf 123154631229530) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 15435874362) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1130500274902138922) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 855771894291628054) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1080949679992553500) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399019) (lf 123158993305676) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909905947) (lf 81365337014280) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326241) (lf 7305658338692754096160) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 1080958476085575724) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 983146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 101166210138120) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 7969786166841337839658) (lf 3490145) (lf 3490145))) (node (node (lf 3691307043) (lf 7896107283534492270646) (lf 3691307043) (lf 3691307043)) (node (lf 50032947060803) (lf 137999044263958) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 7231817308207136849932) (lf 16175177901) (lf 16175177901)) (lf 900814492534374444))) (node (node (node (lf 42334217707533) (lf 15301640203) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 8486466149786613104704) (lf 7583703057) (lf 7583703057)) (node (lf 120960776290500) (lf 1130522265537675312) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056413) (lf 972868784883023894) (lf 2056413) (lf 2056413))) (node (node (lf 5838725143) (lf 900805694495195164) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 117655797973078) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 87963077885960) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 909815091028377632) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 8855337969871575646252) (lf 4228112407) (lf 4228112407)) (node (lf 15369576645) (lf 137999044263944) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 909823886718533640) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 972885284000301124) (lf 3342703) (lf 3342703))) (node (node (lf 162730942431240) (lf 8412724203990356328502) (lf 162730942431240) (lf 162730942431240)) (node (lf 44535388921869) (lf 137999044345882) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235982) (lf 909828289194442764) (lf 131957436235982) (lf 131957436235982)) (lf 100064618561590)))) (node (node (node (node (lf 1335429) (lf 963875882433953856) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 12885426234) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1130512368859136032) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 7527046286976412385308) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 8265060189303468556360) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 1130534361507938372) (lf 135804653084887) (lf 135804653084887)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 10469720092) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 15033172058) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 882790193923571720) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 122058139484196) (lf 3408201) (lf 3408201))) (node (node (lf 123708011454623) (lf 8412724198492798189612) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044291) (lf 1130491476795719692) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128777) (lf 909835981346619400) (lf 16175128777) (lf 16175128777)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 112159515148364) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 123151745499194) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 138004682096676) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 7969885233938512265236) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 8855256896282189807644) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 117661435084876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 76967290437640) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 7305793443383040573466) (lf 3522841) (lf 3522841))) (node (node (lf 33537051025421) (lf 8412535047308448284716) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441441) (lf 91262015537160) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391835) (lf 7305703377987562766374) (lf 3391835) (lf 3391835))) (node (node (lf 6644129827) (lf 864791188308705334) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 1130491477332590612) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194667) (lf 693631310174011404) (lf 7584194667) (lf 7584194667)) (lf 85771235835932))) (node (node (node (lf 139273) (lf 9060679770) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 16107044922) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1130512369530224682) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 972865486348091414) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 7527136358968959959068) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 125358016593996) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 747678904554258440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457321) (lf 8191147090228696973344) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084564) (lf 7527136367765052981292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505183301) (lf 137999045009434) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 972868784883023880) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 882798990822244394) (lf 3424613) (lf 3424613))) (node (node (lf 127005875298467) (lf 8412634131997808754742) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 138000118136854) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 765688905285795852) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94567328858156))) (node (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607919) (lf 12885639232) (lf 132504104607919) (lf 132504104607919)) (node (lf 120960776175764) (lf 138001998348358) (lf 120960776175764) (lf 120960776175764)) (node (lf 140754267504860) (lf 909820588183601174) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1543675913) (lf 8265060165114212745244) (lf 1543675913) (lf 1543675913)) (node (lf 34638576148527) (lf 1008923972329013334) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 96760244649992) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 891803990382395428) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 8412634126500250615852) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 138000118136840) (lf 13758931077) (lf 13758931077)) (node (lf 13208400242012121219142) (lf 104465953177608) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 118759604551760) (lf 3391859) (lf 3391859))) (node (node (lf 90067113590792198824411146) (lf 1026920778652483638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 1130500273828397082) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407076245678) (lf 909804095912099852) (lf 131407076245678) (lf 131407076245678)) (lf 100064887128118)))) (node (node (node (node (lf 1335431) (lf 12886007872) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1008916274136809530) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 1130525562998865952) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7969714097152671875092) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 1458324) (lf 117661166649416) (lf 1458324) (lf 1458324)) (node (lf 999917878962176198) (lf 1130534361642156102) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326221) (lf 792718200034066458) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897477251082) (lf 123155772080156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 15435874394) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 999883785980035080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260747) (lf 108857020432420) (lf 3260747) (lf 3260747))) (node (node (lf 123708011454609) (lf 1008900882584829996) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466154191170060422) (lf 1130500272888872972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15436906696) (lf 1071965570347876360) (lf 15436906696) (lf 15436906696)) (lf 85771235328007))) (node (node (node (lf 10000375941) (lf 1008923973335646294) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 8053801018) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1130507971215212582) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 720660604922314774) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 900805692213379100) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 112157300310092) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 747674506507681800) (lf 15101272279) (lf 15101272279)) (node (lf 3277083) (lf 792721498568949792) (lf 3277083) (lf 3277083))) (node (node (lf 33537319477261) (lf 864785690750566444) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 1080989262411546724) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564941984) (lf 107756703219720) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178845) (lf 909828290939273254) (lf 3178845) (lf 3178845))) (node (node (lf 12013887651) (lf 12214288438) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095304) (lf 138001058529300) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194661) (lf 792710503452557324) (lf 7584194661) (lf 7584194661)) (lf 1080949681804935196))) (node (node (node (lf 221195) (lf 1035951068658057312) (lf 221195) (lf 221195)) (node (lf 7583703087) (lf 8855337980866691924032) (lf 7583703087) (lf 7583703087)) (node (lf 14564352197) (lf 1130525563669954602) (lf 14564352197) (lf 14564352197)) (node (lf 1007725) (lf 96760244764694) (lf 1007725) (lf 1007725))) (node (node (lf 1220755) (lf 8412580074508629049372) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 13691076684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 882786895388639240) (lf 6510321755) (lf 6510321755)) (node (lf 3326251) (lf 972878685319921696) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 138000521404464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426180) (lf 882798990016725000) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408231) (lf 7305793455477668479024) (lf 3408231) (lf 3408231))) (node (node (lf 1035927981531652230) (lf 8265105215404137693238) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263389532354) (lf 138001863180310) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929839) (lf 6272640659568023879692) (lf 62129856929839) (lf 62129856929839)) (lf 94567328989228))) (node (node (node (lf 112711552868493) (lf 1106026) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 8855446067257749012544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 138004682702958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 108863999754262) (lf 3162371) (lf 3162371))) (node (node (lf 5972877321) (lf 918820093944234012) (lf 5972877321) (lf 5972877321)) (node (lf 11732412989545260630046) (lf 1026938370838528086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034719) (lf 108856348950536) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375425) (lf 101166478606372) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 138001863180296) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 118759604551688) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 7969885260326791331908) (lf 3408249) (lf 3408249))) (node (node (lf 96218878664867) (lf 12214681654) (lf 96218878664867) (lf 96218878664867)) (node (lf 100344827939107644646129676) (lf 1130512368456482842) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657386792662171728) (lf 720657306387398676) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 12214919222))))) (node (node (node (node (node (lf 548871) (lf 125353654517818) (lf 548871) (lf 548871)) (node (lf 95668988559498) (lf 918839882200645690) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886822541) (lf 1130534358689366042) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952559) (lf 81369229344788) (lf 17248952559) (lf 17248952559))) (node (node (lf 7527046280383705464964) (lf 1106040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564863632) (lf 126456722931776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65427317907479) (lf 1130522266477199422) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 107757508788246) (lf 3252619) (lf 3252619))) (node (node (lf 1261056276323024916) (lf 963856089278496796) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015575691422) (lf 1080981566367072342) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 130849265860616) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178821) (lf 855780690384781348) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 8855401020266358947884) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 16844980232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781927) (lf 972881979022753800) (lf 16577781927) (lf 16577781927)) (node (lf 3539321) (lf 7969903275824812474438) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 963882479503720524) (lf 1597587) (lf 1597587)) (node (lf 129754184655018) (lf 112158239719482) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449731143) (lf 16845832228) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 747678907372978196) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 126457259802696) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 138003205521488) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7453232287984164061210) (lf 3293455) (lf 3293455))) (node (node (lf 86871821664394) (lf 1080949679992946716) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231119024) (lf 983130) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944727638820388896) (lf 101165807435784) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490125) (lf 6494019617145101828134) (lf 3490125) (lf 3490125))) (node (node (lf 1008911880453062800) (lf 125355869110316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 1130514566540247052) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 122052099571720) (lf 61030076801099) (lf 61030076801099)) (lf 819740903416971292))) (node (node (node (lf 73735) (lf 117656804851798) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 125352379449402) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 1130522264866586662) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 999883785980035094) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 1026906483658801180) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 8486511192379956658252) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52233044189267) (lf 909804095508938760) (lf 52233044189267) (lf 52233044189267)) (node (lf 3522845) (lf 6272640670563140157472) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736230924) (lf 1026915279751823404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 15435907174) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 130849265975304) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 7969885243834116915238) (lf 3408225) (lf 3408225))) (node (node (lf 6778363941) (lf 8412580088802280210486) (lf 6778363941) (lf 6778363941)) (node (lf 118760746303684) (lf 137998642053140) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315497005) (lf 6493947545257412608012) (lf 7315497005) (lf 7315497005)) (lf 10470121500))) (node (node (node (lf 1400971) (lf 125353654567012) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 963875879414054976) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832836757) (lf 1130512369932877872) (lf 14832836757) (lf 14832836757)) (node (lf 14020074998952721350716) (lf 792724797103849494) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 3691175955) (lf 7527172387765978988572) (lf 3691175955) (lf 3691175955)) (node (lf 4362575917) (lf 1026938369496268886) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 999880487445102600) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 7969876233336327274528) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 7527172396562072010796) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 81372115009544) (lf 15369543875) (lf 15369543875)) (node (lf 15369789637) (lf 855780690384781320) (lf 15369789637) (lf 15369789637)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387))) (node (node (lf 3288637449) (lf 1026920777310224438) (lf 3288637449) (lf 3288637449)) (node (lf 113263322349706) (lf 138003608223766) (lf 113263322349706) (lf 113263322349706)) (node (lf 13503521126143398363182) (lf 792710505600253964) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 100064886734902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1026926274868150330) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 1130500274231050272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153054011731837104) (lf 7010456383720266088468) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187979) (lf 774704901707366428) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 12885884992) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 138001863278660) (lf 122610110882003) (lf 122610110882003)) (node (lf 3350935) (lf 122052099571734) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 85769021243420) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 1035951066443415642) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123160269275294) (lf 765696601867108360) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 108863999754276) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919820304) (lf 94565114265644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118211393167559) (lf 1130484879725854732) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 972885277557686280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391869) (lf 8781650096957661364312) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 112159515033676) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1026938369496236090) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 138002265882660) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 7896026204447548293148) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 8265105227498765598796) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 1071978764957499486) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477275) (lf 131951865233436) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 1035951066711900256) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 87966299193352) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359063) (lf 765703201487142950) (lf 3359063) (lf 3359063))) (node (node (lf 3422855203) (lf 1080958476622889004) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964745) (lf 81372115025940) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609002) (lf 1071978764487606280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 918820095219302428))) (node (node (node (lf 1368199) (lf 125353654517850) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 131948912394298) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 138001058709546) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 891800691847462934) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 85769960505372) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 1026932872340865100) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 693635708220506120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7969741125347505913888) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 94566053527596) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 16107110512) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 882796790993436680) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 101166478917674) (lf 3514795) (lf 3514795))) (node (node (lf 3691372583) (lf 8265042165009354391606) (lf 3691372583) (lf 3691372583)) (node (lf 58829040083011) (lf 137999446966294) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906676941) (lf 7010483400919983849484) (lf 15906676941) (lf 15906676941)) (lf 918828891043889196))) (node (node (node (lf 42334217674757) (lf 15301959780) (lf 42334217674757) (lf 42334217674757)) (node (lf 91882494649641645491191824) (lf 8855401031261475225664) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 120960776290452) (lf 1130525564072607792) (lf 120960776290452) (lf 120960776290452)) (node (lf 2105581) (lf 999890383049900054) (lf 2105581) (lf 2105581))) (node (node (lf 5838921751) (lf 109961632350236) (lf 5838921751) (lf 5838921751)) (node (lf 35738356244535) (lf 14362034262) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 2416099336) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 972865486348484640) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 109962706092076) (lf 6375596055) (lf 6375596055)) (node (lf 13490495621) (lf 137999446966280) (lf 13490495621) (lf 13490495621)) (node (lf 61029808365639) (lf 96762392346632) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457393) (lf 108863999836230) (lf 3457393) (lf 3457393))) (node (node (lf 1400875) (lf 8486511180285328752694) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1130494776270176282) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 101164465651724) (lf 131957436235950) (lf 131957436235950)) (lf 100064886997046)))) (node (node (node (node (lf 1597573) (lf 1026926274868150279) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 918844280247222330) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465227) (lf 1130514567882424352) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 7010483405318030360596) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 7895981168451274506268) (lf 1695889) (lf 1695889)) (node (lf 12416606357) (lf 918844282260521032) (lf 12416606357) (lf 12416606357)) (node (lf 135804250415303) (lf 1130514570432561222) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 7010483408616565243930) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 125352379449434) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690051153) (lf 891797393312530440) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457353) (lf 130854232637476) (lf 3457353) (lf 3457353))) (node (node (lf 106113677893777) (lf 8486511174787770613804) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023109831) (lf 137998104821772) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112393) (lf 108857020432392) (lf 16175112393) (lf 16175112393)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 126450683035706) (lf 7449485359) (lf 7449485359)) (node (lf 1071978770998051014) (lf 1130496976098770982) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 8191246162823429537812) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 819740902141902876) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1008918473160212556) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 693631310173929480) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 909811792493494298) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 819749697295401004) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 131956428636256) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942040) (lf 93461307228168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440987) (lf 792724799251415078) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 100061598400566) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1130494775867523092) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 720652908340887564) (lf 7315742821) (lf 7315742821)) (lf 1008892087766876188))) (node (node (node (lf 598025) (lf 9329115226) (lf 598025) (lf 598025)) (node (lf 16040583343) (lf 983098) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1130514568553513002) (lf 1728659) (lf 1728659)) (node (lf 1007723) (lf 999887084514967574) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 7896071240443822080028) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 792714901499052040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522857) (lf 882806692772347936) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489084556) (lf 7896071249239915102252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150469) (lf 137999447662624) (lf 55530505150469) (lf 55530505150469)) (node (lf 1035953273856082082) (lf 999890383049900040) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457381) (lf 891806190077001770) (lf 3457381) (lf 3457381))) (node (node (lf 819750800901554310) (lf 918834387595395126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 138000520839190) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 792710503452672012) (lf 1957999) (lf 1957999)) (lf 1008900883591462956))) (node (node (node (lf 81000834017446539126980612) (lf 131950455947370) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 8412724209487914467392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 138002266783818) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 96762392346646) (lf 17248952545) (lf 17248952545))) (node (node (lf 5972877333) (lf 8412634117704157593628) (lf 5972877333) (lf 5972877333)) (node (lf 96111964126363120197550110) (lf 123159664394326) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 12348211208) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 91264834125860) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 918828889097732140) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 138000520839176) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 107764488110088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473779) (lf 130854232637520) (lf 3473779) (lf 3473779))) (node (node (lf 90068884478223274941366282) (lf 125356540198966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 138001058578458) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7969903243938975268876) (lf 1974385) (lf 1974385)) (lf 1080963975187660854)))) (node (node (node (node (lf 1597575) (lf 963880280480464968) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 1035937872303685690) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1130534359092019232) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 8191075026037589147668) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 8486276978811053899804) (lf 1302663) (lf 1302663)) (node (lf 1507476) (lf 13422510152) (lf 1507476) (lf 1507476)) (node (lf 1108007568621101266) (lf 138002265931850) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162383) (lf 101165404815386) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1026906485001322524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 131948912394330) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555735073) (lf 87963346403336) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375437) (lf 972886377069330468) (lf 3375437) (lf 3375437))) (node (node (lf 864779649745649808) (lf 123156845821996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466157489772093574) (lf 138001058463756) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16108011720) (lf 111056043720712) (lf 16108011720) (lf 16108011720)) (lf 117656804573195))) (node (node (node (lf 13221601413) (lf 1008923970718318603) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 737338) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 1130511269750145062) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 84664811470870) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 918820090991296540) (lf 5436088337) (lf 5436088337)) (node (lf 855785096552530086) (lf 1080976068271882316) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384969) (lf 765688905285599240) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 101165807468576) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521677) (lf 918828887084318764) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 125352379498596) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564909216) (lf 108856349065224) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162463) (lf 1071957877524906022) (lf 3162463) (lf 3162463))) (node (node (lf 15235113123) (lf 7379562420672666271798) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 1130507970007253012) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194637) (lf 101164465176588) (lf 7584194637) (lf 7584194637)) (lf 85771236081692))) (node (node (node (lf 352267) (lf 1080987064931844192) (lf 352267) (lf 352267)) (node (lf 4362477613) (lf 109964048269376) (lf 4362477613) (lf 4362477613)) (node (lf 14564352149) (lf 1130534359763107882) (lf 14564352149) (lf 14564352149)) (node (lf 1007677) (lf 12348325910) (lf 1007677) (lf 1007677))) (node (node (lf 10537312389) (lf 8486367050803601473564) (lf 10537312389) (lf 10537312389)) (node (lf 94905178115550791936065562) (lf 1080976068808933452) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 891794094777597960) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 999900283084193824) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 8486367059599694495788) (lf 2214846491) (lf 2214846491)) (node (lf 13490495683) (lf 138001460928574) (lf 13490495683) (lf 13490495683)) (node (lf 13134604257418382426148) (lf 891806189405683720) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457383) (lf 882802289357127728) (lf 3457383) (lf 3457383))) (node (node (lf 8486322024707295297670) (lf 8412679167994082541622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 138001997414422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 7453232280287582666764) (lf 61030076833871) (lf 61030076833871)) (lf 1080958477897957420))) (node (node (node (lf 112711552835717) (lf 868363) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 123158187999296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 1130511271360757822) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 118759604551702) (lf 3187075) (lf 3187075))) (node (node (lf 2214764553) (lf 112160655638556) (lf 2214764553) (lf 2214764553)) (node (lf 105565935550638) (lf 125358687682646) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909938767) (lf 111055640641544) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408193) (lf 855777391849848868) (lf 3408193) (lf 3408193))) (node (node (lf 999903581619609754) (lf 963864884297777196) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 56630687899719) (lf 138001997414408) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 122058139484168) (lf 16577847527) (lf 16577847527)) (node (lf 3424633) (lf 8191246189211708604484) (lf 3424633) (lf 3424633))) (node (node (lf 783720904639398026) (lf 1080963974181027894) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 1130514567479771162) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792662171696) (lf 81366276554772) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 12214951990))))) (node (node (node (node (node (lf 286739) (lf 9329000506) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 963875879145439290) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 137999446999072) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194289) (lf 972858889278242836) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046286980976582794) (lf 983051) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1130525565012131902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 108857020432406) (lf 3260675) (lf 3260675))) (node (node (lf 1261056275651919880) (lf 963856090218020892) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (node (lf 123160269340878) (lf 720660604922314760) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195205) (lf 891809487940616228) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 963864886311043116) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 138003205521416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 972886377069412422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 112159514902604) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 13690830906) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 138001460477988) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 792714903646765076) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 819740897981153308) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1080973869248757832) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 138003608223824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 6494019610548032061466) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 85769960898588) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 8855464099248444571744) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025212121) (lf 882793492458504200) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 1035922479409578028) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 137998105182220) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 130849266335752) (lf 61030076801067) (lf 61030076801067)) (lf 85770967138332))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 15301640250) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1130525563401519142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577650871) (lf 87963346403350) (lf 16577650871) (lf 16577650871))) (node (node (lf 96767761850508) (lf 1035913683047759900) (lf 96767761850508) (lf 96767761850508)) (node (lf 12953526455) (lf 1008918473831350348) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189211) (lf 76971182751752) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178785) (lf 6494001599448057430048) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 1035922479140782124) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 15436021862) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 765703198936973320) (lf 6778806339) (lf 6778806339)) (node (lf 3440993) (lf 972868784883367974) (lf 3440993) (lf 3440993))) (node (node (lf 6778298373) (lf 8855301946572114755638) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 1130525562193559572) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 828747003226963980) (lf 16175177957) (lf 16175177957)) (lf 94567328596012))) (node (node (node (lf 1663115) (lf 1080989263955099748) (lf 1663115) (lf 1663115)) (node (lf 4362477585) (lf 8265105220901695832128) (lf 4362477585) (lf 4362477585)) (node (lf 14564237461) (lf 1130514568956166192) (lf 14564237461) (lf 14564237461)) (node (lf 2105595) (lf 101166210138134) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 900805693421453340) (lf 5838659603) (lf 5838659603)) (node (lf 4362575901) (lf 117654858448982) (lf 4362575901) (lf 4362575901)) (node (lf 12839366271999406604316) (lf 1071938082556772360) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3408183) (lf 891800692518862880) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 8412616112101741101100) (lf 4228112411) (lf 4228112411)) (node (lf 13758963909) (lf 137998641561608) (lf 13758963909) (lf 13758963909)) (node (lf 15906676933) (lf 882802288551657480) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 909834889216999492) (lf 3285391) (lf 3285391))) (node (node (lf 162730942447652) (lf 100063611928630) (lf 162730942447652) (lf 162730942447652)) (node (lf 1679437) (lf 138004682096662) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7969786150348663422988) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918834388870463542)))) (node (node (node (node (lf 1106053) (lf 1138746) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 105560230330426) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854107422429315212) (lf 138001058627616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 7305604288900155785236) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 7084324429206577840156) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 7896125307828606435400) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 1130522266879852612) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 999917870841004054) (lf 3482023) (lf 3482023))) (node (node (lf 32437539397651) (lf 1080949679992815644) (lf 32437539397651) (lf 32437539397651)) (node (lf 1441187619047702560) (lf 123152416637018) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926440472734) (lf 792718200033984520) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260743) (lf 111063023042596) (lf 3260743) (lf 3260743))) (node (node (lf 106113677910173) (lf 94566053789740) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486189767) (lf 137998104707084) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175128805) (lf 999906875724562440) (lf 16175128805) (lf 16175128805)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1080976069815566412) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 117655797940282) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 16844980260) (lf 14966972615) (lf 14966972615)) (node (lf 1126035161941164210) (lf 7305793440084505690132) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731789) (lf 8264961085922410414108) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 8412679180088710447180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401673) (lf 1130534363252768862) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 765696604417376282) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521691) (lf 10469965852) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 972865486348091400) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424599) (lf 8781415882289246978086) (lf 3424599) (lf 3424599))) (node (node (lf 2886000675) (lf 131952938975276) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 137998641578004) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288167125515646877738) (lf 7010429357724455305228) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 963856091224653852))) (node (node (node (lf 1630343) (lf 9329000538) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 8053932090) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1130507971483648042) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583256) (lf 909815090625380374) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 10469457948) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 8855464088253328293964) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 720657306387382280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 8191102054232423186464) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682645) (lf 11543199788) (lf 121506840682645) (lf 121506840682645)) (node (lf 55530236715075) (lf 16845283336) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 891803990382395400) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 7453340383171314171946) (lf 3375461) (lf 3375461))) (node (node (lf 6912663591) (lf 109963377180726) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 16844619798) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 7231844329804901122060) (lf 15906676909) (lf 15906676909)) (lf 963864887317676076))) (node (node (node (lf 42334217805837) (lf 126452897874022) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 118761350267028) (lf 1130534360165761072) (lf 118761350267028) (lf 118761350267028)) (node (lf 2105565) (lf 792726996127137814) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 7896125283639350624284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 8412724221582542372950) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 91262015422472) (lf 1810637) (lf 1810637)) (node (lf 3440955) (lf 765703198936973348) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 918828888023990316) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 16844619784) (lf 125907571875973) (lf 125907571875973)) (node (lf 65428391780423) (lf 972874282441244680) (lf 65428391780423) (lf 65428391780423)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023))) (node (node (lf 58827831877675) (lf 8855446061760190873654) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688525) (lf 765696606900404250) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957436039342) (lf 7453340366678639755276) (lf 131957436039342) (lf 131957436039342)) (lf 1008906381149601846)))) (node (node (node (node (lf 1138823) (lf 1026926274868150283) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 963880277192015930) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 137999447359520) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 7305631310497920057364) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 774704903854850076) (lf 1302667) (lf 1302667)) (node (lf 1507506) (lf 112163608428616) (lf 1507506) (lf 1507506)) (node (lf 122609976631495) (lf 138001997496390) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 7231844337501482516506) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 1008892085552283676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 15301640282) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 84667764260872) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490121) (lf 891820483057057828) (lf 3490121) (lf 3490121))) (node (node (lf 123705863938193) (lf 1008900881645305900) (lf 123705863938193) (lf 123705863938193)) (node (lf 7896134315035445444742) (lf 1130494775330652172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131956832239816) (lf 972886377069330440) (lf 131956832239816) (lf 131956832239816)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 7114276922) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 1130500274633703462) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 972858889278717972) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1026932871938129996) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 720652908340805640) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 747685501624156192) (lf 3195163) (lf 3195163))) (node (node (lf 33537319477269) (lf 819749698234925100) (lf 33537319477269) (lf 33537319477269)) (node (lf 6644359235) (lf 15033368672) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976714764448) (lf 96760244764680) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473755) (lf 7969786164642314584102) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 100062672142390) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 1130496974890811412) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315742797) (lf 76968230043660) (lf 7315742797) (lf 7315742797)) (lf 1026906486276390940))) (node (node (node (lf 1138699) (lf 1106010) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 7896107289032050409536) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 138000118448170) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 91262015537174) (lf 1007707) (lf 1007707))) (node (node (lf 10537312403) (lf 864776896402423836) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 1080976068272013388) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 101165002031112) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195179) (lf 891813892027105312) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 864785692495446060) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953832472922519257092) (lf 137999850315814) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 792726996127137800) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 855785096081817648) (lf 3506533) (lf 3506533))) (node (node (lf 1035923583015338118) (lf 112162400469046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 16845832214) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 855760899175383052) (lf 62129856929895) (lf 62129856929895)) (lf 1026915282100977708))) (node (node (node (lf 81000834017453136398098442) (lf 131950724382826) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030833297) (lf 8486511185782886891584) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 16845832272) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952513) (lf 972874282441244694) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214780937) (lf 918820093004709916) (lf 2214780937) (lf 2214780937)) (node (lf 11732417495893935505438) (lf 8486529212276024311894) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 104457765568520) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 972868784883023908) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 8855355984270085161004) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 16845832200) (lf 15369543813) (lf 15369543813)) (node (lf 16040911075) (lf 108863999754248) (lf 16040911075) (lf 16040911075)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619))) (node (node (lf 90068884532267570048622602) (lf 126456051843126) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939109294114947140) (lf 1130507970409906202) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 8781650055176219508748) (lf 62129856946257) (lf 62129856946257)) (lf 1080963975456096310)))) (node (node (node (node (lf 1335435) (lf 1008916276754251848) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 109958276907066) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 137999849668644) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 891794094777729044) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 774704904928591900) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 1130522267282505802) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 125354795368476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695649) (lf 8053932122) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332287299617) (lf 747685501624123400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391821) (lf 118753162035236) (lf 3391821) (lf 3391821))) (node (node (lf 1008894837821505680) (lf 1026915280154820652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466157489704943750) (lf 1130507969470382092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16107995336) (lf 972888576092618760) (lf 16107995336) (lf 16107995336)) (lf 123154362793995))) (node (node (node (lf 13221666949) (lf 1026938371845161046) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1080987063388209210) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1130512369261789222) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 765696601867108374) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 963856087936090140) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287311026) (lf 112158239834188) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123709622509769) (lf 792710503452475400) (lf 123709622509769) (lf 123709622509769)) (node (lf 3391773) (lf 891800691847495712) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 963864884029112364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 15301689444) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214430691488) (lf 111055640756232) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3277151) (lf 7305793449980110340134) (lf 3277151) (lf 3277151))) (node (node (lf 1017911383730471075) (lf 7896071254737473241142) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13490512069) (lf 1130511268542185492) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 693631310845132812) (lf 7584194605) (lf 7584194605)) (lf 10469212167))) (node (node (node (lf 614411) (lf 123154362990688) (lf 614411) (lf 614411)) (node (lf 3288702993) (lf 8265060184905422045248) (lf 3288702993) (lf 3288702993)) (node (lf 14832787605) (lf 138001058758704) (lf 14832787605) (lf 14832787605)) (node (lf 893021) (lf 5369004054) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 864776897476165660) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 131955086458956) (lf 4362575931) (lf 4362575931)) (node (lf 6241869853) (lf 909808493555515400) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 8855301941074556616748) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 138002266234954) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076771388835266596) (lf 93463857414152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359083) (lf 891809488611885104) (lf 3359083) (lf 3359083))) (node (node (lf 3288653861) (lf 8486466144289054965814) (lf 3288653861) (lf 3288653861)) (node (lf 927853687049044106) (lf 138002265882646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 7453250294686092181516) (lf 61030076833839) (lf 61030076833839)) (lf 94567060668460))) (node (node (node (lf 112711552966797) (lf 1138794) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 8486529200181396406336) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470487) (lf 1130512370872401982) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 122058139484182) (lf 3195139) (lf 3195139))) (node (node (lf 5972959253) (lf 963856088204754972) (lf 5972959253) (lf 5972959253)) (node (lf 105565935550622) (lf 126458199326806) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756454942) (lf 5368889352) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440961) (lf 909820588183601188) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 8265105209906579554348) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 138002265882632) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911047) (lf 882809985133166600) (lf 16040911047) (lf 16040911047)) (node (lf 3449251) (lf 909834882237677636) (lf 3449251) (lf 3449251))) (node (node (lf 783720904639398026) (lf 131953610063926) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 137999044706330) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792527724592) (lf 747678904554274836) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 112159514787898))))) (node (node (node (node (node (lf 548883) (lf 131950724382778) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 105559156588602) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130494776672829472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177905) (lf 999880487445118996) (lf 16175177905) (lf 16175177905))) (node (node (lf 7527046286980775231620) (lf 1138808) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 1080969471739166784) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1130534361105285182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 972886377069330454) (lf 3285391) (lf 3285391))) (node (node (lf 1261056276323024904) (lf 117658213859356) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356260913) (lf 14362280022) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008928926440472734) (lf 84664811470856) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162439) (lf 909823886718533668) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 117659287601196) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497987) (lf 138003608223752) (lf 118210990497987) (lf 118210990497987)) (node (lf 127008828350631) (lf 909834881834975240) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 999907975236288582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 1026932874555457612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983303820) (lf 117653784674362) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893198023) (lf 138001863180324) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 7084369465202851627036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 13422641224) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 138004682096720) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 10469851164) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231053472) (lf 1026943868396666976) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025212065) (lf 891800691847462920) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211601) (lf 7010528451209908797478) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 94566053920812) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1130525561656688652) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 999917870841004040) (lf 61030076604459) (lf 61030076604459)) (lf 85771235573788))) (node (node (node (lf 319495) (lf 14362001419) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 126450951569466) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 1130534359494672422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 135805122822326) (lf 101165807435798) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1204243) (lf 85769020981276) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1008918474770874444) (lf 12886417590) (lf 12886417590)) (node (lf 51133398212635) (lf 972854491231649800) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211553) (lf 828753601639006240) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 94565114003500) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 16107044970) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 792724797103849480) (lf 7181492323) (lf 7181492323)) (node (lf 3473761) (lf 8191327237512327004198) (lf 3473761) (lf 3473761))) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1130534358286712852) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177933) (lf 7010456379322219577356) (lf 16175177933) (lf 16175177933)) (lf 864785695783780396))) (node (node (node (lf 1155085) (lf 1080989264223535204) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 8412679173491640680512) (lf 7583834161) (lf 7583834161)) (node (lf 14832672917) (lf 138000521101360) (lf 14832672917) (lf 14832672917)) (node (lf 2056429) (lf 91264834125846) (lf 2056429) (lf 2056429))) (node (node (lf 3691241495) (lf 8265042150715703230492) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 1080981565830021206) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 84664140349448) (lf 1843421) (lf 1843421)) (node (lf 3522871) (lf 7969885240535582031904) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 900814490588217388) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 16844505096) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 891809487940616200) (lf 129757741859012) (lf 129757741859012)) (node (lf 3309935) (lf 107764488208452) (lf 3309935) (lf 3309935))) (node (node (lf 162730942447624) (lf 12214550582) (lf 162730942447624) (lf 162730942447624)) (node (lf 44535388921925) (lf 1130491477735243802) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 882806691430170636) (lf 132507192058031) (lf 132507192058031)) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 900825487650652224) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 1080969471201902650) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097415308) (lf 1130507970812559392) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 693635711844433940) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 7379472334386467536924) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 918844281186779208) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 1130525565414785092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 85769960767516) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441187618913386528) (lf 123153356161114) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122609909481630) (lf 855768595756695560) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342663) (lf 12348686372) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954589) (lf 11543461932) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 1130488178260787212) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023753) (lf 1071964470836232200) (lf 15504023753) (lf 15504023753)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 1080976070084001868) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 14362001466) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 138003608223780) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 891794095449096212) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 8412535038512355262492) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 963882478497087564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 666609712007053320) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 8191210137324945391642) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 819749694074175532) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 123153356243040) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961569) (lf 999887084514967560) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359067) (lf 828759099599880230) (lf 3359067) (lf 3359067))) (node (node (lf 3422904355) (lf 11543707692) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 1130488178797658132) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 666609716033650700) (lf 1941613) (lf 1941613)) (lf 85770967400476))) (node (node (node (lf 73733) (lf 131950724382810) (lf 73733) (lf 73733)) (node (lf 12819226791) (lf 868410) (lf 12819226791) (lf 12819226791)) (node (lf 1761491) (lf 1130511270018580522) (lf 1761491) (lf 1761491)) (node (lf 206716307144792) (lf 87966299193366) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403094675) (lf 7379562406379015110684) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 1026932873280389196) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961290) (lf 81366276538376) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309863) (lf 6494019613846566944800) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 7379562415175108132908) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150531) (lf 16845283350) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 91264834125832) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 8781505956480817807402) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120685952352403462) (lf 8265060179407863906358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 137999849668630) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 7453205258689818394636) (lf 15906480301) (lf 15906480301)) (lf 94564040146951))) (node (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 1008911876090445888) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960373522580) (lf 138001461477438) (lf 120960373522580) (lf 120960373522580)) (node (lf 1941725) (lf 101166478606358) (lf 1941725) (lf 1941725))) (node (node (lf 2214780949) (lf 918820091930968092) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211743) (lf 1008923971389489238) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810589) (lf 93461307113480) (lf 1810589) (lf 1810589)) (node (lf 3506491) (lf 101166210138148) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 8265060173910305767468) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 137999849668616) (lf 15369609413) (lf 15369609413)) (node (lf 61029808136231) (lf 999895880608120840) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 111063023091786) (lf 3359091) (lf 3359091))) (node (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 1130496975293464602) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080995317645164718) (lf 7969885229540465754124) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026920779927552054)))) (node (node (node (node (lf 1204359) (lf 1026926277485690944) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 109957203165242) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 1130522264463933472) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 720657309608706068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433739) (lf 8264916049926136627228) (lf 1433739) (lf 1433739)) (node (lf 12349489300) (lf 8265105225299742343240) (lf 12349489300) (lf 12349489300)) (node (lf 9076798002144061571270) (lf 1130525565549002822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 765696601867190298) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 1008892086491807772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 126451891093594) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 972862187813158920) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 107757508788260) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454621) (lf 8855446056262632734764) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 1130496974353940492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16108011748) (lf 999907975236206600) (lf 16108011748) (lf 16108011748)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 117656804606038) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 131948912263226) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 138001058676774) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 1071938082557263892) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 864776894657544220) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 1035940071327088716) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901705) (lf 76968229961736) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 765699900402073632) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521685) (lf 100067101294636) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191840) (lf 12348325896) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490139) (lf 891813892429758502) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 100063611666486) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 1130500273425743892) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742765) (lf 765688905285681164) (lf 7315742765) (lf 7315742765)) (lf 85771235967004))) (node (node (node (lf 106507) (lf 1138778) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 8265042170506912530496) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 1130522265135022122) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 93461307228182) (lf 1007675) (lf 1007675))) (node (node (lf 10537312403) (lf 8265006121918684200988) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 112158239965260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 855765297221763080) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 101165807829024) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489035404) (lf 8265006130714777223212) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681079912863791333380) (lf 138000118751274) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 855777391849848840) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539301) (lf 7305766433879904206896) (lf 3539301) (lf 3539301))) (node (node (lf 1035927981061849222) (lf 963870381855916086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 138001460477974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 972854491231846412) (lf 62129856929871) (lf 62129856929871)) (lf 94567060553772))) (node (node (node (lf 112710479126669) (lf 9329115242) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 1008911876761583680) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 138003608961118) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 999895880608120854) (lf 17248821441) (lf 17248821441))) (node (node (lf 5972959255) (lf 8855355975473992138780) (lf 5972959255) (lf 5972959255)) (node (lf 11732417495893667069982) (lf 1026938369899003990) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034767) (lf 107756703105032) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 792726996127137828) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 918828890037256236) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 138001460477960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007367) (lf 12348686344) (lf 15504007367) (lf 15504007367)) (node (lf 3375481) (lf 891820483728162884) (lf 3375481) (lf 3375481))) (node (node (lf 90068884532267569981440010) (lf 100063612059702) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 1130511268944838682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856716849) (lf 693635708220522516) (lf 62129856716849) (lf 62129856716849)) (lf 100064618807350)))) (node (node (node (node (lf 1597579) (lf 109960223457352) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 13422362682) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 138000118136868) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 81369229459476) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 8855211860285916020764) (lf 1695879) (lf 1695879)) (node (lf 34638307680295) (lf 1026930673317609544) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101254) (lf 1130525565817438282) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 86871888846986) (lf 1035913683316555804) (lf 86871888846986) (lf 86871888846986)) (node (lf 141300197630113) (lf 868442) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517712) (lf 765699900402040840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440973) (lf 999917870841004068) (lf 3440973) (lf 3440973))) (node (node (lf 1008911880453079196) (lf 8855464070661142249516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 1130511268005314572) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 999910174259494920) (lf 61030211084363) (lf 61030211084363)) (lf 126452897726475))) (node (node (node (lf 107762072780933) (lf 117656804737110) (lf 107762072780933) (lf 107762072780933)) (node (lf 7449600047) (lf 123153356161082) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 1130514568285077542) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 101165404733462) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 85767947239452) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277862) (lf 13690945612) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272265) (lf 882782497342062600) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 972865486348124192) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280076) (lf 94564040261676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 131956697071716) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 5369004040) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 882796791798988838) (lf 3318163) (lf 3318163))) (node (node (lf 6778298403) (lf 864791190053584950) (lf 6778298403) (lf 6778298403)) (node (lf 14564270279) (lf 1130512368053829652) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 6125012663782550487052) (lf 7315693645) (lf 7315693645)) (lf 10470088732))) (node (node (node (lf 1155211) (lf 15033491552) (lf 1155211) (lf 1155211)) (node (lf 7583703085) (lf 8412634137495366893632) (lf 7583703085) (lf 7583703085)) (node (lf 14161584277) (lf 1130507971886301232) (lf 14161584277) (lf 14161584277)) (node (lf 892989) (lf 118753161674774) (lf 892989) (lf 892989))) (node (node (lf 1286293) (lf 8855301932278463594524) (lf 1286293) (lf 1286293)) (node (lf 4094124077) (lf 13691191372) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 81369229328392) (lf 6510321741) (lf 6510321741)) (node (lf 3522861) (lf 7453367399271520305184) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 864785694508711980) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 137998104625160) (lf 13758931139) (lf 13758931139)) (node (lf 13134604257418382180388) (lf 972870983906312200) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391851) (lf 7969885249331675054128) (lf 3391851) (lf 3391851))) (node (node (lf 2617548809) (lf 8855401025763917086774) (lf 2617548809) (lf 2617548809)) (node (lf 113263389532298) (lf 16844980246) (lf 113263389532298) (lf 113263389532298)) (node (lf 110620845065368920025317422) (lf 7969759128750899150860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567329103916))) (node (node (node (lf 6346382602072256233604) (lf 131950456012912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8855301943827497320592) (lf 8855464081656258527296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65427317907527) (lf 1130514569895690302) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 999903577189629974) (lf 3219847) (lf 3219847))) (node (node (lf 5972860937) (lf 8265105201110486532124) (lf 5972860937) (lf 5972860937)) (node (lf 105565935485086) (lf 117655798104150) (lf 105565935485086) (lf 105565935485086)) (node (lf 12913148743045081579550) (lf 118753161560072) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522881) (lf 972870983906312228) (lf 3522881) (lf 3522881))) (node (node (lf 2214846493) (lf 8412679162496524402732) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 7852392456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 891817184522125320) (lf 16040911015) (lf 16040911015)) (node (lf 3473785) (lf 972885277557784644) (lf 3473785) (lf 3473785))) (node (node (lf 95669055742090) (lf 12214796342) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871693) (lf 1130522264061280282) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194349) (lf 101165002047508) (lf 16175194349) (lf 16175194349)) (lf 9328869434))))))
set_option maxRecDepth 524288 in
private def p31425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c044504981120e0434f90478eea1c2a822c047009230f2821c4290a1d410633286250c320afc19482faa07f0cc42408384a07b00841014c5d853a317417d503ba01e302a62ec31318b940e620f84230dc331947e88c628cff3f4464b40038006408480a867b0cfe1b846255031883231525cdc0c7019a1b345f746e18dc219ec001867f204240c45cd426b84d60222818c2092057199c332860b18ea17dc4d646e18cf6000c62e867fa0424054127804b0cd20ad43e8830303a60254051815902f205d401281a502a60f8c370867f18162fc45cc8c21189231ac63281290996082c44a467f808a40ac818867f040e08245c95031808a40c4615502b8cd2054c5cb8c1f17de30246298c59042204a426588948dc3025480a902b17a11a2635487750d3d09ae351826b0d121b8281bd035180205ac5e4503582c6059c5f1502f8b4e2f72808c05900b62fba63ccbf102c62f4a5bac05f0296401a001c003049e012c3128c7903a51f3e24080ec8007199c127805f2052088c33d8011004200943668b75011e028c0ac817902e2020c03f83e307ca04943e780210d9a0694333824f2052088c02d8239205e0114001903117e231ac63280cd084a132c2d383d52022045a819c7650d7140c60f1820716fa19fe11c805b083e169c4c581f30daa19fc34e808901722f9c2658c18800730845f48c05185e30ac06680b900052dd61278303056a308c62e81e316e940be333824f2052088c815902d86060ad45ea502b80421b3401280a302f20f8c5e98bcd17922f745f182070b4e132c4c547cf8f9e2f4263cc2b50529309e6138b6d074a30a23e7cc0918922fbc62c8c53017208cc02c80cd0007109426580028cf7199c3e7867b00be406c1278c79044640a60d9820298f3406c8128c78a04f15a41c250258622408e15a82faa03730c462381df1711403e0a3900a8cf719ec04a900e8cf71f3c333867b044d403e3e79021048a406c17f467b97521f3c8109019183602b4807824500ae08141018c310042009401886cd180604a403786930cf61acc81182ff014605e41f18cad17ca328406684cb022d408e3e7901b2043199c114501f83c2311a7dbc3e51fa20ff464c8c91194e012420a832d07421c6465684290a16143c28884731f6d40763c287068e331054024816701121a6c34f867b0d061c94385844109ea0dfa343c7870d39000e08b86b50d7219fc343869d0e32022400183d0a03305c4122831705fd1f3e3e78c78a0231ae43b28718a01b022480686c4a017018408f5009a01204a402f8ba8a003189430c804b057e40023e8c17106260bfa366c1751ff51aae35587650d991f3e808900b058a1f3c80a8c5b05fe023c13c87d0a0231f3c80a8c5b048a1f42805c7cf202a316c17d83110fa331b41038c308f9f1f3c8058c79058a1f44181500b8f9e1f4417f47cfa0321f3a3e8c24f048a311c63681dd18611f3e3e887cf2022405462d86230c32023c0bc817502e232b45f28c03019a402c6508fd119321284240897aa033188c30c817902ea32b45f28c03099632847e890191931406e1888c78a03312842408986a02b018c80a4fc380ca3f0a367c6890d9d1d7e3c6875ea02f1b3c04486890d45405612581fea0234044601816317c9404e18982faa023403c60d815900c2047c0a28bc717ca03c45c4500f82ba2f92806c7850d35402e6018c1b2012401402c84cb131624fc0f781170d6a19fc34e80890176329a804c125024e04a45e38ba9200f00e403f500588421074801cc991fa23282800c09b013a0c0a7ffc1e318613ff6047876b81220c0a346c68d0ed53fee03081229ff310b428742fd8c4618641cb8399085a126a17dc2fd01420bea7fbc2530be23fd605182fe9fe70d94373c4ed08d11a4634886e69fe306d40db862c9fdf13840c185208df31be41864fed822204f27f0cfe10dd13fae14482969fd3113c2778fe781be11aa7f2c30d055e1be4371c7970dc51abe07582ae8d1f1a3c3574fe380a612b467f47378e6e1d2c377472f8f2e1cba7f0c7970eed3f7e0cb853c8e571e5c3954fdd84ee09c40534fdb8c7e12a4075848483f7092c0fd4fd9849207f27ebc4ed0b960dbc2024fd586aa002c38187850cf13f4e324851f0e8b1dec3be874487b70cfc1ed4fd180ca109c19f83e29f9f19cc2ce4fcd8126028c0ce470d8e1a1d943554577872e15dc2c0862c9f97026404f80269f93198c3a8877d0f1d3f1e026842707293f160328b871f8710a41f14fc18862029a7dfc4e908153ef630d862709353eee20984448e771e1439d41a389d2103a0cfc1a3011e067a7dcc0c306320a027dbc37f0882127e38387850e490f6e032842707b5126624f861d09313ed65be84cb170d14260b9819b033a19dc29386708a0b142405185049f67198c185878b0f1a1bea326c639096a19327d8c5cf0c4613c43384faf899e198c3978fad8f2e1e227d5c62f0c96156c7d4c7790e9f1e343a746dd8cc61b743b687909f4f188c7d2c5cf1f4713a43384fa18caa136c1e684d49f3f18bc31b84af0c993e7631784b10c9d3e6e31786390c993e667cc82dd05ca23227ccc8df05c2283a7cbc2e505ce25727cac8df05c6227a229c45108a6009a7c9c657050e0bac16e82d69f2306cc12481da9f1f136432a84f50896133a324c62f0c913e3621c843d158d) (ReplayFast.packedGroup 6 0x2f2c05981590086016c04486a10eca1bd408590290146023c05080950cce44345f285a705ee2f7418283df07c609e4011822700fa0482886c0a30142442e2bf85f09843077c6105107884a4012881c16f03be05dc88181750c4a18640e382c3220d44266098fd11821441e60286690cca30bc61685390a3227ba882c0b3016e3052881c17521fa0a94880c1df184943fe182820504f143f60ef8bcca1f710742108bdd1fa22f6a87cc0f5181d428620e841708424282877cc5f054a2f4a847c245211d2ffe87781df17fe308a343c00b01121a1c33e50f58c0a17aa879d0f318052ffe87790f503be2ffa87bc3e3185543d60ef81e10c4a1864610901906320b0c16350f385a6316a877cc3721de2f3c07a8c0720321f441299078a1e31bdc38750ef8c4a18645e782c301ea0b1c603831921c143b618890eb8c0a0a02874c05f043607fa873c24721cb18142f650e3a0a20222870d09d1869437e34e8088983f436c60f50dd98920b4c62f50db80c6431286cd0c9061d435e3128294a14f03c48534c17a182305a86ac2d302292ee60788bb8a1a3136422584f509a1432e27a8b28a18f05d485ec24505fd047e0308669048609e404780c1023e3fec0678156a16303fc07c8baca1530b8c12d830ea0532ebc0308625205205bc08f8145053141061208202a05313ec81482c520811bae3c686ea8daf1d9436b4b8b80c2047c3348ffb019e055c0338b8aa0832ebc27d86250c32410415e4b8b97162eb4853c0fb179540a65d784fb00c2189430c8667214e42a407d80f5175a42c48148bd2a153018431286190cce302c5e580f11762426c814c149019e0b0c0918243011e40a41138278a14f078c5ffcc0501ea2f325d7cb69217a2da45d790a7175e13ec3128619058a0af25d7cbff2196013c0288bf500a6010c8638baf179242a407a824317ce030c14082790be6081486881a103361444295812502962ff46008b8f082e111c02b806f0e52434e37b8698a1a32f240b486190c4602540b9902918022fbc808823721a22fe42508481160143460258fd117f61074044869d0d461e1c39f86d50ece07cc0d281d50ad216242f28c02a19740645f380f517912ffe8658bfea19f2fac866c1df17d1432e07c8bc8a1931dec37e50c781a642d2862c1b30492080a861c3a517ed42fe12181d2a01b192c37cc6630ef21e343c546d18eda1b4227dd0b50df2293c85f80610292033c0908ffb024a0514050815902ee13ec80680f500a627e443c86190c4603ac1528b01154e301c250838f03b140363338b5f13f20a945b7902916da2dc4113820b135113ee8608c17171a2f2c5f18b6700ae02b4021805309f62c0455384bd166214645ef44fba14a27e41788b1f09ea13ec806818aa18343045e5810116cd430607c80f716d5305e5f08c1701ea2e1285fc6f9214a42ac5e48b6901ea2fcc5f38319217b42e45f850bb8e8a148285cc1e317d142de18882faa16b189414c5079a0f230d2857c58503b11cc63c687308df31be4542887d0c4a42bc14c80d3216a2fd418990b117ce03d45b450b5819e426c0908bd7028a303c07a8b76a15f18948578c6e8df30c1417d82c718dd1ba637487970df11dee3be877aa1671a8c04450b19792426c5d650af852e426c5f950ad87c631fa852c305214a293a525c5f7149542ae8528a0ca1532fac5fa86250c322f2416182a5214a26d2853c31117e542964fc82eb1509428e0cb8326a14341a463f509f98fe107c643505d80c24172847c1750605417610081ff004202847fd414980c2033c0a4812096eb02fc5ba4b8b81ea03c45d8900f1715410684d8296a06f2fbc2d38bfaa05740dc33d905d04aa40aa81bd05d206e30dc0ee8c229f6b3ed45b4503784a6410482e9001202a15fc2f585f103aa17cc208843100421b34808903705fe0c145ea8045189631d411680bd04d54106129905d202a095433280a302b205d40bc81710be2404419490410b120bec14e896118e231dc210825704ca2f545f9848120eb03343445073845a08bc6194b9b8862142a3e7c04518b231445cd816b0f9d417683f905d056a41d282ed07f04aa41e484782530fa2419c80a901105f60c0c18280a302f217c42f685f30afe2f3c619905d188a0114116826b08421074839508f84aa41e41298175211d42760f18c1ca137033c3665099811e02548035097a12e42645c58127171d42660998129175d425e5d88be7025e2e4284ac5eb0be217cc208826aa11f423c1815067a0ce2f240ad8bcaa12730240ae8bd0a1170954845509183e6022434386d4a11f0b1417f508d9fa2326a845d07f20f142266298fd118a1421e0d6856f039d42163ba86caa1072f445da80f116e1420605a80af16bd41fe0ee81e116d941f61088209183d41ee5be8fd116f541e60019074a0ef169c61f5075983a078c5b75073987e3f4461e507188323102344c04501121a24076506f817a0222836c7970dd141ae0518302a0d33f4464a40b9817202d45b5506782ba058c5f350658c4a18640b887d1057e0c0a831cc3f0ade324a830c7870d29417e5f58bfb0ade3f445fc505d817a31027d6c6170cc63eb43b7505b8baa2c7a82cc7870da9415e0cb8328a0ab056c0949053811201c4828c69b0f0a1a4a827c03b0105413620f842319251a2e38780890d161a92341c6832097)) (q (ReplayFast.packedGroup 6 0x44ee31184f30c320de42508a3b145e132c890c48117b944660c790db214e44368149109a06e300a866c5a707ad430e0c790db217303d45e850ab82b205cc5e88c590902132c27f5027846e409a852c69f0eea1c2c195802500860e9488a8380a1434554818c423082a329a802c3e318a53ffe60e8c8502e2306260fd02518ed120e8128bd48553063c154848318be44340014483831e436c1548c49214e2fc416980a30142120c6318fd118ca16246368c0b8b4e293a2d1c2e71f590f3e11b82d3000e002408d83cf03ed120e85382a917e2063c86d8c4905a6120c60580f517a5167e01281d289070de430c862302e62f4c250910f18d50aa60c7910d2156429c0c790db2022010c001914f214242ac7ff8307055110961698a10860f107c21242a9a14e063c86d90110006453c0ac804301121a843b286f505520bd418381e3183d0c1e85382d321710aa60c790db0006453c85590a7202205640518095008644ec1548c03183643cc0b98be5195a033480280890d3a1a7c3c387750d6a1c2c08d84cb19423f441f18c9906560ce4240837f074a3242154c043214e063c855800321b6453c89d8307202205640518095214a120c2d085a70b4a1094044869f0eea1c2c15490cd17f63f441f18bc917f20cac19c848121860dfa212d109084a455a154c2d3147642ac853818f21b640440ac80430c32194431180890d3a1a7c35087870eea1d9435a870b0dea0be414e859f0b4605cc15480cd022a137415084c90896448464f45a3a1b6199c6028223040e2532154c18f22322f72150c2a905423eb22cfc0a3012a1884333863116ba29141ef83e306c2159a241d01102b21864328862318122fbc5ab903102e602245e88c590d3a1a7c35080cd0f0e1dd43b286b50d521cf423e8c5321123f4424084a101da0bac517447d819a132c2d1859f0236045c27e84ff05a21384241847d1f5942968088159175e429414e9159181240c40b98bd118b203343448481163e132c844515985a6293a8abc42302e619fa8a8cfd1193d44ee86d9011214330745fa8c87189a32145eb80cd2276076e0ac90a101121a7c3ba870b18fe076c7e8829d18fa43de2408688a15b063c86d8c4d214e40440518095008600b40d4800b03e60cac2d390aca157456c1339157031e028c05085ed000619940be832722b6097c86d914f214e199c8ac90ab1806316c1119150a157063c05180a1013602540f1915d03a6307c85580250b4e43da8aed0a7031e436c80881590086457404486a10eca1bd414e82f6a2bb175c5424a8984b62a228adc18f014602848ab85ed000619940be832715120c248acc1e31849455e332866722aa182a826d04d1932106c6505155a21a063a8a9c69b0111454618482d31271453e8978231189945362be8c62a29744dc5f851498752111a8a3c2d3146145168a2823d047e30e28a2cc470476321a8a1cc4703be30c2898d131188919fe33f8c9ea2832fac0f08bf0a27f077c5c951178ade445a153c56f18810a7e153829f1f5944f62d38a34a277132c89cc5a7163d063e0c790fda1fa2f3a89bc0a30142439289ac0a1012a06940d6820317a1442620f842322111bce36587750de60bda899c5a7189930760b98179181d063e0c78c1d01ea02840ef8c2520ca3012896c0df08dd1dc63c687710c2d063e60e80f50c4a186417482c3031e44b4898c1df185d44b60b981df180944ae0d682d3225308140f850cd980205cc5f3418f854a08ec86682e9214e13cc0bd89e702b218643118059019a132c4dc8111116a063c4f784f509ee278434484a1016e423260ec0f5214e028c05080950c4a18643118beb180e41940b982c31872311460e9123099630fc7e883e3187a12840128481040630cc1698a2ea247279c1758a3a983b03d46038173188a02848328c390c4a186416190a717d6188c60e8c3305a626e451d84cb187e03ac890cfd1094228ba60ec0f5180e05cc62280a1214e2fac0518095040600941f18c1d187e132c5388c370632448288fc1df1845440e23985110a0943ee0888926a19b4334853c16f220643ec89190fb02de05dc05180a121b644a441d911f214d20ee33486190cca188c02d805d1812314c8448fd10902128429c8c550a3220ea853d0db21f605bc85380f51811429e87d816f02ea056404a80432256429c07a8c0f225a2ec411b8029019e0224090869b024a1e14349806f04163012897c237045a317a896cb9102922ec2895c16f220944a687d816f02ee449e07a8c18a24b028c050841b083e325c65685898b1217c2891c0f5180d44860f18c34a23f109420b8421200a44762f885891929409e11f8c5a984f028c04a804318563f441f18c2906560ce42408c2706fd076e05180a10136025463f8fd107c631f4012832b0902409c0ed511b81ea304a887c481145d43ee881810b205205bc0bb817502b2010c5e78bcb17ae2f8c86d80b321f62f4402d823701121a7c3ba870b221e0a7488c8bdd0b4e44345f251198146028404d809500863f441f18bdb004a0cac19c81db17b215a488bc3a5070144562b481d4a21f05dc5f190fb02ea2f5c8818bcf21b62f4411b816f179602cc0ac804300b6022435087650dea443c5e9830905ed444e28c8446a2230bdc2f983050501443e0bb8be321f605d45eb9103179e436c5e8823702de) (ReplayFast.packedGroup 6 0x16842d282e5054142861698c0aa12f2f8c2658bdc975b32b426590028b3f436c0bd82d3192e132c64982f907c60a742cf4307821a063c05180a1212e05e46068bad17b23f442c490a101ea0c1a850cbe5083e2f72617d0db18a216248504c0d981a08dc11c8c7d0b12321a606d0db189a31442c49026975b2eb484b8179021a429c0c790db2022056405180a10086022434e87870d6a1b546178fd10b12430c6068115000a03340fb902f17c9303684b90c302f20b4c6068c0e985f2f6c6288c7d019a43525d6cbad22aa30bc183c307183530be08690ab0832107c8348c2ea157400c852c413194d4286844841f18b52eb684b8179031e436c8aa8bad183b409c8ab4bada12e45540888125021a429c0c790db2022056404780950086022434e87870d6a1b5438b90c321323f445d68c1b183a304c1e785a707a607d41f2806d040a02145c84bad82220494853818f21b64044093812901ea45b45d65099824a30440938129177e2e8484c91291851425e84b912717c5425e2658bd91fa23ffe6098c2f81ea2f725ecc10d182203d45ed4b9f814602845cf9107192e44948a84b9f8b12325c20b8c94890731f46428fd1099631fa0bdd08909963162086d0a7031e436c808815900864554850810d18062fbc84b8239011104360bd810d14762e7c852817b21424554853818f21b640440ac8043090642e40444bb1819a2f42241cbd902f72e7c8aa8379031e436c30c862302fa05c40b98fff189a321c5d88bd70942120463f85a709962b92086c10d173e42848aa90a7031e436c8088159008642ac241808922ba0de430c8623094205ec617867a89072e7c15490a7031e436c80881590d3a1e1c35a8117019a120c5eb50ab973e42848aa90a7031e436c8088159008642ac04490b922bb05e48abcc4d0472321a85cc18f21b6429c0bd867b047242b685c8c08a1572e7c5ec90a582f23074606c0f517ad2f66154818f214e05ec8128c0d01ea42840c780a30142026c04a8be309962f741f190a506722f625d8d0a7031e436c80890a102b2010c5cf9155190e313411c80890146028404d809503b70f8c852833918f504365cf915506f2429c0c790db2022010c30c8623022204345d8817d02e205cc7ff8bd709423134643848104722b942d381da985f08e4612cbd118b22f562408aea97632ec4154818f179b409460680f517a92ec60928b9f21424554853818f21b640440ac8043189a321c6078239024e04a40448bbb173a1a7484c8787184a081433e86d521592e7e8509155214e063c86d901102b2010c81380890d3a1a7c35087870eea1d9435a86d50e161cf484b8bb102e6309c5cf8c2f022a457400280cb019a07c45d6820516ea2f341058b8c985f05cc0c790db0146025402182d3215631545e88c5918a60ea424083e306560dfa613ca3b05a62f4462c848109fd2e7e09290a7031e436c80890a102b2010c8aa90270112425c5d881730d3e1dd4385869d0f0e1b5435a811122ba2e7c617915722c208140f88c2703522f328b0c0a3011e0254334866700fe0214009803b07c610128abc6230c320de42509157221e2e3287fc29d05f130be311861906f21284033812f22ae443c5d64b9f813602840478159031e429c86d9011055242848aa90270086022484b8bb102e6457487f869f0eea1c2c34e87870daa028c04a86690cce45a48b1916d22ca309c1029099173e45842054c27a14e063c86d901103e207d40d48c31185e169c61351698142063c1549155214e436c80890a102b2010c8138089212e2ec4047866700ce089c8b4819104f145a6853818f21b640448508159008645548138089212e2ec435087650dea067c18282f4a2bb188c30c837909422f448878c58a12f42848aa818f214e028c050809b012a44641f190a506722fda5d8c18f21b6425c5d890a7031e436c80890a102b2010c8aa902701121a743c386d50d6a0b4c08a8007000a03340f8820522ba0ea45ef50c3831e436c84bd0c318112ef61f283de9763429c0c790db202242840ac804322aa409c044869d0f0e1b5435a82a9011e028404d8095024a2ec48b4909722de0b4c87f811b000a032c0f88bbd040a00ec03f516f9812049c5da516997620494853818f21b6404485081590086455481380890d3a1e1c36a86b5011e02548b782d3023645a4003800522c607c4102807f22ba0ea45d2516f824a429c0c790db202242840ac804322aa409c044869b0f0a1c94047809518aa30241d48129172e00e404083e5030611028b5c3e508812ec60c790db214e40448aa90272142056402180890d3a1e1c36a811122d204948b5916f179603c45d8516f824e03d45d6516ba14e063c86d901122da03d45c88c0922d630128b6cbd1171a2f348b5d099225306a489451698252302460281a9041607c28b3c51914814596051808f012a0f7c0408ba309962e9a8b1c18f21b6455481390a10552429c8088159011e028404d803d00722e5c87f8b9ea2c30ce41f1515f88fe3eb28aed0a7031e436c80890a102b2010c8aa902701121a843b286f50d3e1dd438582a9011e028404d838122b715a4179c1d904f20a7418282f2a1ff010c04486a10eca1bd434f87750e161a743c386d5074a0cb41c0856903aa07640d2829d03e243fc1795159802207528abcbe3178a2e9c066812f0229))) (q (q (ReplayFast.packedGroup 6 0x110c24f9126802b01dc00a904f848e094489d401580ee329400a904f18b240d4894513b98d6078462251298be215a403b8c9f22a23214894913b220b104c0218331220945462f88569082602dc02c8043046e022434e869f0f0e1dd435a86d50e160f3c893913b8afa325a893c043220b0ea41c0504f80ee441200ac077193e329404c8093085e325c8938c8521aa316481a810d05fe0ea403b8c9f0662104c05b801500b2010c89483810ad217ac2f9904f045a31ac898c31118ed413e20980890d361a743c287870e4a1b548275129993e104c05b805900861c2c3ba869f011208b46359019183203d484b512780ee10bc64b83a90662024c04c8413016e005402c804302ca435462c823701121a6c34e869f0f0a1e1c3ba87250daa1c2c1c085690bd617cc827c44307ca0f341f383e903ea323c5d38205209d318602184210d0631825ccc0b501562e62630c0430e160e041d28c3b03c23182803c3df07c60f9419590aa80ef01dc12882470456029404b84cb00f23f441ef83e307ca0cac803511982ce016402180b7082e42ac0448c890d360ebc3c291158e4a110a800cc410e3307846334079a24a319203bc077002a043433486670e3244542f685f1200201947e883df07c6006c19c80a7081e01e406085912232287c1d48c8b874a322a800d1150be217b400a807709960434334866518fe326c17f91272032400429c8c130a322002893cc650afe44960f08c3ea0033f741889000a22b0054265842f085644ec64947198996043438c85ed0be2445403283df21f20f8c1f28c55189a422400d832b05fe3f748558c490afe41ca88ac10d18fe314c17f8063218a07fc61f827303c2319238cc09908560aa46294077821a19a43338077046e1c640328fd108560f7c1f185f107ca006c1958339222a029a38cc077046e132c0b3801500b2010c84b8c9b019a02dc20b80890d361a7434f87850f0e1dd439286b50daa1c2c36581150e3217b42f885f30ad22e8c6498589187e0a940d681ce8e33326c20b8099013e024c2178c93075223a438c81f080ef132c84f807700ca10ac00d83e2a22b103c060857f200f401c887cc3d214f07846315007a15630b661681df18812e8e20b80b700860ea422384f5070523a602181a5001206b41c09115187d1c6609286690cce081438c807f010a00ec20247198cd2199c2058ba300da2892150c1250126026409381291782401c5d140778996427c87c90a72111005600a807704a6443c642407797c6443c64280f518321f4463b4015802a0164150806508560f7c1f183e5065601dc115825319021c6424140778cce0a84032842b07be19a41f18339081e0cac00d83e521f23f4400a810d0bda17c405380bf00f2030403b8591215a44644748c2d190240146335119890630a46319005840e40aa150c0150996425c63f825301ea304c3e88c72802b132c16982a10032005400d809d013e080c802510f85a63164882c06321ab431489848e982220ea485581ef11d10a8626582d321aa05ec03190c5054243e6031824d0406009421583e2a1ab0b4c85350b9849a3152853c4cb021a19a4333909f00ca10ac1ef83e307ca00941958339081e429c8558c55049a080a855c0590e3302dc1d48718a14f08ac11880a704060304624509f98a6309603182a9a18a0a8661f818f83be30aa086d0a7021a02dc5fe82a914760a840b8810d016e063c1698c80831f063c08680b717b3436c62a42a98552043405b906919360a84265810d016e05cc6524bb1995a12045f24b9f8c4618641bc84a118490aa631182a102e618641bc84a102e2043405b818f21b631545ef8c8105a6443c65242a1a20a04360c790a70146028408682a117f23f442c4911885430434853818f21b640440ac80a30142010c15082a902e205cc6068b9f01121a7435087870eca1ad436a87170e7a427c2c48bd9022e42ac5d84bd9a13e3f4485c8bd92132033408d82d3218744e463f4bd997ca2f6464350b98ca22d5c626908917a2316462d80cd02362c7c170847ca13f2f6c6288c7d17b303341eac2d302350aa6150810d214e063c86d901102b2028c0508043055205e4606915507aa2f647e890c321561ad43c3869d213e0222855c117023203341698bd687ab455415481790542043486183d521563f4484fd009213d42ae64c904d175b106483443d5a186455405080a3031e04341548179181a0a8485390db20220564047804301121a743c386b50daa1c5c5d683d51fa24264066811b05a643e284ccbd717ba0f3c86643d598fa0b4c84c42a9831e436c1ea91550142028c0868c0d0cf608e4154859fa04a312a1ead155031e0aa40868b9f0542429c86d901102b2010c0448bcd0d421d9439e869d0f0e1c5c36a86b5202205641ea8119022e001c2cf82d318fa321c7e890cd18fd167e35087650e7a302462c84fd0a3231521eac159011e0254092859f175a402463e8c0f1fa2049c0948c7f17762e742d3803907aa0f94040500985a628ea5d6cc1b190e40241698205023600140f8459f981231640c184fc860f1a9404442a1821a429c0c790db2022056405180a101360254021830702e205cc2418c0d02f62e7c16980890d3a1a843c387650d6a1bd48aa859f1fa22eb484b82a1019a0452150c2d30ca213748508c9f16ba132452782f505f2) (ReplayFast.packedGroup 6 0x2e8c19585f307c6024c14042a982f601dc00a85e505521dcc05a80b7190209146334773802a01dc0bd85e505521a0c03280a507c60ce4195822b1fa2441c0b380590086022434f87750e161dcc122910f18c215bc83c4773802a1a0c02184831872445c63d42a980ca02941f1833906560f7c1f2822b0c323f44310858b220e059c02c804305a60aa404480b720d2329c1538a48855308ac30c86210b16059c35087650dea0aa417c8a49149e175488c81cd18810aa635087650dea1864310858b0552311a2f2c7730bca30c605980b5016e32046338b59a03230522f2c17b002a1dcc34182390c3201dc7e886210b16441c0b380590086022434f87750d9644a48878c87220e01640b386830472010c04486a30e7e1d9c34f87750e161a6c3c28725098a1324328915d0ade2e8c52485e503c216c416a82cd16b230c28aed079187144a600a910700b2059c0bd87730d0608e402180890d3e1dd4365869b0f0a1c9430c80771fa218842c586690cca45748948a49149e17548b08c1198fa4064608853922cd45861d4856f222630e480c8c06a25301640b382390086022426284c902220b54166912922a9457e63e82ff062231c28aecc87192944a634d87850d8a0434894880b98fa202c80c85191821455608690079872401c17f51298d461cfc3b3869f0eea1b2c3858239021a010c32881ad0ade44fc0e78b5b21570a741814c87847204340218c41190206b42b78303053a073a405cc7d05fe4064182818b18211dce00a861900ee3f44310858b02f6059c02c82d3046e321c524880b016e1dca405ca4f0c323f44310858b1492175452886650cce182c883804301121a6c35087850eca1c9437a82f905ea0c144058065021a19a433390ab07be0f8c053911b8672030420750ab8c323f44310858b1492441c049911b0ade42ac620511b839a30f2855ca4f0baa04342b783a9088e444c28881a1180d321e64380b7194d321e62382370c323f44310858b220e010c04486a10eca1bd4154ca49039a0be20bdc015055205ec86d8c4d00064064856417b855205ec643824b04823ede61c81e118bd321e0bd801505521a0c03b810d1f6e321c8a28233047a0bfc61a9007862230da643c065040600941f083e503fe081430c8fd10c42162c883816700b2010c044869b0f0a1a4c8a8911b07fa43a48944773988215bc64a46838cf6321a0bdc2a900ee3f4400a910702ce01640218c5b1866313411e817b1f6e1a0c803417b802a316c619823d02f601dc03280a507be0f8c1f2832b0ee5401e354810d06060a743e78bd0855301dc03282a9014a08ac1ef83e307ca0cac85590db200d42ae03b8065055202941f18025215609048aa8200a2af02d405b8c66a2ab005430c80771fa218842c5806507c60ce41ef90af225319a43328667081e182c03e91290222293c52485d514a142be62381e118d942ae03b8065055202941f1832b07be0f94115900782f61dce8558c54855301dc00a8fb70552436c0bd90db204e019426284c9099631541688093200d0b4686d8c550752441c02c81670086409c04486a10eca1bd434d87850e4a316c332866705a20bdc30590af18910bde86d902705ea0c1450f82810b220bda168d0db18aa0ea4883805902ce010c81380890d461cfc3b386a10eca1bd434f87750e161a6c3c2872518b62d5c32886650cce0b44165913f0ad215ac2b686170ee61db43b182f70c1631242fb8b47088616d42d642f7809601940ec81d5053a009417b83e1060a0f9414085f3088544fe2f285e30b6230c27dbc0b5015602dc62a8c6721d22e92154c01505d2451430c80771fa218842c58065220e059c02c80430cca199c044869b0f0a1a4c1548fb703fe080c102802507c20f9489f8111149e29242ea8a510c1643a488d9151805201ca89fc3e5040a010c044869b0f0a1a4c30c86210b1619943338075223643a403e860b225324ac49385d51241446e89f8b949f6f0054883805902ce0ba48a2804301121a8c39f87670d3e1dd4385861900ee3f44310858b098a1324328817b16ae30cc2b78b431492178c16882cb0b623154618c0430752449c1c1833522bd0aa60328059021a316c0ff8203040a00941f08c3107ca3edc016807317510a7e65086210c32446a03bc0150996441c0b380590086326c05b80770456022435087650dea0a7c62982a918fe093c12280788553132c64d8ca10cca199c16982a9048644a2154c4cb0552328288dc58b191f418c524429f812e4314120807880ef132c64d80b7002a328426284c9220e059c02c810d008601dc6128c530472022434e86a10f0e1d9436a86f5053e012c6478c7f0006406488d9096991f326c65086650cce0b4c40680a7191e030c894c60b18ca42be2fb8a50991f326c33486650a72459c609429f821a30fc14f8c7f209e0bfa14fcc3f035a08e45ae816700b2194416981f103ee0bd417c85b705c6169414f40778996326c05b80151942441c0b38059021a010c04f843306f201dc629823901121a843b286f5191e120c18182ff209e30fc15a8c72a09f0784639831118c9323e2658ca10472059c16982f9053a42bc154c2d302ce08e417c84cb187e0a9484b40778132132c154401580ee00540328fd108560f7c1f18c9707ca0cac19c8c8f074a32948278415016e17b42f885f30ad2)) (q (ReplayFast.packedGroup 6 0x59402180890d361e143928015021a445c12190e1194210c42f6850b0be6326c2889148a1c3012c38c823700b2059402180890d3e1dd4385869d0f0e1b5435a869b0f0a1c941698015021a0f3c87083a9220a30ec1bf856907ca0f341f4847322b220140fa850f040a024c21880831751445e00a911705ea328288bc719046e01640b2804301121a7c3ba870b0d3a1e1c36a86b50d361e1439282d3002a0f3c88190e1048e329a881c10d00860ea461d837f079a11cc0fb850f035a10c462350e1821a010c818850f08e60e142b485f1194d40c62188ca69877010c1d4837f2206110238cc165002a016438c83c51876438487c9031175b2eb480150e1878a422420a8c5498770434214850f08e601941f18339065600947e882e90086438486290f90406451412080890d3e1dd438590af221e010c1bf8385074a15bc61d50e1821a10a4285851100ca0f8c19c832b07be0f941e29089189e43841d287070f0a1c942208c548e33445c38c8419083e326a38cd117047e059400a8059021a010c044869b0d3e1a843c287750eca1c9438586f50e32436c6298c6918a210b45e8850f091e444607c8c5698d3436c021833121c231a462a8c490bee0ea4223910306fd438608680430a1e11cc1bf83a918a931a6121833121b6012c11f8043012631541d4910506fe15a423985050a220764223829d22211c6688b823f02ca005487f810f0e3200546348c43821a30f42168bcf0a1e123c07c8c4298d3043487080a50a1e429c24781e118d203e45e950e180c6043433486650cce07fc10180190452429c216850f0a16029c24780bf0a791c6611f816502f701e402c90e10086022434f87750e1615bc8828718821f018c02c8043011200540868241079207fc1018205003206940878c2b02f6324a615c6690cca10b4287850b014e123c5c9c0c30a7905ee34e87870cfa1a6c3c2869300b2010c6148ba1005a05ea087c0590086022434e87870cfa1a6c3c28693172600b40ef8c3f172a0cc40874b938d3a1e1c33e869b0f0a1a4c02c804318562e4c1988029021f043c03750ff847e01640b2804301121a7c3ba870b021a314c619911918a210b487f8bd0a23315bc8828c54a22f005424190b8a1ff143c06682a508e61a22874c3a9194d42e662d8063218a450a241c4310906321e128910a890710c417a8ba30906307c5a98c61986607846244c1f9822324c2098c949823106c20a8c9a974708c411d8c348907043417a816500b2010c044869f0eea1c2c241910f0862143c239816500b22d4c61982a917a12d4e126857d0be1120e08684310a1e11cc021909f06620e141bf8569075242e42f842f58862439a154c0cd00ef0a943444015802a01dc1548b5305f2321417a848285f32e8c02c816505a60be25d1c0b719490be665682f918d632945adc6650cce17dc3058a5085f33f4417c8cad192e108c11c804301121a6c3c2869f0eea1c2c3658b5b00961a843b286f50e4a090c6528ba3224e15a487f81d89747090c032832b07c6024c17b4b5b995a08e464b8043188a06b42b781cf054a2f8a5a9c07705522d4c62c42f99fa20be464b4b5380ca435217cc3a919490aa600a8077195a327c15480b3016a02ac60c8c6b174e406464283c905f11dce2c5856f148d0f2612090e88553005403b8c9f055232141e48483988a307c00143c980ee0bd617a810d048a44c417f42a9802a01dc65682a921b60be68508c588553005403b8cad083e01640b28043047e022434e87870daa31141548c590b4e0b4c0d681f6855301dc6228015195a107c02c8165008608fc04482a905eb078463542a980c61a743c3867d0d361e14349807700b2010c12090e903fe080c5d38205034a00a40bdd15100de0f24087c10f001501de00a807702f60aa417a82f9016602dc6408b5900050be60bd801500ee0aa417a86830472441c0b380590086022434d869f0d461e143ba873f0e4a1c2c3b382f90006317c2418c810bc317dc26485e085f30054883805902ce05ec03b82a905ea1a0c11c804301121a7c3ba870b0d361e1439282f910163f443348665149e3044264c06500860ea426285d50ee513161d480650086318217cc05902ce08e426284c902220b5416682f910173204362d02518e90be6121804301121a6c3c286c51fa20434405804301121a6c3c287250d3e1dd4385824300ca0ea417c856d0ad617d43b9c447088613d41f2837f06560f822fac6510baa17d47d6862f16910be61d4804301121a6c3c286c50d3e1dd438586a30e7e1d9c32885e5227e0e0c1828b5b09ea062c80c8b5285eb059c02c82d305f2090c8ab82f9048608dc883804301122e8c34d869f0d421e143ba87650e4a1c2c37a82f485f3014411b81eb220e010c044869b0d3e1a843c287750eca1c9438586f505f22e8c17ac2f5190e1994333860b0ee6319a643ca4f1fa2019488380430cca199c3058a510baa17dc63183a918c3449c1c1832b09ea45ac1f04ba3a20e08dc02180890d421d9437a86650cce31b430582f50ee7099c52842f9a20e010c04486a30e7e1d9c35087650dea012c5d182f905ea0a7418287730cce178c2f982810182089c13d4ba3a20e010c04486a10eca1bd40258fd11932329c17c82f5053a0c142f287738ad207622f2c04301121a7c3ba870b0d361e143928065224e) (ReplayFast.packedGroup 6 0x4064640429f88460de4086850f08e6010c153832b066215ac831829f070515ae03283e285ab08f462042a788460434287847300860a9c1c2422b835e043c873868308460054086850b0a22143c239805900860ea416a83d9045615bc2b58c3904724064044815b180d08ae021810f002a043428784730a1614440d7837921ce1a0c1d482d507b2108c30c86210b1601641158a488ad70de4831856f00ca0f8c61980252081127e1c1849f088d0f6621183790d361a7c3c287750e4a1c2c220837f07060f9419583d920c50b561d481af021e439c3418423002a043428585110a1e11cc02c804306620dfc383870b0f0a1dd4392869f08820f34527822b82260224115823d22a9043e0d78015085a10c40878c7d05aa318c00184cd83c230f216ac10d014a06bc00a842d22be043e0d780150862043c64082d518ce000c263c1e118810b5608680a5035e043c64082ff062231d2087c1af002a10c434184290cca199c08782d50c16131c0018c7f18be169c2fb8b46898f005421882d50e4d06c634f87750e161a6c3c287250752010c198910506fe15bc2398c350a0a17dc0d842d5835e0054214877305aa31fc8128c7285ab0b540d7801508621a0c605810e85ab005421481af05aa31fc80c8ffe85ab104402c81af002a10c4341810f0472010c08980890d3e1dd4385869b0f0a1c9416682d5075213342638331220a0dfc2b5856d08e6141428885f5088d1dce0d78015021e10a4052810d0ee6283463f82ff062231ca506c0150862186421686210b1606bc34180a5021a169c523856f200d1dce0d7801508621a0c0878239085210440528059021a010c08980890d3e1dd438586cb22aa06b42b79105039e42ac63f410f802a10c40d7810f0ee6436c0018c4c8ee70054218810f0e4f06bc3418429085a104431086190b1605ec0898719949215bc5ad8c3482f705ec34bc233047a30d22cfc1e11865043e0d7810f21b6167c626410f835e00542188683085210b420880590086188430c858b0d2e323c38c810f079231346199019047a4464849868a821f06bc5ce810f2032056c5c847198cd2199c03383e90816289234bc1af002a10440528059021a044c08887190d2e043c1e48c4d05fe0c44625410f835e00542188683085210445cb810f17291c660d7801508621a0c214841118a630fc087c23d021d1a5e014833107d201c434b86950eea1e1c3858727187506be00a810d035e02a405a80ab016e319c5d682d3174a017c38c8773191641a450649b5854a169c4da4a0d8ee60ba4312861919362f7c62082c3054a439c4da85a7194d1dce2168c948e3300540d780b3015602dc5d2805f016a319c5d682d301520434310861906f21dcc2858c8b21ce1c64653858b07be305462083fd0a5615bc50683c31435322e0258243014d1dce00a84290ee51c668738c9b194e169c38c4bad974a0f2462a4773835e02dc05580b5002a40c464d8c67174a0f248508c548e330de431086190ee631020d7c015035e0f14214871919162eb48348c8d8832321c8014bad802a10a47e88c3d175a439c8534bad878a2eb2645c719002a06bc2148423082a329c643842921ce4002506c3ab074a323238cc015021a06bc214850b0a22143c239806507c60ce419583df07ca3f4438c823702ca016402180890d361a7c3c287750e4a1c2c5068c8920d20ebc2204c1180ca0f8c19c801b07be199c12180a70182068a506c0431876322c1bf41af8e320b4c0d78411182228346498c9d0b12328420c8c9a8b1309442c44c9d97ba0ba43128619187e0b0c5aec2a51371283600a81af1822104c08684110a1e32542478bdf01f2328a150c309141906be38c8015021a06bc15090a1192610b45ee850f091e03e464e42a1835e1c6411b8015021a07d4287847311d2321c62182a105522f72474c10d03ea143c64c8be5091e03e465445a384864392150c015021a07d428585110a1e11cc38c823700b2059402180890d3a1e1c36a869b0f0a1c941698c43035a07dc1e682a917ca0a841e985e90be63eec5ef43d383c24532150c24705410aa60b2805905510a860fa82e9021a189430c90e51932013461582c317ca0a943f141f5885a10c464c41af8e3208dc02c81650086022434f87750e161a743c382d3002a13cc086865121c242845ae81af0a1e11cc14f81f506fd0a7e1d48c9a83eb1b5435a8059000e0024199811503ee07c426e82e70b423eba0d7c719046e01640b2804301121a743c386d521c242840d7804b0ba61a7c3ba870b05a6029464d83a911d207c410281f516b631920fac3a901260294025805902ca010c04486a10eca1bd434f87750e161a743c386b50d361e1439281f522b6449a0fac093014a01640038115024a0a8413e8c130be63f340d8c511088d06be87085d306f21c6411b805902ca010c044869d0f0e1c5c36a86b505a60a7c2e9861906f218842c582d3046e059402c8651099a131c1e785a707a607dc52381f50b8600140d681b1035e15b408a8b550b45438600a910321c23284874c431190d438638c823700b2059402180890d3e1dd4385869d0f0e1b5435a8015021a0f3c87080a504a2143c23990e906fd440e88b80790e3208dc02c81650086022434f87750e161a743c386d50d6a1a6c3c2872505a600541e791032001445e38c823700b2)))) (q (q (q (ReplayFast.packedGroup 6 0xeec1f38c4e871b1a743c386b502ca005402c810d000e045c0ef812518461c3c06187188717188430c8c990b162c6451d8b1f10aa17541698b2118a20904004c06303fe09d40534001835e005402c8043013202942088009190a31f40b38fd1085e31fc8a2868301121a6c34e87850f0e1a4c38b838300020e2c89c8c4c87170f240ff8b9d040a0fa40394383a19a0f4462683e907922e72004c411035e005402c804302ca0e0c8a280890d3a1a843c387650d6a1c5c39e86a51fa20e341c58009201219a4333863b09fa10dc1e88abf21120f24205463b993e31641e883c907d22e9a004c1af008600541c1841100b205948a28089079e1a9434e87870d6a1a843b2873d1fa20e341c5839f0d461cfc3b3869f0eea1b2c04f86690cca0cac0038009023618ec23983990ad2073c0ef82eb184629c42f18319087a14e4588463b82ca104415484ff17c50f3e34e87870daa1ad40b28059200642e41e78772871b059420880590ca22d546228c3f188e28ec58f82cb08fa2f3a1c5c69b0f0a1c9420880150e4e0e2c3b98b1f15360e3458c863b0a8e175459084430b2616d458a8b2303be3eaa3b9c69d0f0e1c5c35a81650822024c04c801500b2400c85c83d105a60f941f383e9023232445d48125007602021c5cfd10d421d9439e869d0f0e1c5c00a877321720b4c50b838b144d1dce0b284110132005402c84ff21aa327c8668c588e4f1a743c386b502ca024c00a8059021a001c08b81df024a308c38787198632066a387c6690cca14e4602818316211a961be8c3c8707059420880a501320164215842f192630f411d80890d361a743c287870d261ad436a871707060f4400083cf18a20f240ff8ba1040a01ca1c1c23b0126026402c83e507ce0fa46448ba1079200ec628912b01050df60ef8c28835f0054310861906f206bc873858b06fa30e416a868286fb06bc87391450752105400a8059021a010c0b280890d3e1a843ba87650e161cf4153838301860df403283e30036029c1208c2686fb1a7c3ba870b0d3a1e1c38b861906f218842c58415002a01641be91270d4a418c2b783d10e0f43341f48c3307922e52352c415002a18641bc86210b160df434e87870e2e0ea402c8cad194242e423a83d105a632a41f38a17078232421bec37d16310e0e021841507520de4873869f0eea1c2c153869d0f0e1c5c35a869b0f0a1c940b286190c42162c00a86a5070601941ef83e307ca0cac221905b224d0e0e33286690a720ea420a8379002a01641c1912720c615bc1eb8c45180e175488946a58cca19a429c8015195a306c85c8519228d0e0e00a8059000e0cc41be81171826060c58542a786f20dfc1c1832b066215ac8318ca0835f0de400a86210c3206bc6428c3902ce0a9c34185f58b160b562b78b18854f029420a801500b2010c2158c7f06620a9c0899104854f1c2438587870eea1c5c34f83d101120fa411a8b9d079231320d7c41506f201640218165035e45142198089054e01640b2804301121a843b2873d0132005461390d5090243f2153c69f0eea1c2c34e87870d6a1a6c3c2872502ca024c04c83a9082a005402c810d00860dfc1c1832b000e0f8408d811707ca0b4c0928441217214440c1856f033a301a0d7c165082a016402182a7035e022411d8c4509022f3a153c42b02ca029404c83a9082a016402181b1011208dc11d909f18660cc41e481ff06fe2e54102870f07d2434c8a841b180861a7434f87870eea1ad4385810f06fd06be21580a5082a1a7434f87870eea1ad4385810f224e044e2b490f4821f059400a8059000e0cc408d82d3213d00560d78c31021e17d400a82d5049e442c00140158362044c00a810d021e142c28781af054e19a4332856d192917d60d8900105aa12f608684bc8adb123c29e41b1821e06c4643856d00060b522b6c1af021e0054086850f0a16044c0d88c870d06106486d847300b219a4332824305aa0c0c80c829d093e14f42478c5117b608e483a41b182260054086810f0a16143c23981af0cd219940d8868308320b5425e8697221e123c29e856d03c2310a2b6c059021631e45e980cd18ba1a2225ec6250c32091417f830307b30c4415f42d582260054086810f0a1e06bc14fcc7d091e2f5c07c8c828363043c8738113036208ae12985f10afa13348a641b1835e3eda089c10f035e08ac08981b1190e000c64041b1822608ac800411384560054086810f0a1614442878473035e01640218415075206c486d829f0d06000c6268c5f047217dc22387290dee1a94044811316b50a7e128829e83630ea420a822b002a0434087850b0a22143c23981af00b2010c16a86830d2e12f4089808903620f6225ec61906f218842c5871885ab0ea4021829f04a63eda115c1af04560b54405449f8216419a16ac22b0486043400a810f0a16304486d85110a1e11cc0d78059008610541d4829f0d060b5463f8c5320320c0c11c8c13053a056c83a8bdc85ab06bc021810f002a043428784730a161444115824307520a7c341841500b219a4332833106fe1c1c38587850eea1c9434f844107d20f3416a80890226201450e8c8b097a2e4a16ad0db04722e5c43e80c119150a7e20a85ed0be217cc2b4849e8457043c0d7801500b2010c8738683084608ac16a829f0e161dd434f808902b60a9c5ac8c0e854f) (ReplayFast.packedGroup 6 0x1a740d8878708ea1c5c62b83d107ce313c0c7c3c1153505ee00080150cca199c1c1860b02f605943418b210bee0f520bdc001070611f40528059021a010c044817b0d3e1dd4365818f0606406c14e908720f1063e000838308fa063c0bd447d8d2e406a0bdc001014a02641c18c610406009402c804301121a6c3c2872507aa11f40bd901e88fb0ea41f083e5088617dc8574383800210c41c1816722750e0e21880012276000423e81eb070641cc11a8c34870711f408680a507060bfc182842b0752000402c804301121a7c3ba870b0b460f5c8278c3e87af016402180890d3e1dd4385869d0f0e1c5c00a8331220a0f5c2b486c5a12a07b451d45a380863194198837f093f12045e9447d8706000402c847d093e08bc84e449f80020f5223ec0a50132043417f830518c207fc102842b0086022434f87750e160f5484a856903c2441461f43d5984230d21c1c431000244ec2158001031e3edc2e983a90002005402c80430ca22e8c84f808906621a7408781b10f0e11fc23a871707ae0f442a385b50b561d743cb87770c922c8a0c7c0010bea3eda000c10d0002012c86d8243031e10441ea849f185e447488383830d06107c23e4383a20e0054086838305a632543ff8c2a893f0f54208841b084211f66528c9b1822142a1eac411082a1064209838b2006142c2c48c1119250e3665381db885e32520c7c18f00021b140ed42f981120e3434e429f886232920edc18f19020054804818f17b200020c7c18f02ca058c24f901917ad063e0c7847d0001063e14f80010486012c00a810d03b60be464383d50d06321463e8fd11856063c63f43d58486436c0258015021a0e0c287850b11d230441ea82d3146a1ffc2d38c2b19250f56628848f22222f421c1cc9718b232b47e882d3227a327a17cc05900860a7c000824303b6303404490db002a1c9c38c838283b70a7c00090db002a016408680430752076c2d18c1d01121a743c3871705f231343418c8505e6142c6088c7e85f31a7c3ba870b0d3a1e1c38b86b50002436c00a8059021a010c17c850f0a1611cc608837f0e1e001c1ea42f9802a01646568c5905f20bcc64f45a38b4600020edc29f0002090c86d804b002a01640218727183a022434e87870e2e1c64626868305e631fc03281da8e330a7c00082430096005408687190d421d9439e800121b6005451d84fd05a6146460447278002090c14f90e48e33030c42b80a6853f000414f847da0322f321e7c42f18e10bce19890cc85a30dfc003833101da2f7214fc2d1053e0594352842d18f90a7e168800121b60a7c00a82f30707313463e86831fa2430a179c00121b60a7c60e80590086022435087650e7a1a743c386b505a200541e782f3201231642168c5085e7436c02c865114762c7c16982cb21122d5c23e8bd085a30b440b2816317ad0b4600090db053e307400a805900860224168869d0f0e1c5c1798c850d0610a463f833107050bce00090db053e307402c804301121a843b286f50d3e1dd4385869d0f0e1b5435a82d10126090c02580150e320b4c08d8007000a449c0f88569040a0bca38cd0db18b210a4387c6a10eca1bd434f87750e161a6c3c2872521b642e46348c5285a30a7c00a82d109e60de430c862309422f545eb42d180b2010c044837909e610cc049801520121a843b2873d078a0004121801509fe13f423d851305a10a7e00090db002a10c421786a5053e1c1e63e900918a11a960b2816719090a7e14f800121b6312c63785f5802a402214fc42b0862024c000824321b60164021829f0bea0224352831921d51a966078237181117d614f80010752090c086869b021e1e142b487250bd617cc22385110bea18ee18c81a08beb303c60c8bcb090206c214fc00121b6005402c80430cd219940be8539053e02245888519190a08dc62c429f80020ea4121869b0f0a1c9408785690bd617cc88980f517c5043e34f87750e161a743c386b5220a449c0878c7e80030004122810d05fe0c4414f8c3686fb1464588429f821a000412282ff0622447a0c7c06322662132000cc2d06fa063c61c8001002a043431d850f21ce1a0c14f86210c320de42fa463b802a01642168431085231f43418c7f0ade0cc488283830e120e363c38716831f063c1bec411082a106420990e72005063e0b28001002a016408680430cd219940c7850f0a1611cc873914501121a7434f87870eea1ad436a87170e1606bc1be88e9188601347e8848f0552426429e90ff0186018c12080a686fb0434287847321ce01640b2804301121a7c3ba870b035e1a92153c06507bd06be02183a9054d063e0b28001002a0164021842d086210a48a280890d361a7434f87850f0e1dd439287170e16063c61e8c3f188e0cc43838c3a831f18642188621085a162c214837d00b2059402180890d3a1e1c35a8015031e0b4c08d8a33019a15bc5f2418f80b2059402180890d3e1dd438590b90ade44140c74001835e0e2c000910118710e2e20b84130cfd00060b28001035e005402c810d0086439c8a280890d421d9439e838b009a0e346228a3b10ae13f416985191866301c12080c3014d0e3602c8165008602240298015071a40247e8804d0d421d9439e869d0f0e1c5c0b2801500b2043431d84fd153614543878241184a00241e8843b16411c3e8448c5707a2)) (q (ReplayFast.packedGroup 6 0xb3e0788bc680ef0de430c86210b1602dc2088005187e0b3c5ee40758c4a186416183790c42162c0528099021a048c0108203204e031c011900b024a0ea405b8411000240a4021805108660f841f2829f00ee2e7c02d80890d361e1434987250886110428c8a3b03da01d458c85d508f7306c8078ba8853f0de430c86210b1632b46228be30ade0b3a03bd027075202dc000902900860a7c1c5805b01121a6c34f87850eea1c943858441099213d45f28077188d0e2e62d856f18650a7e1bc86190c42162c81380b700860bdc02d829e85ef30cc5e882cf854a27d2164c3a9016e104404980a5000240a4021865116a2300c11f82d521b640445f790370b4a168421480511802022434d869f0d421e143ba87650e4a1c2c37a873d09920bdc27e84ff05920b3c289847f08f63eb216ac001219d0a7e044869b0d3e1e143ba87250e16131208dc59f048e439408d86190c4610c4217848305aa0a7c1c58bde89070004217809909050b56218842f0856046c30c862305aa327c5ee838b89422f5216ac2d521b610c40288411013e02641798247021a0e2c0918021019e07542b48005046e168e1c18bd087170b5486d80010862014420882f3048e2fbc11b85a285ab000421880510856104404c82f3048e04342fa8c3f05aa2fec64f823b00b60e2a2fac43100a2104404c8247021a17d4091802104061a2c11b823b18651a2e17982470b4517d6000843100a21044179824717d608ec2d1c1130009046e08d859f800216265eb8bf500c2043424fc123019e03c45dd43cf80c2402c0918017019e0f3c053411b85e6046c87342f38002043405980ab016e30545d2900f17f9046e000843100a210bc215841101320bcc11b8247021a127c08d8bfd02462f7c06784c781e22f0a24fc001090704345fc812317b6033c23ec0f1177d046e000810d02362fec0918bdd019e0f5e0788bc087ab000421880510856104404c810d02362fec64f8c3f0717048c5ee80c7054a43da179c2f321b60e2a1e7c0c10186055a1c5c00117de2f44030810d0246033c1c1c0f117690bce873838b048e02642158431085e0bcc0f882d500a208ec1c1438b815602dc5d6438380ba1044123804301121a7c3ba870b02360a7c089903f17bd07c6000810d17f207c462842f3800204345f581f118650b56000810d17f6314c0f8d03d0245046e0009029079a0052028c16902da2f8a00ac05d0752010c00280890ad21a6c2f587850be64452002c04300ba1a2c882400180a2000400a81f1000a19ec001811b03c241c2168cc65083a31aa002c001000a00542088c67190e131a115c309140d076e8918a7082f7423464a411ba07231b200ac001002a07c408d800302f506c67e8858a823707c400a8005021a094c18181b1045a046c14e80591882321c5ef81db053e03340b190f683e3001464085f5036300145ec81b083df41dc62341b1800a310408dc1e1002b00140008c66800b000400a86250c32001420884150832104c1c59003191a08ac37081b11fa231fc61f811b090506c620a84cc82370b0c5ee810f85a60a944d940058002046c0028003021e05ee0f09078821f000408d800500060f52002c0010cca199c08d860b002a05ec08c811b0362436c60e80590086005408780010cca199c305817b03de0594044869d0f0e1b5435a810b000907be3418c7d189a17dc7e881f0800b316c8798004836305ec00a811b00021994333860b07ad05ee000801505a2000403190c507a9046e087810d0236094c181817b190e0ad41e7417b800205ec0d8822a82f7318c21785890455046e08780150236436c643842f0e0d046e087811b02f600548048001021e046c0d8859f16a6443a0d8c42f0999046e000801518c610bc5a982d0821f000400a86210c321994333837903de182c08780032036162c08c82d51869043e00086650cce07bc30580150706436c168810f02ca046a087c1ef0706436c60e801500021994333860b05a2043c1d480590086022434d869d0f0a1e1c392871703621a0c62685f705e6213c2218bbd18fd06c60f7838321b6307402c804301121a743c386d50d6a005400086650cce182c16881b105a600121c1c00103de005433286670c160e0c1ebc119203d0e0e1bc86190c42162c61a82d518d907be0878c8717fd05ee0f08c38821f000400a86650cce05ec86d810f0006182c16881ef02ca1a943418c4d085217dc0f8cc7f0b4e2c6a0f7c015000205ec86d810f00061994333860b05a2307402c804301121a743c386b50daa07bc00282d3023704643414005802a016408d8a37000a097c0f842d1a1ba28ea0f7c6650cce182c62481b198b604662fb8b20821f10c481a842b086205ec86d80a507520de40008015021a010c30c8623021e0bfc1818305053a0ad42508119036208b40c78ae503de289a0d8c3a90002016402180890d3e1dd438586a905a2063c63b83d72241063e24f8c6a82330de462c8c5317a20cc43e784810d5a43c41bf410f885610c40bd8093014a027c04c83a90002005402c8043036244bc044869b0d3a043c3c287870ad21c9435a85eb22b217cc223844307ca063c64f8c8507d20b4c5d38119024a02020c7c3a9002a14542fa8c8318fe0f9c0c78c7a836310ac218817b21b60ea4000801500b2010c6268c591892314c11883310112) (ReplayFast.packedGroup 6 0x422405a812300b6008c1f183e1082210a41f28089192a182c33f84a10d3617dc08c8785160a1c9427a8444815301940868043018e048c0598023019e0f8c1f0841108520f94054847f0236022402d805717a231645cb900f1075046e34d87850e4a046c2638bde82370ea42fb8442818f0004086804317e22f248088c03016a108c044869b0d3e1a8c3c287750e7e1c943858767018e15ac195833917ee0e941bf84730902143c60040c78002300c2118bf1016a1994333842917fa182c60085e1023101e62158c8680eb01dc0028fd1078a01d426686e080eb01dc00280791fa2019408686250c32188c08d81230586008c1f1807508522f7c6208ca509420a9424089e080f30004086842b0ad6008c7fd9140800b001406390db02f601840868123019e0f5c00280c721b605ec030810d0246033c000902921b601e2063c077018e046a0f7c41f2149031e030810d0246033c05481e1213902a65e980f1176d01e601583830b4e0b3a015c1ef17c900566328c490b4e31b2002c015190e005403b810d0236018409180cf000a05a402881f50a1e123c8588be0800b01dc08d8061021a048c06780a9002a0434002850f08e601dc08d80610166048c0638ba303c231948778bd300ba1a242098c66800b01dc00a8005023601840868123002e008c0158c3d0afa01e2015c077002a001408d8061021a02cc0918017018e008c5d181e1005501e630c8623072e0e741df849a805701dc6328c6321de2f4c168805d0d120f4c239839c800b0054643801506f207c40fa807701660014126802b00f107d608686190c4605a40af80511796143c28581958a561272059c10d016602d481d8b9880570cc420d805d174601840868123019e010c044869d0f0e19f4630802b01532f3c0788bb2805701840868123019e031c02181ad001600ac0f08bb6800b01840868123002e402c2f880a70ad202a4002850b032a2e2a002cba300a201e420d8005200107c600a8c8700ee046e0009140802b01dc0868099085e005409180cf08fa01dc0528099021a00540918021013e046c0d7c57f03a9063e897914f1891046e03b900100f20cc4208807717460004218805105e6010c0528099021a005409180210406033c841805b01121a7c3ba870b0c4a18641619029075213141ea837f0ad2448c362818e802b0004218805105e610bc2088093014a0264086804317e22fec5fe8c0117f208c402e8015000a0ea404483e507ce0fa42b4869b17ee2e3c2f587850076020c2f98725040a111c88990950a222f9c18281a080ef0004086807717ea2f5c030849e80ef046c08686690cce01dc0d790db04860b240bd806507be0f8c88d8c8a835f01dc000810d035e07c40328fd107c62fe4011812283e3046c03b810d05aa0b241208061021a048c06781f107ae01840868123019e000481485a70b4507c6030810d0246033c23f41af80ee04340d7850f0a160de430c862305aa12742958b8a835f186408d862106f2162c8a28077000204340218051035e0f1403283e300460cac19c8ffb17ee300c82f83a508460e04438870b0eea1a7c1798088835f186408d862106f2162c8a28077000240a408686250c4641340d7838b05920b0c250824103e2016c14f85a720c6327c0fa8bdc853f01840868123018e01445f28bb1188e0a9434480b3015611ea0d7c11b06f241340008051228a01dc814810d0086189430c80b705ee018409182c90586033c12081f1053e016c044869f0eea1c2c0d7847f090240ba17bc0b706f241340008c0317d62fec2b78004859319a41e7417b8002443203bc11b000240a403b82f700a20b2486d902708660e3462a85a702f510ce04f90db0716026408681230042031c17b8411217e0a741798ca517be3154240805b0d110e2e0008bfc8593000403b82f7014a026408d810d05922ff40918021019e080c834848285ef029404c800120520434818842917fa326c09185a70042080c62a42c98c32046c31083790b1601dc3118ca7188232942b78bdf094207d62408afc83e3186431083790b160e2c17b4077814a027c04c811b021a01dc0f8805103ea436c81382c90246008406781d50992161421941f580ee07c4028811b228a13fa0f8c0a5013e02640009029021a07d4615842903e2169c64944ff814a026408682c9024600840678203090613267e8847d88fa2f6a241c0012052420c23f85a707ad0b2605b8411014a0264000902900862fe46018fd1206e2fec1e481ff00ba2fa45c78205011200b41f4905100e501de052809f0132046c0009029021a0b240918021019e080c813807503aa15a403b84290906131605b8411000a0f5e1eb8bdc80ef189430c811b059201d404f8099021a048c0108379014a075485f82bd0ad2080c8138023075202dc208804300a210cc1f083e500ee2e7c02d80890d361e1439284430be63ee45c5407786f210cc02880a50132043416481230042080c81380cf016e1044021807700b6022434d869f0f0a1dd4392870b098a2f8c0788bc480ef029404c810d0592048c0108203204e02dc20880510c4618641bc84a1086631648568bd10632120442385e480eb029404c810d0246008410180cf000240a43128619058601d42148077090705a45f28bdd03df169c5e84077a04e00048148077071607bc2b7847f97ca))) (q (q (ReplayFast.packedGroup 6 0xe36026839a871701341ca402b878a00aa1c1c06320810df6000907a86130cfc7e342f780963e4217ac001170d0bce0008b8485ab00045c142c980022dea15ec00116f10a860008b6e846300045b6422b80022d9a0fbc00116c9076e0008b5e835f00045a64123817e017c040807f033a048c0cd418f8cee3e8a0c6c5cf044501be02d816505a601bc08a41238cee3e9208fc5cf0809044e297810b8a6219c2059c1730a56067203ac04d073901be0fb86d70d7100ae00486250c3201d4004802b216e435a028cb1f21f6293a015d0d7053a002480c824500ba0c4417f906702f200ac037829d00a20024122831105fe05e4047901920ce044c02e800116de2e1c5b8841d046a06b413c820503e61b543c3869d031d01460158009048a0c4417f81792032419c02e805100df0f2480a820500022da45b58fb516da2d7c0668031025202b4037811701531a4c044c7850d650146004824506220bfc80c9067012a00045b78b71046a169c0288b8880570024122831105fe05e4051901920ce044c5e78bc9179644d45f19097083a02240158b1e81130024122831105fe05e45e49097169e40645e5825505d219a432883c902a62e34094808911aa22fc47782dd07de0fb47d9402b80ba2f4401582350be22f7c2b480bb202e073a044c6690cce102a03bc057015e0844018806e80130224004800101522df45bb805d02de402c0a28125201e00045b98b6721022d7c5b28231008a05a401780b300de1a543c3869d00ee2e0a059c001040a082482e8b70815300045bb80890152436c3328327001200045b98b6716d60c2405980ef16c902ce0008b7116e6199c0a48b5f044a08244b040a983ea0226059824321b6012c00480610002189430c808902de403c06180a92016048c16481450042104485f81d5057a0c6413c857f0b0a081460e8b7b16fa2d9c5c18b5f16ca012402e8169016200bc1f480c6811302a4004810b0c4a186404482bd023d0226004810b0112047e27d80b321b600045be8b71059e169c5c44089816600240008b7d059e2e2400090db16e2169c20f823716ce01145b5815f00ba0014044869d0f0e1b54162811f040a07cc0d48b6c8167002405986250c320b0c0008b7702de402c0a2900f021613ec31282970632076c00086690cce2dbc5be8b67054a0f3420589d4816702a400486250c320b0c0594113808a011c5e740b3821613ec030800116de2df45b58b67008e08ec02e815f054a01445c4841f0b4e2dc482e83c9040a2db45af80ad0062031c1e689e680a301740238001048e2e0c002841301121a7c3ba86cb00a2073c0d281ad04062dc2028c2470225002608780a904560b4c16a80b30012436c000866716e6063402881af140e096c111893e835f00048748fb480a300240d7801100a106360008b7316fa19943338b890c160a82028d0db00a202fc02f800116e6012c333825116da088c103807f127e06347e08fb4835f094402581ae80a300045b98b7d0cd2199c1128b5f0412251c49f840b00a10b5616a822b00022df48508b8885ab0024167c2430afe43d2115c00902f7436c00140b3815219940bd83270012436c0598c651826314c1848424816700240bd8665064e436c0008b73016643a4115417b81520054004817b21b600045c490a116e105ee004824302f610c4872417b82f60b3c63f417b8012436c000817b16e10b4612685f0859f303c64284cb0cca19a4640853906f90a860008b7117060b4c2d38a4a853f00045b5422b80022e245b88b6b0b4e0b4c1504009801207d60ac81f1800241fc5b7415980022dca059c00116e22dcc5b58fb505a608aa03bc41320dd01461e6893a8013002404a80a102b201445fa8bfb17d60174023823b016601dc60183c903fe107c5f48b8f040a00c40f880c701622ff20f8c3e917f902ce12a914a80a302a40008b7d0012028404a80b303fe08141e481f100b2056402840b38c4a186416180b303e344dc004418f800a02220bdc2d30cca19a429c80011f6a2e1c5c18b6b0a3228c2059c00101662dc208dc001171104661f480b120a90026004810f80022da2004c009015300045bb400980b200240548063048207fc10283c902ca00045be805180022e2420f8b6f008e043a004c00116d202a4004842f000201445bb400980c609041018019001217b2028c05900a202a4031824103fe08141e49045183e00045be810f80022dbc5c18b6d16be08ec01883e90162031e871807280a3031c5fa82f500a1031e17a86a48153000405480770006031c5bb410d8ada143a063c6250c320b0c16980c7187e2d745ee40c78c4a186416180b385a600045b78b67136a2e22054c00116d2000c17a86250c320b0c0008b6f16ce2ddc7da810e80f314cc0d04077a2122eba00ac00116f900160008b6b01762e0a001cb710003001400a8bff000201e4001400181520434002800117fd0056002801500ee426c002810d049e0c0c15a8bb9000a0434127902c815304340029019171501de0028015021a00061278303056a00045f94075a18e0f648474015800240a403a800505aa01dc1258253002a19ec63085a7224901de086800520ca2e2a03ac4bd000b00042c48077000a3f4403a90db031e01e40548051085207d2054cfd100ca0f14000810d0086186433286670c4602a480186e117f2) (ReplayFast.packedGroup 6 0x740e982050116019402f806300c2370471e8e9d1d563a5c1088ea506360c4413e86711d52171c75682a507d21f925afc05f00c2082c1038dc296bb37541048f0296b718e45ab4b5980ca017c2054b578c5e40325aac5430ab5292e1818326909b017c0318dd102523ada425c097012a01941818008813319dc04c80950a7a14e425c850e904f01b40e18dbc8ddb08140458287109a025c03280630dda0c4413e85c5104e212c52588628ddb0a1c426832705d2017c03086ed03da1edc41587db00da291c6df81df19651bb6143863905be0b5c3768b538ef6192a426c2050c5e025c04585cb0b8e09f419382e916a61ed4425886309ba21325a9c0630386291c3ed81ed16a33bdc69981e11dd91f6e3ed87b6969f13bc02f8061169d1be637c864c969f037c0aa4b4d8b6e20aa58dcefb1cae0a947764ae5879a133a357c63f0d5d292e0f683cd1e9a39c41528f289493150c0f683cd0b59291e02f806300c236f474b82091d3128de02f806300c2088411383190cde054a51acd0b03be3a72519c2a519ce077c71d4a1b94360a946fb8e39026636c2513c3110632390474980f51a1d15d62ba862c9437017c0308e8f1c1204cc6df468b8cae018c03082db17da1a2a112c5c9044924fe1f0847f0ab1213632b82df127d1f6e088884c8fb31f6c43a85bd0fb11f6e2d885b70fb5283602f8061141a286a348c6390d2128365068e13025e372a50dca1b1d251a4615786490d221e0a50ec62f0c921de43a783ed0c26156a50dce0b0266371a506c127025236b2503c249036607524dac03b010526ce2168236927f16dc0f683e320da0b5a0ddc665037306e40dd862c91d33e3c25384f5108f1cc43a185209077030c18c82789017107c198856f0709107602e841d0b451f3e75183eb1d411e5e28b851d1b451e561f383f31bd90fee27483fb0ce1029e0618173014d1e4e7b483af1ee11e4612081fc8f1f0c641898f568f1b3ea4325478b89d612e42278fe68abb150c2ae45fb8bf61e26346877e8933013424c411582c6033408a4787848a09e23c2c4e507dd1df6031824b014d1dd612781d28ee7153c3b7c6430c591bce15286f3039d1db62b385cb0b9a021a3a9c4270ea50a0e7028e07091e380210fc21f0182020a13dc283012209ea3b4c24506051d9e2a0855a8ecb139c338476389ce1bc23aec4e708d11d6e30c86708ea70cfc1cb47518d1a17f23a5c6290acd1d2626c85208e0b16cc382473f86d21cf6227846c8e7319dc299472d8ce614f2394c44f08d51c9e1b785668e4719cc33847218cee065c192471d898e0fba38cc7430a3d1c5e33a86708e2b037423747138a9a152c013470fa1920c32385c0df05311c1e37c86488dff017402b86fe8e0b017402d86f48e031dec3b046ff88760fda37bc77b0c911bd62a185ac8de319dc33846e180be02fc05346df866e0eec1c546db8076020236bc6db02c61b5a36dc6db1c8205ac75746db82d205940b68e428daf059c0b28e7e816b02dc05580b51bc51b5627581568da7373c1f98ede8a77024c04885ec8a6b14ec33685348d9705e428646018c0209fa18fc0c316ea052c01c821f010213b418f46c580be0552361c4ef0ce11b061a183410c591af60b882fe8d7313a4202431f863e19c235ac44f08d11ace18d86708d630a2414a46ad8c1219c2354c2470c0a09f2352c0a103351a8e2e386708d4313b4338469f85a6059408a469b82f21a6a34ec4bb089e3fca34dc2531f811a5e1f980708d2b024404782fe8d1741b41f14685858a0c0a340c02506ed19fe2d191148cfb0a74344467b811e0c0a1c0c32d070115de12982fe867710942d0830c85830cf419d862c80df04bc03741238072052c091406f819601ba15dc2bb0c3e0b02063c057018d08de026857680df08dc03742a984760aa217ec04d05f919e602b91508cc700047da45ad8ca616b22d5c6530b5516a632985a889a7195426944cf8caa133a2aec6310ab9045602c811480e7015c03941f380b607ca08bc059022d0e06024838086ff01241bf438580920e120e7c047039d03b602280ec87a301741e8407180ae01c2325c62f0c950b5e32b82d689ab195426a44d18caa134216dc65705b50b6632b82d88c9f18bc32746519f2e3e522afc6310abd156631885588ab718c42ad46178efa1cb22fac77d0ea10fb63c683ec8bcb1e3438e45e18f1a1b6a2d2c78d0d790f5e3ba83d68b471e148a943d38f0a0f4a2d0c7010dfd167e38086f08b131c0436f456d8e021b4a289c7010d8513fe38086b089cb1d2c3a444cd8e961c8a264c74b0e29131e3a586c0898b1db43b144bd8eda1d6a24fc76d0e41120e3b6871288ff1db43a943dd8f2e0f7223ec7970eb911ee37b8768888f1bdc39444438e7e1d9a1eac78707a910ce3c38704884b1e5433143ef8f26198a1f6c78b0cc50f8e3c4866287c31e4433143df8f1e198a1eec76f0c2d0f6639c84e480171a1400543d78d02002a1eac67d00150f4e33c800a879f012c85f43c98caa43421cec0631fb107ee03181fa810f017c043408380be020a0e9c04b03a50e6e03283dc873301941f041d78096075a0eac04b03a9076602581d88407018c10141fd80c607f20ffc06303fd08060318200872f01341cb408180be020203fc05f00fd021602f8084823b018408e412180c204821cac04d0731)) (q (ReplayFast.packedGroup 6 0xea404f809b141a142c6c64b1b89de44b250dc09f0036286a506c3a7148e28344278a49813e026c2854a47813e026c28582f4941b0e7c5138a0c9053208c1bd8828946f28d46668caf0252332a51aca35196a04bc6824a358266049c6594a27803600342e3856506ed286e2e3839a941b118433847f390ce35d23f6c7f30fd921ce2e388728d531704354487584e60ca2435c04d10d60ea41d78e2c90d7013466d83a119b11fce21e87f281c7039c071868690cf0ea41d78f6290c71734338482783be078441383191e11213e0268da707523e22426c04d07523a1c07a8ee6909701340258d4d10933bc40f18f309077013402583a707663532417c04b1a9e3bcc0f18f32905707740ef8d6c904f397c6a080f51d7d209666780f319d5207667880f319a5206e0258d511cd203d4765480f8096203c67680ff1bf9203e02580f901e63342406c04b1a6203e472a4807900e20e4259881a900f12a4256881c90070134400c44f09391ffe6bc80f719e51ff63fe87ff19aa03bc67947ff9a461ff63fe80f501f637fa3fece1101e2391a3fdc0f51db51fd66808d2f01de338a3f8c81d0312203a3f7c0f501f6380a3f5c0df05351f960268e791aea03d476a47e383c2077c78047e18b9a1f6e3a582948fb3012c14482be8f9f077c785469782c605947f240cb8c4e18ac0de40a98162059c09784cb0d2e02a4065442f885e0e5a3e2c0a3012606823e1c093012217c23dcc3fd0f6f0ce41cd40cb819604bc08b46d99fe2074a2efc205041207f46ae447b82c60334076425d868e18b20f9c29d054a0c0c6c04069809215bc02e85a7035a01a40f986d920b211ec86f82690bbd01a612f825d00d2177a3dac3750acd1cd6387864e898b131439a47b38ef21d3c2ac47b1889e1eae322862c8f4716fc3d147a78a8615623d1c3510ab11e661fa84cd0ea91e5614680d905310db62ea85470b510d761ae836d004d1d4601d80868df3146c0e046ed8382089428d85968da73c9479c85a71e75070640681c1110d1aa60e1855e8d1716d4524459f84fa0ca2221c0d30535083e315829683831fec42580550fc207045a787c30886083c3b18848841f18bc04b805f00c6007403084dd02220a1c16f86571d4e371471f820f084a167c16c82a503a63a7a221c7e100aa2d3c3e1828705be017c03085af10ae1374088868b1b8a082c74d43f18ef2192a0e4c5c50ce107063f081c103920b7c3178657169e1ec426c864d0ef20fb42db87b6859713c420541c9969e1e8a0e0c05503921fac08881250a2202540458061038107263f084e1039218bc3f082df0cae170437c41c989c20b7c31786570df2019402f85af0b862d3443584ed06de10320e0c19d03063a4202ac88700aa07043f087fb0796110c04b801d03a60c4412a851b146e18e432b85e30b5e173c0e482e116ae138c26e8824839318e432b806500be01843da87ab0f6e192c2a187790efe1d3c34685590bfa0fc41f9879516ae0b2c0e445e380be018c113451b80be018c28d4443812e00740e9822500be018c3fa84430a3717341134443844a017c0318867044e089418c83110cae019402f80610b5e19bc2e78153105e21d43dc854305c2138c221847f0ab20d2c427811103921f3c5198a26888718bc1f043cb80be018c110423f897e11a2112c05f00c609cc11241c1910e1f8c02a87c5146e1e9c31c884b012e019402f8063003a01843ff865509ba074c0e088010cee139c33885af0b9e17342e487fd100a200c40383cd0a8608843258b5704aa0c4418c87790efe1d3c34685590bfa0d2c36983f3025607220e0ca370f4e1ffc26e805f00c604643c084e50442089c0c184b504e6173c291880708761ff202ac0551019046631c864a8133139c25c872880d7107c2f18069888642ca02acb4f00d2015404b801d03a608140318eed013201ac77b409980c2018c74b8097003a074c188883b0fdd015604b801d03a60814045806500be015403181c101320f2c7308d451e52376402281e31e461aa4188883b1e5a3c9c7618f2b083e08fc08c43cb812e017c03181df079633bc65d83111076355c68f82a502521e8a04cc06300c228d2035c1e11a6501a60348887169e025c00e81d3040a07b40358311107602620e4cdb11b7e0a946e3409989ae0b7c32b862f0fe21edc3ed809901a613b441585c300da109428981408133017c0308a1b141901ae034866d012e0254525805f062601ac431406980d20c6404c8863012e00740e9806300c23a7475281e11a15026618c8097003a074c031809903920f2c6a281e31e450f2e0ef81dd1aa9072604b801d03a6018c5a8409986260c6402f806b85a62d7410582071bc101a64438b4f109602643f2882705be195c1028a4700d21f64035811110921fac2708b5a80d70b7c32b80630f461ecc3dc863904be192c5ab8ecf0efe146c3a84069948e1f944138097003a074c032805f00aa018c33a86710b8e17143ed86ed03863bdc4268efd1ba23bb475b8e57045e1e8c3cc87ab078e0f2c034806b02ba03340e48686948f1f944138097003a074c102808b00c60c6c188827d0ce2171437681c30fdf2c6c42687a28ddb025c00e81d30dda1fba413c1ed0fb51f963f281ed104e218e5af8a46904f081404b808b00be018418d827d0ce2171c2e2882b0f6e209c43147e5812e) (q (ReplayFast.packedGroup 6 0x1c016831b0c12286a016c4f3005a14dc1cf84f3093207cc24888070a5313cc24c8d2d1b4233fc28c8481107112461d483ab1dd603d474441f3873e13cc24c804d00f2201c4268f8480f313cc24c804d1a4e36543cb8cf908ee20e2016c09b011a0c6403c4007873e027400381f3092214a400085df005a0ea41d283ab170a2de47bf8f710a7a3ee45138670970b119c7bf4b798a5200b4248859587560ea40258f4503c23d82016c00703e6124429485df009a10d401683b30827077c78c402d886a0134000839f013a010400d800d1eda3a1c7c283af016e3de4233853d1e3600b43388a270aca3ee41bb85951ebe0f941fd85cf080608bc7c18def08262e1242ec25503c2212a2efc6770ce6177c42e804d14363d741d98f5e90bb19cc33b83a90756286c7b045df8096177c1d483ab03c23d122efc1e1086914a624881f3000e0e7c026852916f22df42ef8d95086a364c1d68d851a762e1c33b8673143621725c3c04d1a76119c67c8d93013a010400d800d0a7a19c451385651f720ddc2ca8d6707ca0fec20185cf017a08bc6c88cc1082600c45c2c2110f9b1f3406345df96fa14a45bc839f013a012c2ef8d511b420e846c584671a822e1c29e8671144e3ee45c247cd81d21f325c3c04b1aa219dc3398a1b170b07746b645df96fa14a45bc839f00960e9c1d18d4f19fa362423c8d3f0bbe19dc3398a1b170707746b545df88ce027400d800d003214f43388a270aca3ee41bb85951ad6100c2e787cd0bbe33125bec04d1aea35e41d38d7696f717243384b79813e026c02686230c3212742874b6f96de0562116c04b045e08b46a24a0d8412084469948119082204413187cc8b2b29242ca4529809a369c6cb83a71b45124624880070a5228346d183a108ca363250dc09d011a0a02039d005000501a620a804116f2356402d82350b461a4c039859d0bfe286c3038d8f1b0e01a46b24073813e023400d800d0b961734041839b1a7232fc6c3820b07d201ca5bcc09d003207f45bbc5cd16e717242ce4b6f813e012c00d856b16cf00ac00a487f8b9621fa5b0cd9b07d63312506c1f30972027c04d850e90ff171c2ce4529892201340f98d97073e01342948525059219c469d804d009635345b4885d83ba359a41dc0df0f7d12460f9804d09220ebc1d28f871d0a14ac3cec0f51dc91246003849103e51b3e0258f3f03be3c5a31dcedd07523b82248c465009a12441d48f7b1d0214ac43f44919f023a0c29580f51dc107ce0f9885e89170e7c2ce433383be0cca21ac04d00963d0c41d8f4086673c6c1d98f18800f001c026805319b50aae0268cdb009638840ef8e1c800f014c1558ce303e610d42398ce10916124404c8b63009633446648b6119aa0e7c020879d10ba337c20a83330c762dc467280070ad21b3c669804b19a2077466746cf8c0a166a003c79d000e216231dc09b011a02ec05e8ccd0c76334a199ccc9013602340b4815d19ae2834666400799aa0cd45b1804b19a233245b081f700822dc40038ce5050a15d2155cce3073e0aac40384c119c10aae0258cd11992335404f804116ce333466f886b082a02ec422837b06660cd4155805700ba32bc3dc8cdc866b012c668809d011a08f411d822f19ca335c8768cd28557057485986cf05550cce0258cd1034e333a155c0eb039d001e8259047070a001c19a83330d120aac5b74b718ade08f48259047070a001c19a83330d120aac1518b6f8c920f743bb4b678a56291e6708435874e337a0f9c511050610d466f8511050610d40f98d3e9007150c2d9855a83e710d40f944c98c4e186c24e44a589921e020f9c283013a026c0258d4f19fa291c6d084b1094a210c401864503e61fda523c283073e291c232846316ce35ac5b486ad16db16742cd8b6b8a92159a5b4c09d011a181c2ce85cd04f92d9e0258b5d83ba353a21ac283009610d45ae846516ce2da41d281df1e7d2da6026804b03be3d025b3c28316ce0e940268f1896cf10d45ae846505063c5a5b2c5410ab12d765ae83ab0506012c5afcf1d03be3d125aec4b3050601347c24a498c82200a427c717105910d61418434905b026c21fc08d034110d60258e2303be387a1e8c3a51ecd0a0e02683d1050635d41d988671eda10d42328e26886b0f4402682831aea03c473c4283850629241d9839f013e026c260850d109d0a0e52483af07660f4421a8437087e10f41cf804d08e60a0c416884d08ca3a0443fc0f51db920b6523809b011a0134025801b001a06740d08145029a0c74189882d0ce221941bb8e811e7a21ce7ba82a91d6120b633885cb0b8a20b2141ca49075e0ecc1e8843d073e291c04d808d009a0a0c43f819d03420c745ae80f11d0e3a0422c887296bb0f4452483b3050621fc04d808d03420c740ce83af087a0e7c523804d10d638cc718848b10e721cc2778b518aca19c2141c0fb01ea0a0a43fc04d1c9603c470a4873948e026c046801b001a06740d084ef063a11bc338837710cb16bc2e3887310fe21942a187b30c9d29261e8804d1492365a5a6c5cf00fa103a1e8c43d07a22202506c3130341202e18e867087a310fc21a83a707522834301839f10150be617c83d09017027c04d804b0082006c2858da71aa634046d5823d169a346402c8163060e43c42b58d9f101611cc2604b4d802e026c7fd4a0d8742) (ReplayFast.packedGroup 6 0xc744164385873e019c0f98d1b0452348410887d3086e1f2a199cd1b03e6077469043018036027c2b542ab8f0a148a13fc27f21bd02f600380f1017a03cc00340bd80d202f46c583a11b4102f600380ef1a5a012c6a882f30166034c04d808d1b4202f40ce81a1063a0c4c6c182a50d860e7c025866f144e11ac3f6861d0c560b0a05ec00701a602cc0778d2d013e026c27380bd063a14cc394850e817b0e7c2738069000e034c05980ef1a5a368420a804b1aa2027404d808d0082006c006819b024a0aac3358307144e15946b6846b0e520ddc11780bd1f620f942018811198e03a402b802f20a50aae03482f30ce214b424c85df1b4d0aa65a883768167110c003406980d202cc026804b0f9e3cda059c069055602cc154426384c60b8c18740b386320134164809d1f721824180882d0a5e02ca180c04d06650aae03482ab0096013476481df1d790a0e2888282855701a407d800685532174026884b0153077c7824069809a33e40038d7500d202a40778d268507146414140af826602ba13fc05b035a0f52057c0ad00e102a602680a91b2a33e4064827f1b2620b40268cf9062635fc0b4804b1a9a0c646b3822f054a02bc05e82ab0d120aa402b8d13028e3302155c04d013e026c20b850b1b2d09fe0268cf9019202a46ca80af0592027427581970a6214ac6c98d9704fe1e6c15580b31acd0aae0268cf902d6105c0258d4d013a026c11780bd0d120a7415283011afd09fe02680a909723652059c3070ce102be025804d1a9a33e404d808d002e02cc0cd8d9706320c4c6b38d7f1b2602f420b82a9023a344a054c04d01e633e2034c007009a33e403480f31b2901a60268d9300d2001c67c8d7505920e7c07580ef01d2349c29785310a56365c3388b77082e012c0268d4d013a023413f80a9045e08ec11e8d670f1e18046cc40a98556012c0268d4d013a010400c904b210a02a405742ab813a013400c805b015d09fe04e808d009a003405880bd1982359c04185c7063209fa054c1ad046a0e7c0e785690b3617142cc4035806a02a20b0c62708dd02ee32484a5076d01a6239804d073e201c2608d94805b13b4227846e800f02ec1558069000e01341c285ef005a364c28c885e805b02ec1558663005a0e7c00384f3009a01a4260845b094219043cb83850bde11cc0b084a300961084392879f074214646a58d8f0ade21623cfc04b0082353c5bf8b811b4a15bc42c886d0f3e061c5b84797813e02742f845ef809a104e6928d2b0742349a1c2c2ab0176198c04d8069011a037c0ce4123998a0e8465f4069855602ec0168007013a026c02680410032104c3cb87b909ce01a41648d851a4e33e466d810b02d6364c0918417198200cc05883f3060e359c11780c7040a0824057c1fd1ab501a6273839f013616540578cd919ee34940b5810b1b12048c65f80b100d200c469c40af865a0e842ca842109ce027c04e809b0082198c3928d2b02d612040858123198a0c1c6b580af21e20e142b4856f1b4a17fc2f743078c0e3ee2057c057045e02bc18347b9855602ec0268d751ae60e846bb47978176001c1cf84e702fa13cc29c866b0ce62db227fc22f09fd1c9667b86cf874233f2331c86b19bd1656279809f0136013400d80170c461864115856b1ff612842408663106d13fe11a8d5488270aac05d804d009610066a68d4b0742353a155c04d00960aac20083af1e8210041d782ab009a104a200c2ab000202ec0168007073e01347b18e2d080213fc76e852f0a6219c4026804b1e7a2da40f08f5889ff013407a8e80880301347bb8417016e3a041cf84c108e6100423ac0f50c751006026804b1e7a3a0404d808d03420674189814510e50cd63bf864e829b053442742ab87520e9436780bb80a600b41cf83350982003400d80bb06ee159423281f708c20aac00384f319921204200867309fe14e2200c823108210e466f4335800e13cc026802d08b2128430f8465053102ee0168465017505860b0816b19d107ce5b4841c817702ec0fb8007055610840f9802d0096337c7018e2302d60cd46d78401080610740f08e24883b1acc3568a1a866b07dc1cf83e5005202ac19a8e2516d21184359804b1c4602740468041143609e430282051c6e08f406343358096078471140bb86de0aac1d481f3005a001c664848107ca10841cf84750a52118419a8cc902d607dc04f80410b2a289c27f8ccd01761114392841d0b46337402b87b9195d13fe251817d109e12e4421810909fe1e0c327459590b612e44204475805a11840f982ab075207dc1a584a3000e026c04685110a3210f44328ccd10160682155c475055514a62f9859c88ef07b47c9447588ca00b221ac4f5108907ce016804d08ca335471383a91c5101e631b8648805b00b4003804d03e6139c0a6847500f20cce199843488eb139c0a6847507560e9c1d184671b1111d6025852907522d7a0a6c09b011a05340ce402d800e012c016859508ea35b46a881dd1a8111d623b84f308ea12643cb4477809a13cc24c8d9519f211dc3cbc4b7108516560268595086a1e5c1d981e11eb91e5e026843503c23d7a2efc481108914de04f809d003615ac248c7d1001107ce02681f3092238c41d98e2e89230eac1d48e3483e701345238cda805b00b40268b7d03e60eac1d48f7083e73db41d98f6a805b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2a4fac6390c6a27d25d7c0df09de2eb6237862b05312ea62548984952f12bc25b8a968d8b01843624ba78a9a06f25d2c0a5012609f25d1cfd109412e8631b863913b12b5e1f1872f1f411ede1b787b692f32b5c2da85b712f12b5e4d485c315b1289e2598a26934f269c2da85b712ed269e4d385c315ad2e7e22484688e67195458f46178e66185c7ed4b9d86720e625ccc6170e652e5e01c807e972b137c26c8ab89217138426c890a9727112c2674b918c8615443164b8f8072030403f4b8d971a2c3c26e8916971b1364270890e9717014c0844b898c4e18745c448d591aa136446b4b8983a2162a383c62f0e0d2e1e1a58b6e970b3ea43244ad38c6a2b4a2aec34b0ab92e0e320862c970316cc2db889896ff2dfc47c84df122d2dfe27184e1158d2b0656084df09c223ca5becb7d14ba138c46b4b7d89be13844684ac19582138c4894b7796ee2b245bcc4e312312dde26f84e111f52dc659484df15a11ece2e487b296df16cc3c687a696d317041f64849909219225afc871054d2d462a68566969b070c7d54b39926e03ac4c34ad589d214ca565c37b095619243bf84bd0ae1291e2a086351f55289e0c482aa941b190c15f497381861a9413c487f830242a212ec34504b921ce2d9887290e30294049887090eb21d42e085bf12e521d64ce85c3159521ce2db85b512e121c613c885a8dbb1b7410b486d830a0cea435c255044521962da85b3158121762da85b311e5216e215860a90b316fc034484f94e23e3c536484d9f92156a425c2530c1521263bc87311f1d177e04880930bbd21060c188d88e8b1d14324471589da0dc438a48398ec217d43d3483785d61ee2416c00710411cde39b82da8f3718dc3cd47198e621c62414c3670f1d208e86c86488deb16cc37a4811868e15aa1f8c6530a8e18d43b883f08bbf080c012856a86db18d42ef836c90171394291480787da1de432747ed81d63f8a22bc4570c591e4e3c98d788fa716cc53947418e5e1d023e8c6730a711f3e00c809d04051f363a2864e8f970d9c2b347b98e1e3e6a1b9c3730acd1ece139839c8f531de4324479f800e1ea23cdc4a70e0d10762ca841c88870b8422146ff8b761bfa11fc4e7047d1e5e0bb811c815f00bc057478f89e22d3233cc67510e915762d9855c86db16c41b640ab815619e23c4c0011f89198e02c805d17f63f445fc805b17de436c5f590f91806188430c86628cfb0484011900b014615ac0ba80088b2b006404e8203002e026c7fd90110456043c066804d0592006c04f856b002a106c5b7804b054208bc2ca82f50a1e11cc0b1800920ca02e433e83028c9b18bc32647859ea63d441d28d5c8e4b19bc33585ee8e031c0469e81e11e0d1c060ee81df1ad1198e2b7858b10e11806216848f0dbd17be25f85328bd712ec23445e9838617043b34243848607622efc7010c9114c62fe87890c9d14b618c827e8a5710c427fc1790a15132e16e82e111a5129648382e1145d125624a84a50b7616e456544a5892a2ce42df8ad4892b16c42da85b31599122e273846a883319143218394818f12547fc40b181621064063444389ba3fb2210c62d0582100e2a88026873b19d430543858afa10ba199c1b3073902a642481e101510a0e13c85c9050109fe061819b034209e4140814789d619cc5bd41238bd202942f540bd807601fa059c5bf0ab101a631a85410f66192a003c069017a001c05983ab07523a22059ccff074e33f2003c0bd016601a40258007028e048c6768ce9105a0c6467881f383ba33aa091c22b073e006c00683a903e6048c7278377084209fa0f9c3a903e6026c04684f1033a393a0f9c39f075208ac0258e6703e639740ee8e72828f02f403482830752051a141c0bd000e33f4141885e860f07840f18e54800f02f4034839f0246122c00380b3017a139c11580d30ce219dc116c2c702d70a2414c41478096399c0ef8e5c82471c941d283a91d050326276846e817b001c0788069000e03bc06480b3017a08b4069809902d6139c2f7852b06660e846c68481060e20dc1d0809f011a006c00688230736361c1f484cb024634440a38080866714ac04f809b0036005c6d18d89090220dc18388230736366c26583eb1a2a048c0a3811c860f0e7c43f810a845b0e7c26080d301360234227846f09de06742f740c9800e03bc00380f1073e02cc0b580bd019234fc0258d4f08c207cc5c1416b8a6e0a7a064c00701de01a41d4839f017a02cc064816b045a0a7c23084428553077468e422d8136023400d800d0a6e20b40ce8421045a0ddc13fc46116a108b618c8537009613c43388403197232f40ee8cb682d701a41cf80bd0166139c0b58531091614dc338416b873e139c1d4804b1a3a0a7c19940c980d20ea41cf80bd000e032405980d300ce00bc2308301070a02640b58d2907d208b47eb8fbf144e1672116c29f009634741cf801b001a0ddc41485650b1a346c0ee8d210d66286a0b5c461073e006c00685370a620aa429580b100ce10541d4809d00320f947df85cf03fa015c04e804b00820c1c1168d471ade35a46aa84ff02d60cc413f422d808208b450687cc870b11841cf83850a6e1084338848b944e15942ce438588c20ea41cf801b001a0a7c24583770aca0e12245c067073e3f5c2058a270915110e0f98d21009634740ee8d1a8843) (ReplayFast.packedGroup 6 0x380209dc13302fa19dc273853d08ca07dc338817d0cee139c29e8465026604e409d8c6b16c619dc273853d097231c431c8637058a2782638c5af0cee139c29e84a30e0d31a608e8bab801e31a25b1cb6301ea2eaa637ce0d1c1e0ea466542d9850e0b62636c93500da274a635c17d0ff931a60118376849306cc12481d2884f109c19f807498cf319c53d818311c1319e0c481811231319619c8bb498c7011402382b098c319ac1114c5f8b92088a128c25103b11d2627a874898bb139c33985ee943b16e43188a1d0c1e18344264c5b81be3faa62cc62b0c3e126a62bc4ed081d31561628fea98a71374628c2e107d9313e16286b0989b09cc625c675064d106e31784e305ca201a1bfc2e105550cc620d833106fd312607a8e5e8feb013472884811dcd03c63fa80f11c3603d470340f181e203ec72947fb9cfa1fec6bd4c4782220f22622c04b057f18a430d82be98870a1c17582ac98831d7c2d581eb044530fe316845b053130f6321858a97ab06e410148e989b223a22d5c5b30b551e9e2768bd486e7173c1b947278b661e9a37fc5cb0e4d1a5e26f86fe8a6f3f4400440e3808a038a0a6c5370299042e29b810a80d70174035440982b61a5a203c4090cde101a5b4c63116d130e626d83de8e1f1c3c3254bc59c5635e40788e7a84db08a4113826d0405115e05080a30bd9103602f806508190a4614884568f9f03ec0778cf08dab406400446ad832e1b52137c17905fd054e35685c502a6089c28d826f0f9e30123cdc4df0f35179e2f3820282df05bc7fd4bbd977a2a2a5d4c2a70011115622a834884df171411382290ace09bc2a6820296bf19145e248718f86182a301c227045209bc101443f85121dca10ac1ed0429068e5d4899882a716342e2843f0ce6054c356860303463efc1b088710ad5180e2e2843f0ce613bc0a98b5f0c050ede02983b69863056461881da8c07171433986031872182a362c36f081d10fe0a984ef0d5a171406f86c502aa055c0b7843f180a11bc3138566980b0dd46024c3b86c611442374c398c121e1c0048670985b01946164c37986e3d246f2820b1e1130de61b82070422377a61bcdd704123bfa039c159001201cc1184c358116025c13c4c33848207fa617c0a5185d1e1e34a8786985f024c13c41538d5a171461586750b8a13bc3388c2f02a530c680a907d205530be31082310e4e2fcc00483170d9b01cc0ac41538ce218842b3859502a6055c03086cd019e426c01e8009185b0ce40134bf38732152c5f94c299852386467080f51c0930ae13982288d5b1ab433a85c509de037c85a86709853309c67f80fb1ca1309e07780f11a5930963e1839c984719d41398223064e3086125820280e7405403946cd804a00847fd86cd0146307e2b5800897630b8c5d84bdd811e2f7224bc753176a125a60cc2530be130462168396981f30444d74bbd94a60bac4ff46ad8b8a1ab42b3854d0c52306402f882d177a303a60ec62f100d1eae14487aa983735ac7ad83a51eb9306635685c5182b152c2b34c0d8c860a4431646ad8d5a081401d805f06de3032609c33718112ff626f8a268fc72ff469b87e31ddd2a5e25a8a9698232d240f68a5288af191422b4c0f8532035606a8026981b26d40468c048d5b1ab401d805f0f923012604c28b051a009a602c36318090a4614782908c07180c3db867087e318bc1f84bff9336263c27a898697fb2ffc5fe42918522009a3dbcff700111ab601d805f0d5a0ce43db809f180b037c60146ad9812037c27785c5180a1ab2605c4df180d30262e28363044600ec02f80df0f9e300a603c4370a4530160049019218e0542601c79505320a2c0134c0195920f345884bff83c607746a4443590be10d442a472389d61c8a116c22d05352ff679787e31ac12fee1488298829f053c3384bf980fa0b2a5fbc6370c6a2bf25fac07d044d2fce19c856697e313ac25186771fbd2fbe7418cf707523a025f6c5430f452fae31b8b0497d313ac1b28ff308e211445f4866b081e10140a58fc30a692fa6275853d0a66052c7e184068f93001c3e44be79df23c4c2d38f0c97cb0cdc1ca4be381d639ea5f0c34b00d12e66275853c84332e6410c4bdf858e0a525eec0930a1d2f6e277846a97b312bc57644c5898a3e823cdc62f0f352e8e5e38ba2958b136c5624ad78ca6136c56b4bd78c8218b4201c54f08052f562e3836508092f4e5c88026973f0d2c5cf4bd186be11ba5a6c5430b662d3219ac3350ab52f3e2d98bce890b12ec394447f8896121219ac47f066920e641c85aa96ab070c5aa864e979f19245aacfa916a9121631f80eb090913461638296890b13d424284d081670f9c059484789b212a44238f8e979b2c841e48b048b57150c2d54bcb8ca63f243d34b998b121d5a43ac5470c7a17540e68572890b2e64242425d885609742b5487390e621d230bc44b0c2d25560e189548c2f13d430b83c897931b0403a450b89361274216850a8e332e647c744cf89b21c642674bc788520a9a5e2c4550c592f0e7cd89ee9783097c2984bbf878a10125dec0db053126564ca803b02a92eee22584f51fb5289e21b8a26977319ac1944bb78ca62d225dac4290735002e819800a932b05440aa80bf01051dbe2a4876e8e67194c399496f932a16d42db896e932b2b142e189949767097c10a4bb184b6)) (q (ReplayFast.packedGroup 6 0x20cc41a82ab0b661d2c56842ab89da118c26b84a3041a1c1c1708a24841b128c31c89d5183a0b9462a8a6083cf13b441a88330e9504e6399846309ae128c0f384370272083458a826b90aa215c3a541e78b6a139c26b866d0cde079c21c8b3304d62ca42a183510f461d343aa847d099a16a41fc85d300da182c4cd8273083629ea135c4e710c2217c3a541e78b6a079a106c5b51931079e273886110be135c0f383f506a21d2c59441e78c5e1c7c24f877b07c20b9453d8c55178504e639984d7094610dc2da862f03ce0fdc10686110c921c1c3c08139101508362da820d055604a456b420d827204c429187411f41079e2da862f0e3e1c6c24f877b0e5e1d1c1f086490a4604ac3088fa0815b1ccc27684e709ae246447d8927122216d41e680ad123a150c0f388eb086e0d443cc41e789ce24b427688fb12220f340f38918815b139c49684ed11f624441e68919015a23ac0f3c4bb0ab6241a056c92d0c5e139c27688fb12220f342da87bd0f82246423084d70cde128c21b84cf09f213dc029864f100e1de43bf87810bca1d7c368848309ca0fdc1dc8523015a06240f38b6b1241079e1b685470b5216b42ee856f041a09ac0f34c9986a2150c3ccc7990f451d2e3378c990e960a62424cc09183e18b22adc4a70c6e2122154c55b055234840ef8ec48553078c154455b9d72346c0f08eb4843308642ad4cb38cae0b843834caf887617e2656c347073132a62e386731f45329e17581810e1d0dc61b880c8994b184c7d54ca38cda103a39ac1810e690cd631a8b190c72279c1448c4f14e20a640698335122206041728ca30c9e1e043c1868f0b420424187805304ce2a6c2c88b20994718d458c863715d618cc25b8a9b071e31b22b6c64f02061a3c3c043358c6e1e2c57541e98386170412d855b066a1d5c2d0856d215204040f44745867215aa28fc2e505ba22fa267c4d9099e147c3088744994313d44234bc5978a32846ff80ff19e5328607c80f319a9327e1398322993b324c1d78d949913199c2b3415f82be322264dc44f0d8d32661b1837508ce300a36ec2e70b8601b427186dc83ef0d940fb4c978b9a159a64ac2e316d12fe607082989713173c5fc47ff87fa2e72386c33707150e067f881d4866310541d0838081db03b438683308d570a3c5c48b90839f073c355847a8af710a43ff4195832a12822bac57b0ae9324e6498d8b07523dfa649c3a1074a3682217c44f085d32464f98a8105d62912647c493091a18b2646c961191724dc175894c8a2b393c28a8e5299133b6469180f91c8d321e07c80ff020237e2104c2090416081c6dc42099b6a082472c4c858c8a126a641c58b0b3132067638e6501ea352263fc1d5058522e652d82e505ba22e263ec657143d31ee17182e5111d31e62da8ad69707113c5c14c778876148a63ac5cb18e920167cd8fe11f250186032805f00c601840368ddd1b820f3408888048ecb19cc3b2472d897e1cb263ac4ed06de1032639c369088131c625f848a98df025c04a82fe972b2e546378cb7040e32f2637c209041634d2636c44f097212725caccbb1a6608446aa416189da0dbc0b086fe970b194c2da84e307d92c365c2872694632c3451884e1117d2c3626e84d9118129be48884e11621235646a84e109ba29ba562cb95158a2c323dac5cd0f6931ae1138c6981820202485c90b122a13745864c658ca616c43834c4985ce13841f64bcba03a1c0a5b1c5b317951c3e31c870e95cb190c161442f8942126c25d842e942f07b416d486b85ba0bac7c9830b03d621aa0dac24f03a606d414a4a13849e1b623ffc3450ad5085616f82148d03004434047ef8072021a3e7c3cf05160a52364c0d304591b1e276836f08d10a4614880268d33010c34c469b8cce088c0394699808a012467c46158c6e13d47e945f7983e0ce400445eb8132139c25c8529807a11a2223c44b15c91116277846e8883113c2f543fb83da284c1e68a168573093410141f789da11c2099c615090d04be099812f024e3732099cdc902663a52037c1ad00dd062e12985ec82bf1ffc08080f51cf504ee33b80fb89ce14f2077c0ef020203d473a40ef81de33c2057c0af02023122077c0f71ad902be6a080f719d501c60ec81d505723fc2017c17d005e19dc27384650a7900be0be867709ce14f40fb813b01de03ec2948601015a019c0be8677060a144467e822b19f21ff420a802f02be056c67a8ce70622018406287cf00e233ec1f480af0d32111c2208445000e17dc34d8d0280e30fec632402f805e02b40c586c720c201c41f283e918ca33ea294c17d0cee139c29c40fb81f607de0be813b0cee139c29e84bf0fde014c27380ad027605f433b853d097e14e430083050a22337c66d8415199205740c586c718d641840fb852907ca0fa46328cdc8a531b242238529088907de0fb85650d66333c03b8cd28fdf019c35688ea8467057c720417f8cfa043a0bbc6390c6e272209dc17d0cee139c29e84bf02762aa4273817d0cee14f425f846516c614e4300813302520494637817702fe17342e78c6882ff05f433b84e70a7a14e43008465097e12e409d8b63026602b402b830502fe31ac3f78cdb19be332402484150aca16742f985c70bfe181c6368ce519a601b4119826a98db2abc07582c518d92d8e09981f70de11fbe07a87ef0752) (ReplayFast.packedGroup 6 0xa7415290131ac503b60668163009a359c00380ed06021c023fdc09d0202165404d80ff04fe0aec046819b028a20640268d3b1a6a341c23c826504ae01640b180cd058e0a7434484151a7d03fe2ca809d0136203c07f827f103a077441240ff81fe03e40ef8dfa820303cc02582a901de040407b80af03ba33b2079c0f3105a1cb450d40f3905a0aec40c809b011a0134025885f034206243fd80f30552286c30383c308ce10723fdc81910be062404d808d034234b440d81df1d7d1f9e02587e501f23c240ef8f348fcb012c72c81df1cc51f665ca8c3701f208223dcc1810f711eb6410859110dd03ce6438ce901e63332365c04b03c607746a845fb8c6a16c42ea85fa8903195461c42bb905a026c04682bb0342066c25f80df17890aee4168819013e026c0af87fd0fca12ec25f80df10be062472382bb1086120428687fa8577217c0c48e4702be128c3f2804b1902027c63b87e705761f6417486330c921b2c3c187fb0b42120418682e50f591f9e5e586490f0213943f387a109023fba63bc0eb054a1eb417287b8841f037c107844498bf012c3f14c538ce6182a2f7c4e70bdd31462738532989713741fb4c3180960b1c1448ae49857078c6a8472d89ce1cb25e5c6370c721f9a5b5c2df05c222825afc2df05c2223a544c24b172124be49782e7114902ae1f480aa842b162410a403387e600cc1d08357865a0cc45e583568a6b2a244d6451797ba14d228ac25b04ce26aa21fc63716d5015e02d805700ba3772211c4bf09ce11c21a2cb0504ce29b2024c32d00910a465af8290809301242119048846713cc11985170a2908ce74485191ca105a61a2843e82cb14f40b9853282b7056c0b1815d02d23a4a0adc23302b605947244233846638e25e0cbc1119913262648fbc84330b8c2e0825b0386086205ec40b017a10123d1c5410f451b1e36386270dfd309e31885b907ed2d8e3188b628dd30bac3748bc2984712cc5c54c13887617f2603c549192d212e07b8cc8848b0bfc122884a980316ec2dc8ad0899330442644bc1978223825f4c44f0eb921b6270886c97c7195c60e4bd39696099c5454bd1850208825e1c2eb05b12f0617588b494ef16cc56c47d38fa629da5d9c189030223021dec3bd0acd222e4458a77030224523f8c0070fe12e66467818911cd2e4630f86250c562f52068c0d102412dae31c89e08d4713b43514ad78c7e27fa56ac63715d502b627780ac842b16dc10a444789b6111a565c4bf17d12b262768bd0946b408461846b98b8e1ae2513c27318bd1cfe25d873e91d317246154139829604e22f5c44f0bd523762e48c228c071724301414d8c6e2b2a085c14d0a5e042a41cc5bd17811f060798c268db716cc41c428f851e2e4205fc0bf0db50ff601d833907fa0dda1d1c7c119260eac1d383a31b111f063e088dd07620eb46c948dd9eee0ecc6c247c18f823de23f9c7f31ed522de3398ad49117060c0c488dc8f9b12d43e68fee90fb137c63b486185d621522b6c0eb0ad901e685d80788e9313bc22043c9879204ac3a448578b7632ba42ac2870d5d1a1e33b8b988bf717ec32540e981d20394343484785ce16f41ef4835895e2f8a419c2e507bd202e0e18cb6900f19cc27485388f8332747c247bd8cea327a3cdc5bd17651e66590811112551da65a28b4b0baa2d223a2c59302a5084602d9090841308441048db68e830734394c0eb05611c7e122827d011e1da238ec2fb1ea91c6e227872908d200f41bb833709391a9632b82870ee1010e0228043020d1a7e25380788bbb2aa454e84a71531174e7ee8c4a886310c460c42518afe09422d6c5ad111a0b7444545ad85c60b7c45b45a985ce0b944ab44f985ce0b844a544f788521d12267c04d182513366c483e91b0d084603382091cae08447364029805200c40198d38893f1b041c5441b81221a921fcc0bf01090fde32b8c5087eb0f6c1e143e185d6296a005c0590352002c34f43b987be184c2ac436d851210fc5e942ab8b7e16d459e426b8e26325a106c2e10e3a110a0f3cee91d6604a46f84139817e02ce01c8080815b13b4059813915be02b41e68b22815b13b405981e715be02b4230846309ce2c1c4438883166a12ec5548437041a3f341538f7d06a21d2c5a0420d966a060c554826b041a0a9a135cb3503063ba2106c0a301263f441cc80230026385c7708ee5023a02041d28a3483cf02cc2768adf09ce04e405980ad16460f3459a84f50306211a09ccb49016702b4399846309da139c26b862f01662cc443c8ad9163e21f40c181390e86293c62985bf0e962cf209cc4a3180e1d2455384bb160102ce056873308c613b426b8139016609ac0f38ad10b660832135c4a30c9213b439980b308c62afc317877903ce2b442d98c53144902ce1e685b509ce13b4600862f08c6135c25180b313ce315453882e5144e1e6c1dc40b3879a135c27384ed1802060c32687790f0209ac3a784e5162a148c2a180b28273139c27680ad02720aac2da873309ae128c1b68a9d09762bcc31b870709ce0b84520436d815a04e439984e709da0aac2da84d709460db41f084bb094a30721f0c4a308c616d41f08639139a315420d8a5a87c3135c6598a1e87732a6c25d8aea86db060c2da84d70c6e23a46598a3a85572afc5648a9509762ac40c188e882731ccc23184ed0272))) (q (q (ReplayFast.packedGroup 6 0x23ac3dc8a5a8107026c041862f143e2a844e68aa70c72150c32487790d4a112427780df08de0d2c586409b891616744e68a1f15422a9c04d82e917e2131204dc19708f2313412a896b0386026a245c3e10932273213cc0df04f2122a24cca1f14b6126454e84b505ba062441b4499943e13142578498898b0a1c34880eb09331e2c54c447f84f211aa23cc6772145114e50f82e111d510d60cb868687c310d44dd843507c2280221aca1f05d6273220ac1ed082910860dc8200883b1b0411b44098222112c2044415879a112c088873709a901e62538078881313143454403895e285207cc20901f22e521f4c11108fd0e6e227823286db13742718a8e86bb136c47143158126028c0cd421f82ae00ec10f40af815e0c5475f80f91c890c560578d1a81eb03d40ef8eba860f36ec72d820b1cdd0bc6178830186020fa41f38de686033d941f98de88097012c5b083e707e6330a178cdeb1ede0fac7b342bb894603fe27780fe852312bc546427f89b2185213cc0df0c561342135c63716ad08660368218800f001c1484265800e09aa12bc007080508ce0038bd6842b001c3a541f3800e21220e5c00706d9068600385d282db001c6064163800e1c4a0aac0071859052e0038c08828f001c6024145800e300a09dc007084104be003835c814f001c0534117800e1df2081c0070dc103ce0038fdc804f001c01340f1800e114a077c2e503020c3a03cc4f500f1035663d88cf05ce253a044c28717860bac3488409061a0334096811701120f6204fc5c10b66259a04dc09b100502762e78bf4813708543ab408d895e2a62041c4b51539013600380db01a9012e2668cbe806b0e9479f401b89c2287200cc4af0ad9005e2e5818e801b19dc82b4007905a001c04e801910be013434f878109ca1a3c25380830096135c42f809f0136023400d8017001a13b427780810736067408e87af0fd2060c7f780eb0fea040c6d98e4d1c72148c2308035025d012e34f878109ca1ddc39584a709ea112c7f78fdb09de1e82003c09d08e60134041801910be001c04f809b00961fdc25480eb10a2141c27a8d011d1a39f473581e108c639dc18c80f0813b220c02680830032217c42287f90c9a1e04272809d09e612ec24c409d896a3fbc27787be809b001c62a808308c6119c0264083811a006404d8083013a083c0ce844110be027c04d850d027603ca04ec08300320f0404d808d02be03fc0ce404d809a0f0a041c083013a006404d808d01de0f040a28baf0339051604d809f0a1a217c21a814501e2060c41d40ef811a006404d80ff033a020c04e885f013e143407740ff81be1c2c315846a81df001c16280ff0ff208cc07580ef096a210a07fc04b028a03fc78f8da703be3d1a0a2c04b1d8234bc0ef8ecc81ff147407b8e8a813b12ec07f4083800e00642ca86750e2e2dec30385c7001a02340418007058a027404d808d028a037c0ce8a4a828b001c04e809b011a005c1818ffb064e05540ce413b809604ec0ef8c8082773aec78885191e1d03ce6918d7b0a3235da073c0e702da1a42077c0f301dd049618a86708217171c38b4059850e072c17882ac8033016400c85c90b2a1d9200cc4e700b2001c33b8595013a0234026801b001a00643388ca90392020c0fe85910c0e154c62f84bf07860d2c020829308be18b431987d90fba1f545b787d68083010414c4059800e01641628059000e19dc2ca812509ce19c42e6810a824b0274046804b0289042e622809f013a013402585ed187a165a02cc0590ff104062718b5680b312fc02c813b000d016602c8125000e1654046804d032e14241e1834b0aca0404421883d0c72192c7d4810a81df012c15480ef0d9602ba079c00706320c4440d882719fe0a946c1405981e6001c33b84e700b20c6429e405981d6012c02c83070fc901660258058824b001c33b85ee81e712fc44180070cee165404e808d009603cc2738671020204643bc874f024a17340a2c27d0fc50496026883d02160d2c1e1410b8e4e20fa080c4e701ff31cc524859681e7012c0758e6519e6077c72d40ed874a3b9203bc5f50d7d0106315848a800f001c15d8c31013a026c17f4007808220640768599000e062425f885e800f220c03b800701e618d43d640f38082128c03b80f30b9220642ca80ff04aa182441182e505ba1b0c3d240ff8136023402580ff03360aa207fc07701e6165404d808d0096051c0d082a881e701040768599013a026c046804b04f203cc15484bf034103ce40c818910be010407684bf0b3103b603b80410946001c40c85950b26171440f864f0f06168407687c9215206043f887230f3d03b615d80410b261714025822d021603b41548463083903b640c859503021fc40a3879e80ef21bc440881904ce220c2fd88788083010415d8595013a026c03b8d410d9603b46b6407780ee0aec2ca809d013607843f380ed8a5a03ca03bc0410b2a027404d804b10363bd413f86cb1e6901062ca809d0136040413f80410fce07840f1880c808302740808595013609fc025804100b333c40f98cec808302740808595013603fc13f808d0336052c0a2812510320134025804101da351c6a68d0919722034132825700b2058c03b86930b46105441740ed813a04042ca809b01fe09fc046819b028a0aec02687fb03ba359c686847901da) (ReplayFast.packedGroup 6 0x412151c6390a8e17541f882a30ae50bb617282dd1149098617282e31111081e4bf84771455020e329895311a6299c04184dd14c5053637f8c750c9a0582099c7d511dd010e01781330086220452240438ed619243bc87810d1e1e0c2d081330c5e0b945c286530ebe1d3c40185b3069a0fb426e870505ca060439a830f00860bbc17682f9191901ae17281810e6a0c3c02182ef05da098410386f500d616aa099c8e10ed619243bc841f005e2e0432487770e561b8c3bc874f02661e8c43041338f32151c32985110dd618bc1f6812d117a0dec075814d0266122424385db05de130c27e873b07b1107e375889b08ee231217cc261040e1bd42d5841f05f121be43788a690c3240446c886111851f4e3e9814284cb1e541328c970c522fe2420c8790302210453943718c560dc230ac5490c29227631b8ad68cb3183432c427f894e09fa0a3c147175d223e2288ac89107199c1c1c2290706089a074c04501d10ee631883b8841b195c106488185ba329a32cc6591949151628d821484cb146c132434d869a15142ac47d3911616cc43c818110821f4a43cc8d90312244a437c189115914b629682e705be231a42ac2e1111114b64a382e11139132e265852d10a900b625b866105ca0b745d988c1114a193c31c8781161a1a3c272834b06a2148c42183af005a034c084485190a212bc43745a98b52235a437c95305ce234a436c9b105c2229a42fc8d705c2282242ac4cb1409147e17282dd1182229445e8bbb0a3d00660c18018828f2d3c0a3485185c60b94257889290930b9416e84af1179210e4218a0305c22342422c2e505ba231a421c2e505ba22ea41fc5c90ec920763208629103a052a41ec92713f22a146538a4e900b18ac149880490772e8c0044837958a1c9c5b847fb8ff623d241ac733183920be22f862c905b1fdc11f45eb889e02642f580d90465209e4ea84e31169206e187881b0615209647084e314c1022627084dd09c60222411c18100322c12410cb4f103f2ebc3d2870a903b0e442c5481b83022f0240cca6f09b2137448c480f89b21384484480d8c5620165648370900322bc26e89e28ffb2d6c4f4437185160f841b8814a826703ac09986ae8ff713742718ab88ff330745ab84b517411fde1b5835b07c203c463847f5887e2d5a096c6bb17860bac41b812d10aa224a1b6c64f0ef21d3c3bd862f183a0ee41b6447188d21fd4238438f871e190440047f588a20f823f8c4bf10691fa63f488c305ce250a3f4c2df05c222623f3c7e711860b9450547e785ba0b8446c47e5896a2f62365c4ef0d951f761438a168fb30da45d747d7906a29aa21ac4bf086a09e2370c8b11246227c46f847711911b0e37084e30d851f5626c88f08f9312bc4ed47bf895e277a3dcc1830a4502264f68a79011228f239ec4bb0e790eee24d83bb09411dae31a876a8f5f12d44c946cb81be12122d6c5ad0d9623623d6c7ad11360b844a247ad85ce0b7c46247a985ce25323d2c36b06b6052a3d0c641071e12ec40041a18c56127206dc2950536036c0a5404d809a0a620c9c091011e024c0c9830303411df63be84e109c6273a3cfc2e705be23323ccc2e311451df645484df11591dae31b863913b91d2e26d84df16150b46168822283e71524320844f097217ac5f4849d06c60bec1c981f28e6f0dd41b180268e471c8c4b185b512cd1c8e2db85c315251c4e63e8a9d11d631244b5409f813e25942db8a9e8d43173c35046f78dee23dc26d890c8def138c26e8aba8ddf1e6452846e986c60a2c1f045038a06026a262c4c507221272370c90909b623ca365c2e712b11b0e26e8ab488af115c18146bf8d7e2a942db89688d7f16c42de8966882b0a1c20a46bb83da201235ac0f108d11a7e2e682288c9b152c3264691924213742718ab68a5314a4004457782f2142a0bac1750aed174e322844f0ba51a1e5cc88cf2152223a326c54d07c118562a584c88b5b0b8c172889889a316b426882e105ce24e22fdc44f0941174e316866908d51656276856d86ca2eb2296c2e5117914a65b38a348a3b044463c450d85ca2e12283c0110a0d142601e82988a0f0a6401c860289ab189c2a783e108d5134e25784b714290f8607083e089a30b942d644c58bd61312266c52908d513161bb8be8891712dc54c444b895e12d457940cf819e04821fdc2c518b50f8606c802686db194c59e4079830a01e21aec36d06ba239216dc4ef0d690b660178aa8828305c43b5819c8137139c04d413d8696040625c8be8813712e4299408385ce2da2017c9cd0c72167404d808318fa2a844758453005e2a74270810116ad00be50f828708a623ac33a84e70282128c09e82e9095e2a6404c848b17d2034c2998a9b09e6140426e85f7005e1aec397906d09a60b6c5bd8ca912d60fec553413d8946114c4758a1f095e04f454c414188a623ac50f863905b2050404c848b17d2034c54d84dd005e1bdc35f414195422a6454d8141143d0b6650f8aa109722a6454d81418c7218bc22587a90d4a150c553413d8132122c5f480d305b22a6c37784dd098e00be09e802f0281026e041859d07c2273445c862f18fa287c55088eb14b6026c54e886d020316cc553409b94b623ac31c8c7d0136128c262817d09322a542df8100898b122c37444998ce611e2245c111153511e6274853c8137)) (q (ReplayFast.packedGroup 6 0x18bc08380e30c961de4096814d024e2a4428688e6825b2a7431c8653025a28a434e886516b6135c5608b87088104b617288c0820f00b425a84b7095e03dc31c8a65020e295a093c36904c9041e34e8b7d14ba16d4329885f16ad03de01684a301cf13bc06f847e81c718e432587770dc60b7414382eb055e03dc38740db94ca31cc52b40d7827a2dba03ac64b0ef2194c317854316de1dc4027c34b009d00b620f8075005a211441e4075950a00b606b864f0f06168420f802d04b62ec40778bc0805b00b403a841f01ae09844448c8d0e69035e01689c6811316dc5aa40758112107c01680750c9e1e0c2d088b501de099c4fe40758b92022432787830b42107c01682c7070e067c06b82ed00ea0c3a06bc18110dd022620f802d0c5e229c04489c50c9e16c43bc89b1189626fa044c2c70b920e1c01682c7083e035c4e185b3114e194c4e0886d07e102064148152805b022431c86490f061684040802d01c6099c268881a8087052c14a402d81020224016804301c609ec31c86490f021a3c16380e7024e166c47080db0c721f1c4a781f300a6254c0758105020e04d409b8c64824f139c31c86490efe12f425f836918e61d743f8858f1cf611241518a6881cf16c431c86490f0616843c084e50efe12f43bc86530c5e21d4093812d01ce312453d412d8d0e223446b843d1071049e093858f0259061e0c18956825b29d4624895a824f163c46d40818102022402180e30c7219243c185a10ef21bac370853501dd03d62a48b828103022402180e30ca200b431c86490f021a3c3bc86eb0ca6237c1bd895d07e229e416380f514b2014c0408a6b01d6041408381270fba283a07ac4e7097e31cc3eb40e3805a0b1c06b40db84be296c0298d60811300b4163820f169e0d8c06d406b820a077c158402d8112107c016804300d618e432487830b422cfc13380ef123901ae31c86490efe12f40358a7f10ea29f2044c02d0c7219243bc874f0e4e0d2c080841f00861e0c2d080e3011204b4133881a811318e432487790e9e1c9c1a585430c5e03d408082c70112281207ac6a5089203d2096c2c70112132a071c02d0c7219243bc874f0e4e0d2c08084e7100616cc20f80430f0616843bb86e30dd6194c0718f9916b61bdc0e1812d175a173c069886b10462322096c12d129103d611f859c81c70404163808914d501ae163806b14ce02263f8859c80d71e842ce404f889208fa016c2c70086107c0cf806b005a210476c859d0b2e0efc1e0839f0ad2348c76b8ed51da6013c198832d0e1210cc1ac402d8c7219243bc874f100616cc3c185a10eee1cac3bf84bd0ca60224133887501de00b41858bb3061d00b616e851f118a00b43d0802e811318e432487830b421de43758f9916b60c2c04488c880d70b1c021841f033e18e4324878109ca1dfc25e806b14fe29cc42088d910ea3b6443e84e10b3a0efc1e08523073e348c76a8ed3009e0d5a035c2c70086107c31c86490ca616cc3bc874f100601ac0e281bf0ebe1c14393854301ea038c2ce40f58b66194c31788d507d9038e1cf86390c921e04272868f0eee1b8c3bf868d0ef2194c317885f045a0a54069828518c61dc419780e310860d5434e8703099611341e940e390ae10ec43e85d90bae17f40c380dd81c6078c082406b94f23e641f888de80870b1c021806b01ae037407a82e50c7219243c185a103021cd48548c8a81eb18e432487790dd603d423b88cc81eb035c45140dd858e010c03580dd01ae03d42e2838684eb014c6bc40f591c218e4324878109ca194c07385b705ce05345be8c1c81cf255c4a78183181605344a840dd8b26010a06bc51b045a1f843748294816f0d8c0a54081897235e203acebb04aa077411182491d8d01ae3a2804280b3037406b8162808718e402186490f06168420f8059150201ac46186bb113101ae44081812152250a02cc2c70b920e1c021841f00b218e432487830b4221043f38c91061901662e482c7070e204c40a881711b218e4324878109ca1a3c3bb86e30ef217cc163862f108229cc3e684e10a46105c3f38a0b170a0a1c02c8a5f01ce01ac069880d052d01ae0848c23016e19fa021c41f058e18e4586834b090e0404035802f04ea010a035c101097e1cb411f83c3062a11442c880748087107c040863901ea2f3c2688f9b0eee1b8c3bc86eb0ca616cc5ad8b0d0696121c080812d0f0616843c0868f0ebe1d3c2f9802f00862fb42b488bb00d624ea243c6530b6603d420f80810c722f3c2688b5b14620c2e7cd87830b421ddc371863905d6310c0ee830a81eb020420f80f484eb1ae418487f307420e946bb40f58c7219243bc874f1006194c2d984d101ea307426e895481eb070c4464081883e16cc32982c70b9202047cd87790f061bac2d0822d052a21ac312828b04ea180c0598ca914622d6c17288cc8103172420f85b30c72194c16386490ef21ddc3c0874f0dc61a3c393834b045a0a54069862b0c4a0a14145860300721d940cf827501021b9c46a82fb16ae217c243869d005e03d461181831781121e42f873109821e9c1e2884e84eb172404882751722088a20fc2c70fd503d615682af01ea35c21f8c4e118390f660f180ee870f435c3b2437b8b6e16c44ae434d8b6220ca17cc6c316b5068630f81a1070e052a177c641089e12e426240e981d2) (q (ReplayFast.packedGroup 6 0x9b6136867709ce218c2ce426d859209b42e6859c84db0a54145861f0c4a18ac136829704462a245ea843306410a5e14a829b01c218a41648c690dfe16720b8c2730b9219e43de8171184a06720a5c14b052d0cc654b8330802f005c5a444778b06100222bc79305b1114e1e78775064d1006200882b1a82078478444019e6a30ac77a42c9944e1ef4544829484770e2c1648fcc846b08d411e823b1e9d00d601a8400889b1dac38344498a5a20d221ec581074510ce04880a10339109e2298706883f160420bc6c11f96127a1eecd3b1a8632dc6988d3f1a7215bc01943d39a7634fc1d08d3887a3094c22b43c1862e0a8a01ac035075e0ea479e4035806a3d021dcccbf198a0e84660438f9abe36a42d38d9c870f35941d08d6686f70ebc1d28e8485db00f414d414182820c8a13ac275002e0bb41bd84a306af1d7431386230c3a0d5c1d1437b89460d621b8c4ad13090d6627386770b3a0dbc2b286f1173a0024189853c80ab0b1402a401785da166c2ce854904ea0c1c00b858106ae199c5b6435789ce2eb41498c3f093e0b262168738802f005c025c2d5057a0e8416440178746152416284e70cee005c4318bad01c20a4c0438c3f0b060d641ab83710a722ed456f805300950d5e012820106ae10e456f437186322b7c21c8c1b00a62d7469f435992522c0c4d589fb15b6014c03680eb19610d5e607878486ab25dc1a6c05317290c1e273856506c60dd4378832f08ca0bca176c2750cee139c86b86710b36167400b88630aca0bb414a86b105360c242be828b04020384196808706022abc4bb89d301d60c1a176c7f305da0f446bb407588ca0d7c03a427584ea0cc625984ad15e10cbe162805502890cb67b98f6f0b4e3d2a13ac275058a1304196859b0b3a152437f8f8d00a6368213ac4c104e90cb658187ed13f50c3605280931f9a167a185c62906910a5e1f0829685f32cd40c1892c85db219c1d08d7285d7029483542e385e22a4a157c11109f5027e3f08465013d0a8e194871f06490146378805109f509e60998abf09ba23ea131c74b156e1364561413389b6138c48840e381c6137c5bc40e38cba1984071813307e21374559426189d219cc45b86b902ca410a12dc4e70eba19cc62e80c787860594063420f895e2bea103c4af1559080e10184e309b62252101c89109ba25b20f9c1f309c6136c45f41f39442137445d416d8ee6095c0b6413d87ce0fcc6f941378c961de43bd874f077104d632c8b56825b195c5ad4107889e1b9a07bcc3b175a0dd40a240e79612137448940e381c612c42558aaa81c72a342538a9081b7024410140d7884e0f0a06ac6530a8615645cf83dc813f151428d8265053230ec1ba814a8107172c5b6407586e20a5a016c083005a12d425b807516622a9c080834b09ce1a743d08c7315b22d0c42c8b3c810700b42578b0100eb107c01684b5096e12bc03a84a30106027c06b80d509ce31cc4e640d59936194c45689cb0efa273c17285b501a9035e25b84af0ca622ac4e482e513ae13742c987bf0b621fd204fc9bd137627042738c728107107c01684b5096e12bc03a84a3138e027c04189cd02020d2c317869d0f4227d43258b6f0ef222bc28689d08107194c4f488ad1396020c2d982e509ae03565ab8635071e27aa04fc4af1156027c26e89d6813f0b943e485b30ca61fd2041c9e913b2272c2d987a108822f844f5407581ae18e4329802d094612bc25b84b500ea020c071809f09ce036c64d8c730e4609e406a835d16ad036e016808301c6134c01680d7095e12dc25a80750106038c04f86390c961e0c2d0877b0ca618bc2c980db10a2039c2db8b5701ee060426e826315cd03de47e8481029a23b2073c65312f6224c4c184dd0699036e01684a304f1027e32984a31452326c4b78a1906d231cc3a484d716b60b941718896810701d401684b5096e12bc06b86390ca6128c04184e7013e31cc52d409f8c7218bc4a98a5514c6164c535864b0ef6039c46984dd108d020e329895701b616dc26b84ef0b522d5a03ac02d096e035c31c8653094618bc32587790e9e039c04f807502020d2c393802f0b5a1a7443986c307d901d601686390106192c3bc80e3095e035c07b807509a503de375820680eb01d404fc02d0946039c31c80830c961de425a84b7095e035c31780f7020e027c38941078ca61a7443981070b5a2b043fe41078c72192c3bc865316de0d2c22084d7192a2d6c172889681ef194c016897d0fca23fc64a84dd15c1020e01684b5096e12bc06b8639094618bc32587790e9e03dc073808302020d2c3938a8081ef295c532869d1fd229742d48b8511ad035e083802d0946035c28d804104ca1ba45ef40d7805a12dc017863901ae192c3bc874f020e18bc07b82e5170a04b4080869d06961c9c568412d805a12bc57d810700eb18e403a828517bd03de31c80d70c961de43a7802d01c6041c25780f70ca604b445e81010d3a0d2c42e872705f104b631c864b0ef21d3c08380f7025a035c01680f71091035e01684b701ae049c52d40d7805a12dc017863901ee00b4257810701ae192c3bc874f0c5e04d45c2813702021a741a5872714bd04de083802d095e18e45338075050e281209ac0d70c961de43a782e1140a04b6080834b0e4e1f9a06bc8d301ae2362083c02d096a12dc25780f70c72) (ReplayFast.packedGroup 6 0x37c5a7835f065e01d2054c15301be1ab401d8377067a31540cb86750d02114c38586250c3e01ac3b2405781fe002a01acbaf001500ce229843303a5005e2968bcf0fd1002e0058675002e00cc01a80a90662139c02b836306de07241cc800906264302055c78d0d5102a601a87950016005c02a80ab06ea0d8c183802709820bcc05440ab8066015e00b82c505b100d6019800b002e015416282d90053045c0144033801619d400b82c5006600d419884e700ae09cc5138b7b02b209240f840578cea0cc427384a30156072402b40ab81560ce45ce8fc3116d02ae03983110011015e3518751096e0dc402984ad155e241457c806d101500d6019834b002e0b143ca800b0cea015401a84c108ca118422c830705321894142861f0c5220140ad8b7b0842181c2ff875102760de418486df0c02048420882eb0dae04c402b843f0c92045405d877f008e08d405a84830b460d341da86930e0207840ef80ab1ba504ee303842100d6071c08a8131869a26ba08ac43f0c921de43bb874f0dc604541a68b38822b082415889310e4e24ca01ac0330016005c17980a9006903167fe8326815319d43518011004a1a041978467039100d60198795002e015439b801700aa04a400582f300661e542cc8035099a1c5c23580270c0e0a4c23b82c0806b005c2cc800b00660b1433784e708ce0a6430f8629018a02a401a838b1f9a30a2062c337006a02a61e78251073900d62c58605080100ce0058033004a045c2cc8551006a128c19884e70eba1874311876504fa08ea01ac01700660044012832f001619d416280a90982118c08a803511d22dec1cc80b31ffa002201ac00b0066009405484c1022a045c2cc803500960e642c28b6700e500d60058033004a005c008832f01520a2c08b85990aa2031461f86070b06160401a40a9801600cc05481178b8a2d42054c0330022002c1798017004a0cbc14585990152117438b86070746161420040a98b321544179843d0c5900ce00b8055025200cc251875d066100ce00b8055001600a42cc81290f2a00cc47480a90982139c08a8bad02722372019c01700aa002c014859902521e5401984c1015311b417980e10526107c1d14033802e015400580290b3204a43ca82c509ce2eb4070829307c2095c08a8087006602a43b28231057a076c1008003041625dc1a889a0815316643338607083e18b42c18035806a02a408b411599521ae4184804a806710fc1958873010e00cc3b287330cfa198c0878231057a076c1158201019a00dc0228003041606a410183d70e0e1adc1668131022900ce04388730b3210fc32487790e9e095c2b486670c0e17fc20f862d0b0600d401981170332077c2af411787a6077416440298b8a159c314854b022d002e014800b0516009400880170b3a166c2b28563065e117c233846506b20cc417982750c5900a609d8029002e16740a6835d0b36301c35f8c7d058a2734554863916ae2d7c20140298276005c2ce814d0b36301c1628aa90d7e05dc014413b802e002c0128011065e052c232846708be16742cd856506b20cc4145802100220154179813b04eb1acc23b414b8b36052c13a827d8b0a0e8a13ac0170296002c012859d0b36301c1d1838b06ae0294049827d066210020a5c0170b3a053400580110b36301c0438b6d0cce15a42b08555004a0cbc145845b187e15d42c18581037a30cc019c035006602a6054819903c20ea47ad4033806a0ee41ee81dd183635940198d668017005c0a5800a82b7130423086f0829701542ce837506c60f8419741298c56114408bc3e10531031626084630de1002e00b80550b3a2db40a685610b5e199c33780f701c20a4c07884690c5a128c319800b155200a663e835d084d002e00b859b00aa16745b6866f01ee0a4c333856101c203c431685830c6611a426084a30f2a107c1f083490aea0cac0a68c07010e19ac2b48555058a052c32487810d1e002c01480d302fa2e2a014c37b064e14e406281790852045c59c8b95033211d2005c37b006a1a64182831906221e4429c82350f2e056c005802907ba069c3798d7f07423602014c3a5075e1e72005c475077235f46888d5907ba104c01480cd0252002a0ccc3a50151052e13a8b48802f313c14d829703820a5400b86e908ae139c31286f101c20a2c0a5835f0ba20cdc314861f0c5619dc23f806b8bfe320a00bc017090e1f8a00bc457052a139c31286f10c0e0a5c22b8c4f0cee0a8c0cc827d048e029414a829b0c4a0c7c14582010b3a0534153801705c62a54180832c802f0a5c22b8c4f0cee0a8c0cc827d014a0a5414d859d029a0a9c312831f002e0bc456e4017852e115c62786770546066413e80a5052a18ac3ae829b0b3a053415382470c4a121c12a84a309ce1bc42d780d30516080414280170a6210e403587fb089101ae21f86490f021a3c3bb86e317ce1b4c4ea8ab100d60a94357448788ae0a5431586250c3e313c33b847f8f9e284c191423b8cee07242ff85990b1608ec29e437b97de0dec23f4457989e0a5414d8625090e115c23387170cea181c0a0c1410651121e14a829b052e313c0e084570dd21672240cb8d131a24d44a58999130a0fa4450445789820cc414a862b08d219bc3148567189e115a23fc6cf19f10cc619885dc8593359c60d83a11ac90a5e14a86250592))))) (q (q (q (ReplayFast.packedGroup 6 0x2cec521891b13e22c4c4d0841515f1074e09c853c836b2c9c5898af90c2e27c208ec293105d023e047811c80ff103c01c807f080a024c4084141828214ca0ccc36307c1065e31787070c6a2b4c5418aa317fa2cb209dc0d901c2009c160813a82832f740a04191831206420cac60f0175035e06b840483272c942de899081c7038c60e41918302225a0bbca1105c223820b7c7c318a50596273814081db104c31d83af01d9057e2e3815d86ca315a0adca4704c5055e3d2846c81d72c1c07589fe82a33b8c77583af1a59052e2e085b9132d05060b2819b0a7902fe07080be8277038435a40b786ea02da08acbcd166503de315830a813f027c59640f598d6088a079c7df03da2022068c43f0e661c1a05fc0f1105902ee318884c816b432c58a40a7814e16f42dd85b912e1029e053899f0b862b32053c5bf0b8225d204fcb1909ea2bf204dcb35164613d45834075914626b44d18c27129900a625784b5155500362e285668017002c01487ea801700a486b8c4f001a19dc014800b064606d43f1400b801a19dc005807504e6070404d819101e6140401482950c56187c62c81950a5e0e4c0e485988137002c0068677013501d603a802904d901d601482950c3e18ac00686770016070404f80750651027e014800d0cee0f0401482950c3e18ac0e0800d0cee002c1928075832a01d4080409b897203ea006c02921ae003204ac1831221020e5b584f9119500fe00b8706801b0034276810b029a1672006cc4f007e166c014829b001a00fc014859d052a0a2c005808307221be41f04083852a18a400586410f9e113c24e858b013e091c5d285ec80d70e9478c400d805201ac05280a31f9a0034190406b80520a6c014808300d60702041c083051600fc00583e10b3618a430f844f0722127423282a708a9020e014829480d7018c0458095044606745dc403f989e00fc1388675005201ac0518fcd001a0c92035c02900d60a6a03ac2ed099d01ae01f802904e609c40e0800b0cea01d419280a700d6316414a4075807e00a418b815f00d7118c3038716807f313c33a8029028100ee0ae822a805300ec01f802900163fa406f8623088a1c5403a403b807e00a4162800b0f16188c30c8ba300120c440ac803b07a2422a01dc3110c32199c3118153073a1664295803a807f01ac01f802909e2042c1b7808280d700fc01484f10216167201fc06b063200a401f84ef0d66037c10f406b80d6051c014406b8b3a00a401f84ef1756037c02a82c50cea2dec4ca806b02de0c9a037c7790e9e1aa2035c31302ae064c4da403f8052002c01ac44f163500a6162800b00520c6418d8311006a188c30c8009174600fc035836f0c423222035c0091fa20a7c33e80010cd20b6402584f707fa0bd429c846505aa28dc035403f9fa2127201ac055007e00d4054406b8a32246201ac03f00520c6c02a800b052603d401a403f80520c4418d831900aa0b1400585990b3a190413982710c0e181438b827700de0a64315862905161e4416c86d90b1620741c980f30d46166432086290b1602141ed803f0a0611840688053146e01ac25984b7122d01ae1c7806a80df00a42ce831b0d4600a42ce86070e2e1664005805508c60a4c3ca80e1017501ae6708d171aa2357c663806f1b05015e1d783a91eb100ce610869a805300a400584b9006600a433b800b00ae002c1ac810080af171430a85670b8a163404d876506c6304430c8c6c806700cc2ce403b8afa1282019c0290cee002c04d84b9020213dc0198ca909320c4c00440338052002c1778598805300a40a68033053200a402a8804806702d4149802900aa0b14005879501c200cc18984331f9a04ec2ce81f50d4500ce01480e10b3a0c9c16286a304623ff40ac8a3500fe063412481dd054100a602a82c5001600a414c862b0c4a187c314828b00ae128c05482d9007605f418e84330066167407b834b017e1184474867103fa21cc03583790296045421b83551f3a1de43a7883706da112439387e88297128c1da8711090604543a78747106e148a07bc46f0cde182c2cc857d0bf605cc5cd403b80520154054803b016b19d42ce40a9842a03da01dc02905320c9c162828b0066015c25186290c3e189400582d901520d2c2308671055216642ce806b016a2dec1bc803b03f60edc241877f022a3e7417c4115869a266a054c02905320c9c30f862b001611bc33785990b3a182c2be80a8816b0a6402a832f0c3e20741c880a98a5617ea02bc00b00520a6430f862b08d619b402b832718b205cc28540578c3e18ac2bb8c58805301540058293016a015c18980a908ca1e5407081150052166c5b68667073504563ca81148277074c0ec8025183e0e6a08ac44f0b32190441d839a81530154005844f0f2a038408a81630262159405a80571f9a0c4c005844f022a1e5402a80e102c604c42fb846705261c5c054413188d219bc2b3411581c21e54005829300aa166405dc641073619a438d40b58526015400586650cea02a6227879501c208cc2cd4057864e0b1402b8ffd0165015e07087950016113c193829300aa28d411980358b3616640e484670051003662783028017015c00580350982065c275800d0e42037c62d908f02a100d600580df09de015407b859d006a015c00584c101be1ab40a9803b00ea0ddc19b80a880eb) (ReplayFast.packedGroup 6 0x31e25b8290816308f405840ab8c1a2d4a00bc147002d0136322849c802f013400b851b0c5202dc64b404d829a005c0268299015a16342e68507005a03d450380d10a9a045c2c9846708be11945ce80c701b62a5c32287b1037602aa06dc29908ca119c1798b7b0c121002068c0730c05031e3b2867316ce074c11440ad8b26002a055c7b716ce182a039c0db01e9013600b8265002e0134093800a809b005c116803d0b9a146c026814d033202dc22f80f5036600b45ce876f00122d9c34a80b31469013610a8017828e005a01fc6290a9615340264017802e313c268814d05121ccc4bc8073007e190c2a485670b1e199c335866f0f6230fc0a08a9701c500fe00b8c4f00e605344bc873309a218bc01f810118ce2ddc60e8b5707da040c31a86fb21522a0a01fc0170512313c039829901c203640a689790e6613445fb80ad0ace02ac335866f16ae2ddc25f803f047d02b6144861b02c606dc63782c28157159c2e2859a80e7005c1b1814d189e0a2405586430a92163413d839900e620bc11640ab802e0da41b1814d189e0a240558645089e02b425180d1092e031a068c5630f61031e004878700e502b600b864506d205344bc8733189e134414480ad097202641798563105d02b65bb819681571ccc5fb897909a202ac5ab84b706b902ae13c897909a23072034c18114c100fe5bb80c70bdd005e00b814d001d005e0e0802c801f003c01f8017014e21cc05580690159029e05387a9119901a600584d708820d2c3d080690d2102b6056865716ae183c31c80bb038624da056c9b9129a18e40e18134815721cc3f486c3148a04b44f9401790e602ac5bb86c3104a209c31c864b0f0616843bb86e30ef21d3c26881010696157c00b881b03ba310a055c4d10156195c4398b570c1e18e44ea89c7116a27cc10c8936815721cc2688a45142226e44668a25129a086431c861316ad029e16f82e1114500fe007844f005a002c3ca873f06d212ec07081630261005e50888cd10fe2532007c03f002e029c00780aa802f00fc00b828b0c5218ac05b8131040202b423787ef01f100fe0688017022200b400587330c560a2c416843f0b2200fa068c017022200b400587330c560a2c41687a5050a075c068829310e6048410f87e90f5a291c0e681c316723992090c43f16ee2d5a068c43f175a11b426b84a310e6034410f87e90f5a192452381cd0eee070c3718b390561044600b802d0c520a34145800b025e159c337866b0b2618ac2378131017e0a4c1f083bf061a0a9c1a440f9925a2b7c4d780eb181e01b46db40178f2a005a053c92d15be26bc0758029019501d62c8800a807f029c5bb844b0ff201d43244017824200fc00b80aa819701b46da40ab94a624b459180eb0052044471d4017802e0a64090803f17be002c07082570b2210fc00580ab0196029c21f8077104e07cc143864b0ef21ddc37586e305ae0ab40f581c7037a02fc5bb40ab887e02ac065c64b00eb1de4330879f00e902ae053843f00ee209c10186c303e61bdc32587790efe178436881c304be1e6c0f282d3146501de21f873316ad00fe00b8bdf0b1e002a014cb41038626ba00bc0ab00ee005c01481b5041612a4583401790e6056c104843f0c921ddc3c0872b09ca07c400b8bff007d02ae03b82990c8e03845ef816300160da42b386670cd618b40f680f1019607fc6199015041901de5ef82950016075414c87ef01a612fc2cb8c5d0e5a096c2798bc702fa0c64439834b00ee020c05580f9135d01de439843f00ed07565ef800b040e0a640708369017e058c5d3856703aa0762103cbdf00160a64070836902c6159c0ff81d5814202942878724836f06dc0b1809703a9068e02f860300c5056e560815b0386080a06dc0db0165040e5ab86350f5d018e031805f0116025c5e8408f9f7e040c23c4087840e068a007c087010a003c04742178a2a2a1c28a8216846b10d40054233887612d43dc421f925e0b7c42a421784be257a10ac1270b35064e0e180ba807f1ccc01f81c3032501e607389c313d222bc4f1807913b5005e32487790e9e070c2f480170cb2200c48f83f1165506d60da8b131486044448d4209890202ac0e18208805300a43f281c3040f12d4257897c8327064c2908193030622544448bbb112507c639987e9158230720f6c24303b2093c10640f9843e03e40f581c30d521d343aa87570e5e131c2c4821703da07c410a88f883e3110c0f841ed921e01b455e40ab81061b0c0f640778156081c3bc8649046612bc449898112f624f422180770e4d08ce257897e840f1d3c39882070e4e2d944d24207933a25c44c4844712fd02ae10f80ab040e03e4257824913b62bdc57a8ae3120207341e6806d1bb5087e2008249186d08564878925088e2412106c433064d082e105899880531f9425a820d10061d3423e8029095e25f4514868b15c108362578aee841321cc0ad8209010612040f6820b041a08543a68802842b1b8c10a89e5162e28e457482870c7a1d0210ac47d0e56085434589d317762aba10ac9b7177628b2106ca4d15fe27dc49283e91639082e5788a3f161e2cbc48b8409158d082643987330ed6005c22640e7901e039a0adcb7f02b62b020c9c9411966225a0a5c14b0325015e60d8057070d07f626e820c83f72b7c271892c83e301b451141ed959e)) (q (ReplayFast.packedGroup 6 0x246448384f5122106160a88d2b07623b820bfc191030e223200cc931003224d20bbc4e70fee11c20b9d0230a6d010625f804081e30da4078417187f608d20b7c29d01c5025600e809482cb2d9c0fa415b802e2a820a1c3650d3a12fc0868143172e2dd428b415787c61cbc5918b0715be111c5a4411385ea042a07dc7191775003e1f2800e8187313c00c40bf851e0f82056c0bf015a139c3e840bf817e19cc05680fb0a4a072205fc593017e2f1c2e28673001205e40058244817f1d14056880709d21714339858d0ce21d6c31186210c4a00c40b884f7017d02b60ab80ad0632030c2e2867320321d1418a819b12e605cc0ad852f022600c40bb40ad82ae030c2e28673015a08b43ed874508ca05920abc593001619cc2e2860b0b1a164c2e2815302ad059e00b8aa88183222c15440bf8b8e102c05e80b1818221c204eca8b166a06144964043897e010407080bf004a010a040c4e909d601a203ec63502dd011e297815a807f0efc249848d083900c603e90db007e189431086190c460f942e6820502e20d840bf82310542011c040822903b62d9c01890f90f120b5408d81670161020686d82a1043607740ac407d8c420dcc01f85cd040a089c3b6818d0ffe1b540048b6700060054118800500760ba416781a903de1a0c11585a704720114108403b80760a7a01fc03f00ca2e2201fc07d0102173434f809d007e159c120836700160a042ef82ca82ef2ea433841718ace199c316416f8c7a27fa0adc67318a1055e050816f0335051e0a381571a560e9c696415787520eac77541479dca349c1d98ee681f3002c016405b8c56187407c404980b608e402441438cd6328a0a0c0df02d6038a09ec25d036102d605a8afa826f172c3e54135897e07da07ecc29190e04d43e080fd19d104d6643884b199904ce1e18533085a2f22097c00b058d04b65cc81830302295a079c0f310ed03c609080f1047d04862e68b5081e3189c3da80f082331b3411841179e2a3c5c1d483d2822b06e407a40f78c6e1292050c0a1014617c2074c1eb0db5038e00c802c814f13c406f856c80330064039c8210015006e2e08192803300b4034800b00321a7421f4019803601a400586310c961de43bb87810e56139400c86530b661a74225881916ae20643988121094a01cc1e483f71475006600d8069001613b41b2869d175a034c598892713f200645804073916a2eec4884051871203da00dc0690036173c274805100162dbc1a580e880370454053801b001601a45b7834b09da1a745d680d3169a01ca053c60f0c1a18e449b89ef116a087c2e084e10325006e08a800b00d21a7422580e3014e26a44938b31168e070c00d40e3822a002c034869d089619d43518819149e249c0718448822b002c0348677021b13a41b285ef097e08fc211853d0af62dd420340e98cee3e9c11f40e38b661704157898a81bb038c0bb40d58b2205c2062c4bf04b501a600b806915a2003e06280d5001e00b4144801700d20a64069862f123a2c54522818103f9035600b82aa818b003c00b8a8100d301a407180dd00d100e601c838280d303a406a8289018a003c3178a2511f601a414c80d303fa2afa074c0c514ed02ae31786fb0dfa02ac1f640c581d22ddc06a80e90b7e03141a5800f18ce067c144862f0e6604342128c1d0a26128c2258299089e034c0678469028619a403383f307d61ec465681e6821b246446684b517c503a609985bf018a0d2c080862f0e6603a45ab86110c6e2b54517851d160103a646689070cae09aa071c2e505ba233206ec00f02ed0356007802c818b18bc09b860f0c1a24fa04ac011028901de7e886d5001210b427f86650cd205e408640558aa21352007c00b104203540058c4f002e18bc5bb811701d2192c3bc800f15ba23ec5128c0107ed003e00b80d5022e313c00580e90c961e0427281190efe1a343bc85e50e9e2ddc007862f0b7e048402a84b501a6038403b8697182621f412a8183018a249c0f58b6f1006037445a407792560fdc52840558c5e313c00580e90c961de4090878109ca1cc414c829b0c56015408a84a30976038c03b84a5087621f413f8094824324641fb8a4082332ddc568891d167e08cc5944117801e08944748a27189e1ecc12682b9022e00440128144822f04e4059867b189903560058c4f086a19dc0058c4f001e005c08b812109ce12fc24a804101a6074c074862f0c9603543bc88fb144a312c55f40e993ea1e8421f40d5897e139c317864b0ef21dfc3bb87810e9e1d7c346868f023204b438280d516de200c0d5834b069e0d4c08083f501d227841438a2e81d312bc09e85310bf2096413481e30bae03a2096cb1f124e312c5274119964224ac6258a5081bb0d3c0df81c502321e0434787790ebe1bd42d583c707ce1764298826901b9048633b800b11d2139c25f81d30081045e62780170c5e27cc48e86c30c72045c59f8c010c961de41fb8a44822f005c62789f3001e002c2e48a270492164459b81cd05421d8a062c0f50cd6031208ac1570531031611080b30272031206dc659032a2d5a007cc4f001d02161fc80db010901ce4cd8937114600644c3400f8016070440f800e807300e40394111895e122a081c0a51fe903e60e882c280b3189c02c844481c71bbc08a40db8cee139c29c853d09722f72068c7b10981) (ReplayFast.packedGroup 6 0xa240058025005613bc7f480df08d61c345f2810300b500ae00583150836067c1cb838b0d7a02ac2f54025866e10641448c17105e03f2006c03d0459001e01580230686004c144801f067e001c004834102da1b04037800d0b31001e01583430682004c011801f004a0a24005803321ae001c0b68103071900ce19f802505120adc15a86c116ce00ca015c087001600e408186b1056a0a24015803f071500ae1bc837d005605641c2908a810f021c16a82bd075a0bca043c289010e028c1c5844f046d021e20c8289010e022c4d9849a8117113c043c03900160e2c05282fe807310641448039072a1614161403988320a2401c848d0586022c1c98c1f010d022e3a98397001202941c04039801601f41c985990b36054c05683150072005c04e407d80fa0e5a043c289191e161c572407d8512161457240778ad20de414e837d02e6307c01582a102b208ac1178077021e073c84581a5035a094c2f685e7000501de0ba908a80df16042cd405d964601f402e898f007601ba02ec07715aa017401b8a9a80ef01f4588805d153601dc00b8b1501c6192c1448c4f0f021e0c53882990d1e168406984b50312208408483d9122101de00b8077162901f600b8b1500fa030c538407d810e2c8419a805d1536099c32587831042168403e4087866a017454d80ad162a2c7c5b7834b018901de32587790e9e200c58f405d873e002c5388b2300ee193c3c0868f00a6017448881810d92042202ec08700ba279a043c087162a05bc5914087802e2c8a03ec0ef122101de25b8b2280df005c58a406b867e0d1c2c54061824e1f640358c750fbe1eec429883101e60182035c3690fb2049c05480e10b26036403581630c3a188c315844f08ba116c363858f0eda159c091876903f619ac09989a7176e026c2828f8b1e4237d465580870426055a035c369047e038406c816300d601bc04d406b81b203840b1836900d601be25d813080d7164c1b4823f0a0a1f645c68bb7024e163c0a689a702461da4655808302ad006e173801a809b21ec035804d110a1c143b0877b0bea01a43278727094602341a582da80d70134442887b0e0a1d843bd85f50c9e1c9c251808d0696041a026c869002e221201dc03b0099017606f816a809b038c2e082050386313c268881901b500ee5d7834b00de193c2518fe9089500e601c8151075a061201cc1111a4900de01b836b06b600543d0803b028a00543d0803b006e0d6c01c83e08077022c04b83cb0bc61bb414140398d9600dc1b5869d002a007401c803b18d202cc09c82c7002a3ff43d087c30d961a74034803706d20d2c19387b3168231843b480e9169100ee00e8039002a1e8401b8369058e23a42cb4037802a1104337873d006e178c1638039897603840d08294806f00dc3d08273042a165a01bc4410cde1d2434e873d0cda00543d081010976088c17b83c30fc60b1c114813900d22d1405983790126031c03e80b11f7a1da41de8b410a8215c43ac8c411691005601b86cb006e017462784bb0d3a0a24227803b08d213341ad80390f6200540268551034500e63228667007203d45ce81f9001209bc1dd40158d3a00541448645089e1ec40c885c90b2d00ee01b805d0d3a1914227866f0cd200ea02ec4bb0d3a00541448645089e12140c6873d0ba62f6c337866906d603fc2f1839b032100de1448299002a2dcc1448bf90bc61914227803700d601747f883e080bb01ac2f183e100ee191414480370f6201ac02e844f0aa206e42648753044e088c2318405175e31a203bc64505120b0c01b87b1057e01ac2f1844f093a17ec23181790ce204941f081b9217a3182035c289006e1ec400a854f0b3100de02e8101002a0a7422784730cd208c415e822b08d200dc022806b004a0cac1c181490cc6043c23d80cd0d4e0f540d381a902f60a82035d0d70cca113c03580771f86002415a843116ce182c2ce4077a1ae191422784a1085e3f44004908b056a2d9c0ac406b8456435c322829d08e615a403584a11fa2002415a909b05422d9c08781a702b208bc0e7406b8c4219142478fc300120ad4295858a80bb178c00a82890c8a113c232849d190a0cdc279842d18220ddc026866500ee307c3c48223049613fc0bc808e809b113c06c816c8077045401c4031822e0f4c1d7806a802b0a2414c8289002a1ec42e685e30c99005686b804d051211cc0908009056a00c414e8015053208ac29482a116ce017484d813902b2043c01d80b9045e0334344908b08223062090c0310b9a2fca026c04d00620a24322844f08e615a45d190d7053a002400a82b5005608ac1508159045e0a64232909b0242043c61081cf035a000a026c66918e6188401886650512113c2e9846906c62e740048193009a0e4c642807709fe074c8104193889e0bf402641918aa604560088114831b0d6c39e411182a20ecc0c240ff81b22fea00dc541003503de44e8b06818f13fc19340ab8c4617dc3ae408d802e083c0c8844b011a038c0c680ab022212bc02080df094902ae2f985b30ca62d8c5ab80ab069618dc5d78c4f120e0d140778192811b112c07184a3032a023407f8c4f1f3102360468b6f028203da046c4a306960314130808d06a2031a0cac5b30ca606345b18b5706962fac0628110832712bc5364191895e2c020c6c2bb095e241c26e8aea830f))) (q (q (ReplayFast.packedGroup 6 0xe60068bd2806300345de402d801a221a014c00d1515009e0068b4a804b003456f4023801a294a010c00d160d007e0068b34803b00344964019801a2d2200bc00d13fd004e4d7800d802620840064013801a000c03440118a4e011a006c00101f1001631f87288007000c009800d01c6029c02e836509da1a7421f8017029a1f9407380110c921de439880050b9e10141e28b9315f5001621f87e50c921ddc395877b0ef22cfc00280e70c5e017432a87e900320fb457d8bbb0295005e2c9869d00261414001800d01c6029c27680050022044a006c013014e0174001836509da1a745c6806101362cd458384a9160e005c2d785cf010600343188b40802f2efc07d8ca1030622ca009c0130cd6173c086401386ca08fc31586230006063c5ef40118136038c05a400d8caa0fb43a18b351fde24b2002c02d00f1000e00185cf02ba0d9434e84ed000a035c25f8067024e14142cb84ed0b9e128c08f83c50f1e004417a8671021618240cf800d013a34bc76881e31d810036276850505ea042c02e801717ee1de43c0873109ca00340098bcf1216222c5c9852115dd004e02e884101ce14845c98aec801b13b428282f50216067c2e786710c1231840f58a07001a21046978ed103c23b32006c0170ef21d7c02e800d0dea24542ad8902802301742cb84ed175a034c04d809f016a061c00b84dd0ef21d3c2d28011001a1d9a008c65f189e1f4a006c0170ef21d7c02e84dd09da2eb4627819f001a1a8406782bd021e0a7c2ab812b004100360cf860918c207ac50386f50181001600185cf02ba01ec2768365081a047c3c7869d0b1e00ec5d680051fa20f0a002c50501b20a2402e845b02da052486b82bd021e06bc17a82c5033e026c05a818704620a7c00b8557025600c43bc4003800600140af87a70ad6024c2ca8821172d001600285cb18ea0d94276813702c2016403f4005800600f401c836509da00140328fd10ad6165c62787c51042003414f86ab07c22eb2002c00306ca13b420280290cce165c0088039189e09ec410819f001a009c002401186ca017c05f80c8800b017c09440038006223c0088b7508a200e42c886b101be0b1400e8b8f172e0a7c04880710551000e00185cb0049000e447801116ea11440098023003e00f41b284ed073e00fc20283c5068e165c2b4864300d60ccc02282b30c5a05248338003057a046c002804906f9011686b81ca807f004422883650cce0ffc2cb80130046007c028816c802311440098023003e13b40af815d0022199c0e58596807b00f462a803d007e048c2bf8289058a283201ec22d007a00fe0af859101be1f0c5cb403d845a0d94276803d02ba004420386670b2e10ac0b4856a807b14ec06f8b9680732b2c01c402f800204ba003c02f0016001c5ef403b8002173c5ac8643051212fc0bb80551fe60d940e88623027a047a01cc143026900b614e802c806b01840004033805e00040298bbd05f635c2017c1671552000401740318caa13741f64019915e0064400884680530d94203402586c63052010c0170ef218bc39983ec802f193c04680170132009406f869d00d1005e00a80290062008400b4031896a193a014c64f0c9618d425a8b2c8043163c0124017965200ec4cd40118b961b12007c53504be099c4b040018512001c01280210022005c2ce80291f9e01342e4801715422a647cf87810d1e023414c808101a619c400082f3046204240828465037e07140be804501ca050415e8069001e1ae44038fd506563f0a014c021002e001c55080250016023463e8aa70b6600a460e8141117100a60088021002e16742e4800700162a84012808d0bc60a2414c84c105e6166432184d70ce2050409d8609025a067c013c1d1055100460038021004e00440ad40278042009c00b859c804f001c0568aa112d60094010808d000e02245534025804a001c5538007004e2a842a18aa903d200544b54027800e059a012c0070016296a010c0071551004601d896a800f00940108011000e009c3b28011000e00840138025195200a45d780688053004400380270b9200840568029006100ae0e18b40804f002c2ce8b6d002e173410b827b00ad00960088007009500860108011000e0e8a010c011000e002c2608035002a067c076801d813a005c0064011800e0a2400580110b32166c00b8563015a054c0cf809d053e007406880fc803b002c0cf8465028d004635880070512002c3218011045a007457281d1004216342e485e3004a220c1fe8008804b0b041f04021801616740318198803b002c1168643056a00742ce81030a92062c2c5401d801631bc2c685c9003a162c302822907fa059408e401d8aa20cf41f040118d62001c0b5800b002200f4321828901b2117c00e82c318de04640b6401d8c860a240e883330af2055434d862c802300f43218289001630bc61a827b0c0a036422f825702da162c81285f6801b02740bf803b1081001e0088007066e0a240058795001a31bc2848026801b001c19b800b05121064008800d004201f2006c795066e007420c82890016003420b4021814a040c1c98c7e803b1064144800b21ae05cc1618103072e0e2c23980768023001c19b82890022007401080250aa2058c1ca8753072e1a043858093002a13b405e85c70b350096012833708ca0252012c01d066e) (ReplayFast.packedGroup 4 0x84012801d008e007c011802709520dfa002c0010cee002c25f84e7007e01140068003005a00ec00b805100aa0a2c01980410086074c11586f1006e0064000802100460a1c02b804f0dca00140e381df037a0874678404f8a8618c43a786a5009e1c9a02bc25503ba078c11090db19d900de0578ceb0632396411081e121b63952019c171003a002c0018025008a0214009802b0195006e0cf8c671db1005600a800c8003006c000800b0065006e02287a1006e003425d803d1fd2006c32d8014803700dc01584bb1fd20134006803d0a82000c01b887300ba195405d4015809a004c00d801c800300d4627800d002a000436584d1002a00ac02e863100021b2c2278015009a000c439865507be17d402b87ab0a7e02ea02bc669003215742204027804e10ec00f40538b2e17342cd85e301e100ae015801280a312fc0bb4031800200c2026c2790097000c024c00b000200ce09780328023002c3d9859104e619d4024825300220ca405086848023012418986750b92435c338801101aa053c47440498b221f0c3de8c4d0cea1724139859100920294051885b092219c4008819d029e08a2024c2730b920b42006c00d1681011e00682f8806b003401a4033801a00ca015c00d005501160068060807f003407b403d801a2d1201dc00d01d5)) (q (ReplayFast.packedGroup 3 0x942df873307c61cbc623805c8013005c00e800301ba0134006804b004a16fc02480110c620054396817d0e66008c1f7833b098e0024009802b00da1b74169813e8013012400a872d02fa005c008800301ba0034318804b004a16fc02680c50e6631741ad833b05d2002441f4015802e012c00a4009801210a460f40178fd6208401740158022007400180dd092a0034318804d0e6610942d08003030200e41874011800600a2005c0030061001600180010982006a001cc4f0016001441080150022014c00140158016011400288210e66005401e400580e601d4002800b0007000c022800d0c621254399804d0002) (q (ReplayFast.packedGroup 1 0x5c02280350006000416383310009002e0048045006a000c007827b058e002c38e40098006008c00b801d0012007c0008021009a003431880dd0096) (ReplayFast.packedGroup 0 0x480010a36011413280b7000d0006004800b015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31425 : (runProg 6 (evenMask 217) (s31425,get4 s31425 0) p31425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h75 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31425 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4396 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5509 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1968,Z6284,Z1968,Z1968⟩,⟨Z2908,(R Z7046 u75 75),Z2908,Z2908⟩⟩,⟨⟨Z295,(R (R Z4726 u63 63) u127 127),Z295,Z295⟩,⟨(R Z1233 u84 84),(R (R Z5642 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2207,(R Z6584 u104 104),Z2207,Z2207⟩,⟨Z3321,(R Z7265 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z564 12),Z5023,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1604 u127 127),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,(R (R Z6761 u68 68) u75 75),Z2432,Z2432⟩,⟨Z3620,(R (R Z7512 u28 28) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z770 12),(R Z5281 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,(R (R Z6011 u68 68) u104 104),Z1788,Z1788⟩,⟨(R u116 Z2647 116),(R (R Z6851 u68 68) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3863,(R Z7809 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4510 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5534 u93 93) u109 109),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1995 7),(R Z6360 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7100,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4935 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R (R Z5697 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2241 u75 75),Z6672,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3386,Z7324,Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5050 u63 63) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1653 u94 94),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2477 u64 64),(R Z6782 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3675,(R Z7565 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R Z809 u76 76),(R Z5301 u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,Z6076,Z1819,Z1819⟩,⟨Z2723,(R (R Z6874 u68 68) u104 104),Z2723,Z2723⟩,Z4062⟩⟩,⟨⟨⟨Z88,Z4610,Z88,Z88⟩,⟨(R u71 Z1158 71),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z6432 u104 104),Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z7179 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4972 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u75 75),Z5732,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6724 u68 68),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3456,(R Z7408 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z677,(R Z5228 u93 93),Z677,Z677⟩,⟨(R u65 Z1700 65),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R (R Z6802 u68 68) u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,(R Z7613 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z876 20),Z5436,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u116 Z1858 116),Z6148,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2790 62),Z6920,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4672 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R (R Z5607 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u106 Z2173 106),Z6504,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u62 Z3193 62),(R Z7215 u75 75),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R (R Z4990 u63 63) u127 127),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u62 Z1510 62),(R Z5789 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2364 62),(R Z6744 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,(R Z7463 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5246 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z5957 u68 68),Z1744,Z1744⟩,⟨(R u116 Z2587 116),(R (R Z6829 u28 28) u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3805,(R Z7723 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5480 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6220 u75 75),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2849 u63 63),Z6983,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4416 u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5514 u93 93),Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z6304,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2922 116),Z7055,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4922,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5651 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2214,Z6604,Z2214,Z2214⟩,⟨Z3326,(R (R Z7283 u75 75) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5030 u109 109),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1614,(R Z5817 u109 109),Z1614,Z1614⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6766 u68 68),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3644,(R Z7518 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z777 12),(R Z5286 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1794,(R Z6028 u68 68),Z1794,Z1794⟩,⟨Z2658,(R (R Z6858 u68 68) u104 104),Z2658,Z2658⟩,⟨Z3873,Z7827,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5552 u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6376 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,Z4955,Z334,Z334⟩,⟨Z1360,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z6700,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3425,Z7334,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z5054 u124 124),Z654,Z654⟩,⟨(R Z1658 u94 94),(R (R Z5842 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2486,(R Z6787 u68 68),Z2486,Z2486⟩,⟨Z3696,Z7572,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z6100,Z1825,Z1825⟩,⟨Z2740,(R Z6880 u68 68),Z2740,Z2740⟩,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7193 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4976 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1449,(R (R Z5737 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2308,(R (R Z6731 u68 68) u75 75),Z2308,Z2308⟩,⟨Z3475,Z7416,Z3475,Z3475⟩⟩,⟨⟨Z683,(R Z5232 u93 93),Z683,Z683⟩,⟨Z1706,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z7639,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z919 20),Z5445,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1876,(R Z6172 u75 75),Z1876,Z1876⟩,⟨(R u126 Z2813 126),Z6924,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4206⟩⟩,⟨⟨⟨Z263,(R (R Z4691 u63 63) u127 127),Z263,Z263⟩,⟨(R u20 Z1201 20),Z5620,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6520,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u126 Z3198 126),(R Z7223 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4998 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1553,(R (R Z5794 u109 109) u124 124),Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R (R Z6749 u68 68) u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,(R Z7474 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z5255,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1752 106),(R Z5968 u68 68),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,(R Z6833 u68 68),Z2613,Z2613⟩,⟨Z3825,(R Z7744 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5488,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1928,(R Z6240 u82 82),Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6995 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1088,Z1088⟩,⟨Z1977,Z6324,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4926,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5656,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z6628,Z2221,Z2221⟩,⟨Z3339,(R Z7297 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,(R (R (R Z5035 u63 63) u109 109) u127 127),Z609,Z609⟩,⟨Z1637,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1637,Z1637⟩,⟨Z2454,(R Z6771 u68 68),Z2454,Z2454⟩,⟨Z3653,(R (R Z7528 u28 28) u82 82),Z3653,Z3653⟩⟩,⟨⟨Z794,Z5292,Z794,Z794⟩,⟨Z1805,Z6044,Z1805,Z1805⟩,⟨(R u116 Z2698 116),(R Z6863 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4548 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6400 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7154,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4963,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5724 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R (R Z6714 u68 68) u75 75),Z2259,Z2259⟩,⟨Z3439,Z7370,Z3439,Z3439⟩⟩,⟨⟨Z660,Z5216,Z660,Z660⟩,⟨(R u1 Z1672 1),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2499,(R (R Z6793 u68 68) u82 82),Z2499,Z2499⟩,⟨Z3735,Z7581,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z830 1),(R Z5418 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,Z6112,Z1833,Z1833⟩,⟨(R u62 Z2774 62),(R Z6901 u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4642 u109 109) u124 124),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6468,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3124,(R Z7198 u75 75),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),Z4980,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R (R Z5742 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2318,(R Z6735 u68 68),Z2318,Z2318⟩,⟨Z3512,Z7441,Z3512,Z3512⟩⟩,⟨⟨(R Z701 u94 94),Z5236,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1724,Z5890,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z6814 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R Z7662 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z958,Z5458,Z958,Z958⟩,⟨Z1893,(R Z6188 u75 75),Z1893,Z1893⟩,⟨(R Z2821 u117 117),(R Z6947 u82 82),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z269,(R (R Z4707 u63 63) u127 127),Z269,Z269⟩,⟨Z1217,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1217,Z1217⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6544 u28 28),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7232 u75 75),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u12 Z548 12),Z5005,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1564,(R Z5800 u124 124),Z1564,Z1564⟩,⟨(R u126 Z2394 126),(R (R Z6753 u68 68) u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,(R Z7494 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),Z5262,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1756 106),(R Z5984 u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2634 u52 52),(R (R Z6839 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R (R Z7759 u28 28) u104 104),Z3835,Z3835⟩⟩,⟨⟨Z1044,(R Z5497 u124 124),Z1044,Z1044⟩,⟨Z1935,Z6252,Z1935,Z1935⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7022 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4466 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R Z5525 u93 93),Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z6340,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7078,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5679 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2237 u75 75),Z6652,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3380,(R Z7309 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z623,(R (R Z5041 u63 63) u127 127),Z623,Z623⟩,⟨Z1649,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1649,Z1649⟩,⟨Z2463,(R Z6776 u68 68),Z2463,Z2463⟩,⟨Z3666,(R (R Z7547 u82 82) u104 104),Z3666,Z3666⟩⟩,⟨⟨Z804,(R Z5296 u124 124),Z804,Z804⟩,⟨Z1815,Z6060,Z1815,Z1815⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),(R Z6868 u68 68),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4594,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z6416,Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z7173 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4967 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5728 u109 109) u117 117),Z1376,Z1376⟩,⟨(R u106 Z2269 106),(R Z6718 u68 68),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3446,(R Z7400 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z666,(R Z5222 u93 93),Z666,Z666⟩,⟨(R u65 Z1692 65),(R Z5857 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u104 104),(R (R Z6798 u68 68) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3742,(R Z7591 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1843 u52 52),(R Z6132 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u62 Z2783 62),(R Z6906 u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4112⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4654,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1189 20),Z5595,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u106 Z2164 106),Z6484,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u62 Z3181 62),(R (R Z7204 u75 75) u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4985,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1470,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2351 62),(R Z6740 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3525,(R Z7449 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨(R Z1736 u42 42),Z5910,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2581 u52 52),(R Z6821 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3786,Z7705,Z3786,Z3786⟩⟩,⟨⟨(R Z968 u84 84),Z5474,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6204 u75 75),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2829,Z6959,Z2829,Z2829⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4718 u63 63) u117 117) u127 127),Z289,Z289⟩,⟨(R Z1229 u84 84),Z5635,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z6568 u28 28),Z2198,Z2198⟩,⟨Z3317,(R (R Z7250 u28 28) u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z555 12),(R Z5010 u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1579 u63 63),(R Z5805 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2405,(R (R Z6757 u68 68) u75 75),Z2405,Z2405⟩,⟨Z3614,(R (R Z7502 u28 28) u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5267 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z6000 u68 68),Z1765,Z1765⟩,⟨(R u116 Z2643 116),(R (R Z6844 u28 28) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3859,Z7799,Z3859,Z3859⟩⟩,⟨⟨Z1050,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1050,Z1050⟩,⟨Z1949,Z6268,Z1949,Z1949⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7038 u75 75),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4400 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5510 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1969,Z6292,Z1969,Z1969⟩,⟨(R u116 Z2909 116),(R (R Z7048 u75 75) u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z296,(R (R (R Z4730 u63 63) u124 124) u127 127),Z296,Z296⟩,⟨(R Z1234 u84 84),(R (R Z5646 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2208,Z6588,Z2208,Z2208⟩,⟨Z3322,(R (R Z7267 u75 75) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5025 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5814 u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2434,(R (R Z6763 u68 68) u75 75),Z2434,Z2434⟩,⟨Z3632,(R Z7513 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u12 Z771 12),Z5282,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1790,(R (R Z6012 u68 68) u104 104),Z1790,Z1790⟩,⟨(R u116 Z2648 116),(R Z6852 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3864,Z7819,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4518,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5540 u93 93) u124 124),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z6364 u28 28) u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z7102 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4936 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R (R Z5701 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2242,(R Z6676 u104 104),Z2242,Z2242⟩,⟨Z3388,Z7326,Z3388,Z3388⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5051 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5837 u63 63) u109 109) u124 124) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2480 u64 64),(R (R Z6783 u28 28) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3677,Z7567,Z3677,Z3677⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5302 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨Z2731,(R (R Z6875 u68 68) u104 104),Z2731,Z2731⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5575 u93 93) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z6436,Z2053,Z2053⟩,⟨(R u121 Z3059 121),(R Z7185 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4973 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1393 u75 75),Z5733,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2296,(R Z6725 u68 68),Z2296,Z2296⟩,⟨Z3458,Z7411,Z3458,Z3458⟩⟩,⟨⟨Z678,(R Z5229 u93 93),Z678,Z678⟩,⟨(R u65 Z1701 65),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z6805 u68 68) u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,Z7614,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z877 20),Z5437,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6152 u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u62 Z2792 62),Z6921,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R Z5617 u109 109),Z1197,Z1197⟩,⟨(R u106 Z2175 106),Z6508,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7216 u75 75),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4991,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u62 Z1515 62),(R Z5790 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2368 62),(R Z6745 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,Z7464,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z5247,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),(R Z5959 u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2589 116),(R Z6830 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u20 Z982 20),(R Z5482 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6224 u75 75),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2850 u63 63),(R Z6987 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5515 u93 93),Z1082,Z1082⟩,⟨(R Z1974 u104 104),Z6308,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2928 u104 104),Z7059,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4923 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5652 u63 63) u124 124) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2216,(R Z6612 u104 104),Z2216,Z2216⟩,⟨Z3328,(R (R Z7284 u75 75) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z5032 u109 109) u117 117),Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5818 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6767 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3645,(R (R Z7524 u28 28) u82 82),Z3645,Z3645⟩⟩,⟨⟨Z782,(R (R Z5288 u109 109) u117 117),Z782,Z782⟩,⟨Z1796,Z6032,Z1796,Z1796⟩,⟨Z2665,(R Z6859 u68 68),Z2665,Z2665⟩,⟨Z3874,Z7850,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4540 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5553 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6380 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4957,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,Z5718,Z1361,Z1361⟩,⟨Z2250,Z6705,Z2250,Z2250⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩,⟨⟨Z655,(R (R Z5055 u63 63) u127 127),Z655,Z655⟩,⟨Z1659,(R Z5843 u117 117),Z1659,Z1659⟩,⟨Z2487,(R (R Z6788 u68 68) u104 104),Z2487,Z2487⟩,⟨Z3716,(R Z7573 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z819 1),(R Z5310 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1827,(R Z6103 u75 75),Z1827,Z1827⟩,⟨Z2741,(R Z6882 u68 68),Z2741,Z2741⟩,Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5581 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6456 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7195 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4977 u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,(R Z5739 u117 117),Z1450,Z1450⟩,⟨Z2310,(R Z6732 u68 68),Z2310,Z2310⟩,⟨Z3501,Z7419,Z3501,Z3501⟩⟩,⟨⟨Z689,(R (R Z5233 u93 93) u124 124),Z689,Z689⟩,⟨Z1712,(R (R (R Z5872 u63 63) u124 124) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6810 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R (R Z7647 u28 28) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z922 20),Z5447,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1877,(R Z6176 u75 75),Z1877,Z1877⟩,⟨(R u126 Z2815 126),Z6937,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4210⟩⟩,⟨⟨⟨Z266,(R (R Z4692 u63 63) u127 127),Z266,Z266⟩,⟨Z1206,Z5622,Z1206,Z1206⟩,⟨(R (R u106 Z2185 106) u122 122),Z6524,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u126 Z3201 126),(R Z7224 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5001 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1554,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R (R (R Z6750 u68 68) u75 75) u82 82),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,(R Z7479 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5257 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1753 106),(R Z5972 u68 68),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2625,(R (R Z6834 u68 68) u104 104),Z2625,Z2625⟩,⟨Z3829,(R (R Z7749 u28 28) u104 104),Z3829,Z3829⟩⟩,⟨⟨Z1023,Z5489,Z1023,Z1023⟩,⟨Z1931,Z6244,Z1931,Z1931⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6996 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z5521 u93 93),Z1093,Z1093⟩,⟨(R u7 Z1981 7),Z6328,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z7073,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4928,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1317 90),(R Z5659 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2223,Z6632,Z2223,Z2223⟩,⟨Z3372,Z7298,Z3372,Z3372⟩⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨Z1638,(R (R Z5826 u109 109) u124 124),Z1638,Z1638⟩,⟨Z2456,(R Z6772 u68 68),Z2456,Z2456⟩,⟨Z3656,(R (R Z7530 u28 28) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z798,Z5293,Z798,Z798⟩,⟨Z1808,(R Z6048 u82 82),Z1808,Z1808⟩,⟨(R u116 Z2704 116),(R (R Z6864 u68 68) u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4550 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2024 u104 104),Z6404,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z7155,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4964 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R Z5725 u109 109),Z1369,Z1369⟩,⟨(R u12 Z2260 12),(R Z6715 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3441,(R Z7383 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z663,(R Z5218 u117 117),Z663,Z663⟩,⟨(R u1 Z1674 1),(R (R Z5851 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2501 u104 104),(R (R Z6794 u68 68) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3737,(R Z7583 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5423 u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6120,Z1836,Z1836⟩,⟨(R u62 Z2777 62),(R Z6902 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4096⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4644 u109 109) u124 124),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6472,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7199 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,Z4982,Z440,Z440⟩,⟨Z1461,(R (R Z5746 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2319,(R Z6737 u68 68),Z2319,Z2319⟩,⟨Z3515,(R Z7445 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z702 u94 94),Z5238,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1731,Z5894,Z1731,Z1731⟩,⟨(R Z2556 u117 117),(R Z6815 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3780,(R Z7668 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R Z964 u84 84),(R Z5462 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z6192 u75 75),Z1894,Z1894⟩,⟨Z2825,(R Z6948 u82 82),Z2825,Z2825⟩,Z4226⟩⟩,⟨⟨⟨Z270,(R Z4710 u117 117),Z270,Z270⟩,⟨Z1223,Z5632,Z1223,Z1223⟩,⟨Z2189,(R Z6548 u28 28),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R (R Z7243 u75 75) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z550 12),Z5006,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1574,(R (R Z5801 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2401,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2401,Z2401⟩,⟨Z3609,(R (R Z7496 u82 82) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R Z5264 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5988 u68 68),Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R (R Z6840 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3839,(R (R Z7762 u28 28) u104 104),Z3839,Z3839⟩⟩,⟨⟨Z1046,(R (R Z5498 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1937,(R Z6256 u28 28),Z1937,Z1937⟩,⟨Z2878,Z7023,Z2878,Z2878⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4478,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z5527 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6348,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7079,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4932,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2238 u75 75),(R Z6656 u104 104),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3382,(R (R Z7310 u28 28) u82 82),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z5045 u124 124),Z625,Z625⟩,⟨Z1650,(R (R Z5832 u109 109) u117 117),Z1650,Z1650⟩,⟨Z2469,(R (R Z6779 u68 68) u82 82),Z2469,Z2469⟩,⟨Z3671,(R Z7548 u82 82),Z3671,Z3671⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5297 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1816,(R Z6064 u28 28),Z1816,Z1816⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R Z6869 u68 68) u104 104),(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R u116 (R Z2717 u84 84) 116) u124 124)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z6420,Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R (R Z7174 u75 75) u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4968 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1388 u75 75),(R Z5729 u109 109),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u106 Z2270 106),(R Z6719 u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3451,(R (R Z7401 u28 28) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z667,(R Z5224 u93 93),Z667,Z667⟩,⟨(R u65 Z1694 65),(R (R Z5858 u117 117) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u104 104),(R (R Z6799 u68 68) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3750,(R Z7596 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z856 65),Z5431,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨(R u62 Z2786 62),(R (R Z6907 u28 28) u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4662,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5597 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u106 Z2166 106),Z6492,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u62 Z3183 62),(R (R (R Z7205 u28 28) u75 75) u82 82),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4986,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1472,(R Z5750 u124 124),Z1472,Z1472⟩,⟨(R u62 Z2356 62),(R Z6741 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3528,(R Z7450 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),Z5242,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1740 106),Z5918,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2582 u52 52),(R Z6822 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3789,(R Z7707 u104 104),Z3789,Z3789⟩⟩,⟨⟨Z969,Z5475,Z969,Z969⟩,⟨(R Z1919 u109 109),(R Z6208 u75 75),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2837,Z6965,Z2837,Z2837⟩,Z4244⟩⟩,⟨⟨⟨Z292,(R (R (R Z4719 u63 63) u117 117) u127 127),Z292,Z292⟩,⟨(R Z1230 u84 84),(R (R Z5637 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2200,Z6572,Z2200,Z2200⟩,⟨Z3318,(R (R Z7253 u28 28) u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5011 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5806 u63 63) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2412,(R (R Z6758 u68 68) u75 75),Z2412,Z2412⟩,⟨Z3615,(R Z7503 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z754 u75 75),(R Z5277 u109 109),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1773,(R Z6004 u68 68),Z1773,Z1773⟩,⟨(R u116 Z2644 116),(R (R Z6845 u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3860,Z7800,Z3860,Z3860⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5506 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1956,Z6272,Z1956,Z1956⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7039 u75 75) u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4408 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5512 u93 93),Z1076,Z1076⟩,⟨(R Z1971 u104 104),(R Z6296 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2911 116),(R Z7049 u75 75),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z297,(R (R (R Z4731 u63 63) u124 124) u127 127),Z297,Z297⟩,⟨Z1235,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2212,Z6592,Z2212,Z2212⟩,⟨Z3323,(R (R Z7273 u75 75) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5027 u124 124),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1606,(R (R Z5815 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6764 u68 68),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3633,(R Z7515 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z774,(R Z5283 u124 124),Z774,Z774⟩,⟨Z1791,(R Z6016 u68 68),Z1791,Z1791⟩,⟨(R u116 Z2649 116),(R Z6856 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3866,(R Z7823 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4524 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6368 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R Z7123 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4952 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5702 u117 117),Z1358,Z1358⟩,⟨Z2247,(R Z6680 u104 104),Z2247,Z2247⟩,⟨Z3390,Z7332,Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R Z5052 u117 117) u124 124),Z652,Z652⟩,⟨(R Z1655 u94 94),Z5840,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2481,(R Z6785 u68 68),Z2481,Z2481⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z811,(R Z5303 u117 117),Z811,Z811⟩,⟨Z1822,(R Z6084 u104 104),Z1822,Z1822⟩,⟨Z2732,(R (R Z6877 u68 68) u104 104),Z2732,Z2732⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4618 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z6440,Z2054,Z2054⟩,⟨(R u121 Z3060 121),(R (R Z7188 u75 75) u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4974 u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u90 Z1421 90),(R Z5734 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2299,(R (R Z6726 u68 68) u104 104),Z2299,Z2299⟩,⟨Z3469,Z7412,Z3469,Z3469⟩⟩,⟨⟨Z679,(R Z5230 u93 93),Z679,Z679⟩,⟨(R u65 Z1703 65),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R Z6806 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3760,(R Z7623 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u20 Z880 20),Z5440,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z6922 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4682,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1199 20),Z5618,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u106 Z2177 106),Z6512,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3195 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4994 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1516 62),(R (R Z5792 u109 109) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2370 u42 42),(R Z6747 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3574,(R Z7469 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z5252,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1749 106),(R Z5960 u68 68),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2598 116),(R Z6831 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3823,(R Z7742 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5486 u109 109) u124 124),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1924,(R Z6232 u75 75),Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z6988,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1084,(R (R Z5517 u93 93) u117 117),Z1084,Z1084⟩,⟨Z1975,(R Z6312 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2938 57),Z7061,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4924,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5654,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2217,Z6616,Z2217,Z2217⟩,⟨Z3335,(R Z7287 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z605,(R Z5033 u109 109),Z605,Z605⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5819 u109 109) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),(R Z6768 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3647,(R (R Z7525 u28 28) u82 82),Z3647,Z3647⟩⟩,⟨⟨Z787,(R (R Z5290 u109 109) u124 124),Z787,Z787⟩,⟨Z1797,(R Z6036 u75 75),Z1797,Z1797⟩,⟨(R u116 Z2693 116),(R Z6860 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5557 u93 93) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R Z6384 u82 82) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7145,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4959,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5719,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2251 12),Z6708,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3430,(R Z7338 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z656,(R (R (R Z5056 u63 63) u124 124) u127 127),Z656,Z656⟩,⟨(R u1 Z1663 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,(R Z6789 u68 68),Z2490,Z2490⟩,⟨Z3719,Z7577,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5311 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z6104 u75 75),Z1829,Z1829⟩,⟨Z2744,Z6892,Z2744,Z2744⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4636 u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6460,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7196 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,Z5740,Z1455,Z1455⟩,⟨Z2313,(R Z6733 u68 68),Z2313,Z2313⟩,⟨Z3503,Z7420,Z3503,Z3503⟩⟩,⟨⟨Z691,(R (R (R Z5234 u63 63) u93 93) u127 127),Z691,Z691⟩,⟨Z1715,(R Z5874 u68 68),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z6811 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z7654,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5453 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,(R (R Z6180 u75 75) u82 82),Z1879,Z1879⟩,⟨(R u126 Z2816 126),Z6938,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4218⟩⟩,⟨⟨⟨Z267,(R Z4702 u124 124),Z267,Z267⟩,⟨Z1210,(R (R Z5624 u63 63) u127 127),Z1210,Z1210⟩,⟨(R (R u106 Z2186 106) u122 122),Z6532,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3202 126),(R Z7227 u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,Z5003,Z519,Z519⟩,⟨Z1558,Z5796,Z1558,Z1558⟩,⟨(R u126 (R u106 Z2391 106) 126),(R (R Z6751 u68 68) u75 75),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3593,(R Z7489 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R Z5260 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R (R Z5976 u68 68) u82 82),Z1754,Z1754⟩,⟨Z2630,(R Z6835 u68 68),Z2630,Z2630⟩,⟨Z3830,(R Z7750 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z1032,Z5491,Z1032,Z1032⟩,⟨Z1933,Z6245,Z1933,Z1933⟩,⟨(R (R Z2875 u117 117) u127 127),Z7003,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z5523 u93 93),Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R Z6332 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4929 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5662 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2226,(R Z6636 u104 104),Z2226,Z2226⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩,⟨⟨Z620,(R Z5038 u117 117),Z620,Z620⟩,⟨Z1639,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1639,Z1639⟩,⟨Z2459,(R (R Z6774 u68 68) u104 104),Z2459,Z2459⟩,⟨Z3658,(R Z7539 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z799,(R Z5294 u117 117),Z799,Z799⟩,⟨Z1813,Z6052,Z1813,Z1813⟩,⟨(R (R u116 Z2713 116) u124 124),(R Z6865 u68 68),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4552 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z6408,Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R Z7163 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4965 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5726 u109 109),Z1372,Z1372⟩,⟨(R u12 Z2261 12),(R Z6716 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,(R Z7398 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z664,(R Z5220 u124 124),Z664,Z664⟩,⟨(R u1 Z1675 1),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2502 u104 104),(R (R Z6795 u68 68) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3738,Z7584,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5427 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),Z6124,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2780 62),(R (R Z6903 u75 75) u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4100⟩⟩,⟨⟨⟨Z194,(R (R (R Z4646 u63 63) u109 109) u127 127),Z194,Z194⟩,⟨Z1182,Z5589,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z6476 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7202 u75 75) u82 82),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4983 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1464,(R Z5747 u117 117),Z1464,Z1464⟩,⟨Z2320,(R (R Z6738 u28 28) u68 68),Z2320,Z2320⟩,⟨Z3519,(R Z7446 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),(R Z5239 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u42 42),Z5902,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,(R Z6818 u68 68),Z2560,Z2560⟩,⟨Z3782,(R Z7688 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5463 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,(R (R Z6196 u28 28) u75 75),Z1895,Z1895⟩,⟨Z2826,(R Z6950 u82 82),Z2826,Z2826⟩,Z4230⟩⟩,⟨⟨⟨Z271,(R Z4712 u117 117),Z271,Z271⟩,⟨Z1224,Z5633,Z1224,Z1224⟩,⟨Z2194,(R (R Z6552 u28 28) u104 104),Z2194,Z2194⟩,⟨(R u126 Z3305 126),(R Z7244 u75 75),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5008 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1577 u63 63),Z5802,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,(R (R Z6755 u68 68) u75 75),Z2402,Z2402⟩,⟨Z3610,(R Z7497 u82 82),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),Z5265,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1758 106),(R (R Z5992 u28 28) u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 Z2640 116),(R (R Z6841 u28 28) u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩,⟨⟨Z1047,(R (R Z5502 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1945,Z6260,Z1945,Z1945⟩,⟨Z2881,Z7035,Z2881,Z2881⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4486,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R (R Z5528 u93 93) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z6352 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7088 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4933 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5692 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2239 u75 75),Z6660,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5046 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1651,(R (R (R Z5833 u109 109) u117 117) u124 124),Z1651,Z1651⟩,⟨Z2472,(R Z6780 u68 68),Z2472,Z2472⟩,⟨Z3672,(R (R Z7557 u82 82) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z806 u76 76),(R Z5299 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u124 124),(R Z6870 u68 68),(R (R u116 (R Z2718 u84 84) 116) u124 124),(R (R u116 (R Z2718 u84 84) 116) u124 124)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5569 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,Z6424,Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z7176 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4970 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u75 75),(R (R Z5730 u109 109) u124 124),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2273,(R Z6720 u68 68),Z2273,Z2273⟩,⟨Z3452,(R Z7404 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z675,(R Z5226 u93 93),Z675,Z675⟩,⟨(R u65 Z1695 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u104 104),(R (R Z6800 u68 68) u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3754,Z7605,Z3754,Z3754⟩⟩,⟨⟨(R Z859 u82 82),Z5434,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u116 Z1847 116),Z6140,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2787 62),(R Z6918 u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1194 20),Z5601,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u106 Z2169 106),(R Z6496 u28 28),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u62 Z3191 62),(R (R (R Z7210 u75 75) u82 82) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4987 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u62 Z1504 62),(R (R Z5751 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2358 62),(R Z6742 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z5244,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5930,Z1741,Z1741⟩,⟨Z2585,(R (R Z6824 u68 68) u104 104),Z2585,Z2585⟩,⟨Z3801,(R Z7713 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z971 20),Z5476,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1920 u117 117),(R Z6212 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2838,Z6976,Z2838,Z2838⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4720 u63 63) u117 117) u127 127),Z293,Z293⟩,⟨(R Z1231 u84 84),Z5638,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2202,Z6576,Z2202,Z2202⟩,⟨Z3319,(R (R Z7254 u28 28) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z559 12),(R Z5021 u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5810 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2425 u63 63),(R (R (R Z6759 u68 68) u75 75) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3616,(R Z7506 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z758,Z5278,Z758,Z758⟩,⟨Z1779,(R Z6008 u68 68),Z1779,Z1779⟩,⟨(R u116 Z2645 116),(R Z6848 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3861,(R Z7803 u104 104),Z3861,Z3861⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5507 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z6276 u104 104),Z1957,Z1957⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7040 u75 75),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4412 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R (R Z5513 u93 93) u109 109),Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z6300,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z2917 116),(R Z7050 u75 75),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z298,(R (R (R Z4732 u63 63) u124 124) u127 127),Z298,Z298⟩,⟨(R u57 Z1248 57),(R Z5650 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6600,Z2213,Z2213⟩,⟨Z3324,(R Z7274 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5028 u63 63) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1608,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1608,Z1608⟩,⟨(R Z2449 u109 109),(R (R Z6765 u68 68) u82 82),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3642,(R Z7516 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5284 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1793,(R Z6020 u68 68),Z1793,Z1793⟩,⟨Z2655,(R Z6857 u68 68),Z2655,Z2655⟩,⟨Z3868,(R Z7824 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5551 u93 93) u109 109),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2016 71),(R Z6372 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4953,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1359,Z1359⟩,⟨Z2248,(R Z6688 u104 104),Z2248,Z2248⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z653,(R (R (R Z5053 u63 63) u117 117) u127 127),Z653,Z653⟩,⟨(R Z1656 u94 94),(R Z5841 u124 124),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2484,(R Z6786 u68 68),Z2484,Z2484⟩,⟨Z3690,Z7569,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5308 u117 117) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z6092,Z1823,Z1823⟩,⟨Z2735,(R Z6878 u68 68),Z2735,Z2735⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z6448,Z2055,Z2055⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7192 u28 28) u75 75),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z387,(R (R Z4975 u93 93) u117 117),Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5736 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2304,(R Z6727 u68 68),Z2304,Z2304⟩,⟨Z3470,(R Z7413 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z5231 u93 93) u117 117),Z680,Z680⟩,⟨(R u65 Z1704 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z6807 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3761,Z7627,Z3761,Z3761⟩⟩,⟨⟨Z917,(R (R Z5442 u63 63) u127 127),Z917,Z917⟩,⟨Z1874,Z6168,Z1874,Z1874⟩,⟨(R u126 Z2812 126),Z6923,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4204⟩⟩,⟨⟨⟨Z247,Z4684,Z247,Z247⟩,⟨(R u20 Z1200 20),Z5619,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u106 Z2180 106),(R Z6516 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u126 Z3197 126),(R (R Z7222 u75 75) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4995,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 Z1520 62),(R Z5793 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R (R Z6748 u68 68) u75 75),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3579,Z7470,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z5254 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R (R Z5964 u68 68) u75 75),Z1750,Z1750⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6832 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3824,(R (R Z7743 u28 28) u104 104),Z3824,Z3824⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1925,Z6236,Z1925,Z1925⟩,⟨Z2858,(R Z6993 u28 28),Z2858,Z2858⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,(R Z5518 u93 93),Z1086,Z1086⟩,⟨(R Z1976 u104 104),Z6316,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7063 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4925,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5655 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6620,Z2220,Z2220⟩,⟨Z3337,Z7294,Z3337,Z3337⟩⟩,⟨⟨Z606,(R (R Z5034 u109 109) u124 124),Z606,Z606⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5821 u109 109) u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6770 u68 68),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3651,(R (R (R Z7526 u28 28) u82 82) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z788,(R (R (R Z5291 u63 63) u109 109) u127 127),Z788,Z788⟩,⟨Z1799,Z6040,Z1799,Z1799⟩,⟨(R u116 Z2695 116),(R Z6862 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4544,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z6392 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4960,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5723 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6713 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩,⟨⟨Z657,(R Z5208 u93 93),Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5848 u117 117) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2493,(R Z6790 u68 68),Z2493,Z2493⟩,⟨Z3733,(R Z7578 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨Z2772,(R Z6896 u104 104),Z2772,Z2772⟩,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4640 u109 109),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6464,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7197 u75 75) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4979,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1458,(R Z5741 u124 124),Z1458,Z1458⟩,⟨Z2316,(R (R Z6734 u68 68) u82 82),Z2316,Z2316⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩,⟨⟨Z693,Z5235,Z693,Z693⟩,⟨Z1718,(R Z5886 u75 75),Z1718,Z1718⟩,⟨(R u121 Z2547 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7659,Z3776,Z3776⟩⟩,⟨⟨Z943,Z5457,Z943,Z943⟩,⟨Z1888,(R Z6184 u75 75),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6940,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z4706 u63 63) u127 127),Z268,Z268⟩,⟨Z1212,(R Z5625 u109 109),Z1212,Z1212⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6536 u28 28),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u126 Z3207 126),(R (R Z7228 u28 28) u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5004 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1559,(R Z5798 u117 117),Z1559,Z1559⟩,⟨(R u126 (R u106 Z2393 106) 126),(R (R Z6752 u68 68) u75 75),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3595,(R (R Z7491 u28 28) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z5261,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1755 106),(R Z5980 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2632,(R Z6836 u68 68),Z2632,Z2632⟩,⟨Z3833,(R (R Z7754 u28 28) u104 104),Z3833,Z3833⟩⟩,⟨⟨Z1038,(R (R Z5493 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1934,Z6248,Z1934,Z1934⟩,⟨(R Z2876 u127 127),Z7018,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5524 u93 93) u109 109),Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z6336,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),(R Z7077 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4930,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5673,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,⟨Z3375,(R Z7308 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z5040 u124 124),Z621,Z621⟩,⟨Z1640,(R (R Z5830 u109 109) u124 124),Z1640,Z1640⟩,⟨Z2461,(R Z6775 u68 68),Z2461,Z2461⟩,⟨Z3663,(R (R Z7541 u82 82) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z800,Z5295,Z800,Z800⟩,⟨Z1814,Z6056,Z1814,Z1814⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R Z6866 u68 68),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4590 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z6412 u28 28),Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R Z7166 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4966 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,(R Z5727 u109 109),Z1374,Z1374⟩,⟨(R u12 Z2262 12),(R (R Z6717 u68 68) u82 82),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3445,(R Z7399 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z665,(R (R Z5221 u63 63) u127 127),Z665,Z665⟩,⟨(R u65 Z1689 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2503,(R (R (R Z6796 u28 28) u68 68) u82 82),Z2503,Z2503⟩,⟨Z3739,(R Z7590 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5429 u93 93) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),Z6128,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2781 62),(R Z6905 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),Z5591,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2125 121),Z6480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7203 u75 75) u82 82),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u106 Z473 106),Z4984,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1469,(R (R Z5748 u117 117) u124 124),Z1469,Z1469⟩,⟨Z2348,(R Z6739 u68 68),Z2348,Z2348⟩,⟨Z3522,(R (R Z7448 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z704 u94 94),Z5240,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1735,Z5906,Z1735,Z1735⟩,⟨Z2579,(R Z6820 u68 68),Z2579,Z2579⟩,⟨Z3783,Z7698,Z3783,Z3783⟩⟩,⟨⟨(R Z967 u84 84),(R Z5473 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z6200 u75 75),Z1897,Z1897⟩,⟨Z2828,(R Z6955 u82 82),Z2828,Z2828⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨Z288,(R (R Z4716 u117 117) u124 124),Z288,Z288⟩,⟨Z1228,(R Z5634 u117 117),Z1228,Z1228⟩,⟨Z2196,(R Z6560 u28 28),Z2196,Z2196⟩,⟨(R u126 Z3306 126),(R Z7245 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z553 12),Z5009,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1578 u63 63),(R Z5803 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2403,(R (R Z6756 u68 68) u75 75),Z2403,Z2403⟩,⟨Z3613,(R Z7501 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z5266 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z5996 u68 68),Z1761,Z1761⟩,⟨(R u116 Z2642 116),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3858,(R Z7798 u104 104),Z3858,Z3858⟩⟩,⟨⟨Z1049,(R (R Z5504 u117 117) u124 124),Z1049,Z1049⟩,⟨Z1948,Z6264,Z1948,Z1948⟩,⟨Z2888,(R Z7037 u75 75),Z2888,Z2888⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4506 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z6356 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R (R Z7090 u82 82) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4934,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1352,(R Z5694 u117 117),Z1352,Z1352⟩,⟨(R Z2240 u75 75),Z6664,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5047 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1652,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1652,Z1652⟩,⟨(R Z2475 u64 64),(R Z6781 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3674,(R Z7561 u82 82),Z3674,Z3674⟩⟩,⟨⟨(R Z807 u76 76),Z5300,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,Z6072,Z1818,Z1818⟩,⟨Z2722,(R Z6871 u68 68),Z2722,Z2722⟩,Z3955⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4606 u117 117),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1149 7),(R (R Z5570 u93 93) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z6428,Z2048,Z2048⟩,⟨(R u57 Z3034 57),(R (R Z7178 u28 28) u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4971 u93 93) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u75 75),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u106 Z2279 106),(R Z6723 u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3454,(R Z7407 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z676,(R (R Z5227 u93 93) u109 109),Z676,Z676⟩,⟨(R u65 Z1698 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2507,Z2507⟩,⟨Z3756,(R Z7607 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z868 20),(R Z5435 u109 109),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u116 Z1852 116),Z6144,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 Z2789 62),Z6919,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1195 20),Z5602,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u106 Z2171 106),Z6500,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u62 Z3192 62),(R (R Z7211 u75 75) u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4988,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u62 Z1509 62),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2362 62),(R (R Z6743 u68 68) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3534,Z7462,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R Z5245 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1743 106),(R Z5956 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2586 u52 52),(R Z6825 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3803,Z7714,Z3803,Z3803⟩⟩,⟨⟨(R u20 Z973 20),Z5478,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z6216 u75 75) u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2848,Z6978,Z2848,Z2848⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨Z294,(R Z4722 u124 124),Z294,Z294⟩,⟨Z1232,Z5640,Z1232,Z1232⟩,⟨Z2206,Z6580,Z2206,Z2206⟩,⟨Z3320,(R Z7262 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z561 12),Z5022,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5812 u117 117) u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2427 u63 63),(R (R Z6760 u68 68) u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3619,(R Z7508 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z759 12),Z5279,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,(R (R Z6009 u68 68) u104 104),Z1787,Z1787⟩,⟨(R u116 Z2646 116),(R Z6849 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3862,(R Z7808 u104 104),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5508 u63 63) u124 124) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1960,Z6280,Z1960,Z1960⟩,⟨(R u116 Z2905 116),(R (R Z7043 u28 28) u75 75),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31425 ok31425)
