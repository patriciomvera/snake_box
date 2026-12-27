import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s21426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172044) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 828750301761896460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107603027) (lf 3326247)) (node (node (lf 1188989885118226438) (lf 136347495497782) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450033) (lf 5903651740395191353366) (lf 1450033) (lf 1450033)) (lf 140202833862875) (lf 3277151)) (node (node (lf 792721505079361672) (lf 9150621008329054142554) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 96114251527134608856825886) (lf 999887084515360800) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1859787) (lf 1138800)) (node (node (lf 1279038238836817932) (lf 828755799051681800) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964805) (lf 1071964475802632260) (lf 48933166964805) (lf 48933166964805)) (lf 3113076) (lf 1144040758518464614))) (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 7969759128750899150860) (lf 11208532105) (lf 11208532105)) (lf 118761551708356) (lf 3522869)) (node (node (lf 42334217805837) (lf 9371954898024021098554) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 999900282413105174) (lf 12550840499) (lf 12550840499)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 46731190509587) (lf 5534653800828964536328) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356162593) (lf 792723699739787300) (lf 35738356162593) (lf 35738356162593)) (lf 16040911023) (lf 98961147199499)) (node (node (lf 4228112411) (lf 7453340364479616499720) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 8191246185913173721150) (lf 48933703852041) (lf 48933703852041)) (lf 3252619) (lf 442412))) (node (node (node (lf 1409359877) (lf 85769423978524) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 5682272796012252938260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120967257) (lf 3195205)) (node (node (lf 1187979) (lf 119852807848008) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 7231844337501482516506) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 6124994647185017716744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13356277955) (lf 999900283486847014) (lf 13356277955) (lf 13356277955)) (lf 2023651) (lf 116553870278663)) (node (node (lf 53330676293663) (lf 999873890375827464) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336231399437) (lf 999917870841004112) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 12482723894))) (node (node (node (lf 11074183301) (lf 1035926877858742324) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 6493992585651732906004) (lf 3154468903) (lf 3154468903)) (lf 122610245066907) (lf 3490125)) (node (node (lf 1140957193) (lf 7517012040) (lf 1140957193) (lf 1140957193)) (node (lf 102816351084699) (lf 891797393983979546) (lf 102816351084699) (lf 102816351084699)) (lf 1108016365720617126) (lf 12886007872)) (node (node (lf 102815008792731) (lf 720650712538939400) (lf 102815008792731) (lf 102815008792731)) (node (lf 14228693186) (lf 972878686393663536) (lf 14228693186) (lf 14228693186)) (lf 8523800679) (lf 1144030862913814612)) (node (node (lf 8265006124671624773776) (lf 8191020978444014092300) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14966972619) (lf 3293463) (lf 116561118134336)))) (node (node (node (node (lf 548869) (lf 17046683724) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 6272631652368769122316) (lf 12148056197) (lf 12148056197)) (lf 14295916691) (lf 3375405)) (node (node (lf 106507) (lf 123152013983798) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 7010456384819777716246) (lf 62126769446929) (lf 62126769446929)) (lf 140202699612367) (lf 3490145)) (node (node (lf 1812127763) (lf 9371981940512506298464) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117051) (lf 828755800930730020) (lf 140200686117051) (lf 140200686117051)) (lf 15235375275) (lf 810733704162213916)) (node (node (lf 88521223348365) (lf 8191120055436793167880) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436416071) (lf 1071965575314260038) (lf 5436416071) (lf 5436416071)) (lf 1720444884563640382) (lf 10469343260))) (node (node (node (lf 1204359) (lf 15435874404) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 7305703363693911605260) (lf 12416589989) (lf 12416589989)) (lf 6376071239) (lf 3359035)) (node (node (lf 81000834017453136398098442) (lf 1144016568390025274) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 7305793441184017317910) (lf 12550824083) (lf 12550824083)) (lf 15101313240) (lf 3408249)) (node (node (lf 10182981046450943836164) (lf 6272523563778688778248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389089) (lf 7305793448880598712356) (lf 106115691389089) (lf 106115691389089)) (lf 1144045712428351662) (lf 9328754742)) (node (node (lf 6375858207) (lf 7305793433487435923464) (lf 6375858207) (lf 6375858207)) (node (lf 50033081294923) (lf 891820483728162884) (lf 50033081294923) (lf 50033081294923)) (lf 3449251) (lf 14227767340))) (node (node (node (lf 2483134469) (lf 123151745351724) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 6051225691885624573972) (lf 837765199679471754) (lf 837765199679471754)) (lf 136904298930389) (lf 3162439)) (node (node (lf 1695889) (lf 116554944118856) (lf 1695889) (lf 1695889)) (node (lf 136902151184565) (lf 6493992588950267789338) (lf 136902151184565) (lf 136902151184565)) (lf 61029808136231) (lf 3539327)) (node (node (lf 86871553228934) (lf 7453160220494521352200) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 8191246172719034187814) (lf 13624729795) (lf 13624729795)) (lf 1859763) (lf 116557561364556)) (node (node (lf 87046201075363972919820304) (lf 5903624713299868942348) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1695823) (lf 3162383) (lf 15033172022))) (node (node (node (lf 73735) (lf 1008908577555300406) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 6494019607249497178132) (lf 7449468967) (lf 7449468967)) (lf 122060489179290) (lf 3260753)) (node (node (lf 2214731785) (lf 1144040757645852744) (lf 2214731785) (lf 2214731785)) (node (lf 102816283967642) (lf 855785095008075808) (lf 102816283967642) (lf 102816283967642)) (lf 6913040457) (lf 1138764)) (node (node (lf 120409073901723) (lf 7305649318299359805448) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561454579844) (lf 972874282441506864) (lf 116561454579844) (lf 116561454579844)) (lf 17114800375) (lf 1117012563684425818)) (node (node (lf 2617548835) (lf 6272568601973985820684) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3277083) (lf 12885819456)))) (node (node (node (node (lf 286731) (lf 14227996756) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 7969732107153134878732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1744981) (lf 3522861)) (node (node (lf 1155211) (lf 139646433263670) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678096) (lf 6493992586751244533782) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1144037465621479582) (lf 3309929)) (node (node (lf 14161191059) (lf 136347495825508) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866527) (lf 7453250307880231714852) (lf 140200551866527) (lf 140200551866527)) (lf 62129856897071) (lf 1116978478823964700)) (node (node (lf 86321998758028) (lf 891813890416492552) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528713) (lf 999917876880851032) (lf 4899528713) (lf 4899528713)) (lf 140203773386943) (lf 116558702215196))) (node (node (node (lf 1335435) (lf 15435956326) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 882806691430170636) (lf 101166882275492) (lf 101166882275492)) (lf 6376022039) (lf 3162431)) (node (node (lf 85771370446980) (lf 1116998268757803072) (lf 85771370446980) (lf 85771370446980)) (node (lf 1387172460461703188) (lf 8781541974282720559126) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6913024035) (lf 3375485)) (node (node (lf 99516339626117) (lf 7305541231908302716936) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115624272032) (lf 828755801064947750) (lf 106115624272032) (lf 106115624272032)) (lf 7583965233) (lf 126452897726518)) (node (node (lf 14966595743) (lf 8191237149027105013768) (lf 14966595743) (lf 14966595743)) (node (lf 12175256455500821782538) (lf 972885277557784644) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 3178761) (lf 12080037940))) (node (node (node (lf 4630814725) (lf 116555749425196) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7010456383720266088468) (lf 26941055082509) (lf 26941055082509)) (lf 16644833497) (lf 3342663)) (node (node (lf 1302663) (lf 1144030862041055304) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 6494019610548032061466) (lf 1531963) (lf 1531963)) (lf 135805726941383) (lf 10470121500)) (node (node (lf 50031738724379) (lf 828747002958528520) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 7231916403891613597738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958565) (lf 136348770959436)) (node (node (lf 123708011454623) (lf 6493920523659648335884) (lf 123708011454623) (lf 123708011454623)) (lf 7449747535) (lf 3293455) (lf 17046683702))) (node (node (node (lf 1122439) (lf 1008911876090232886) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 8781415872393642328084) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 3490133)) (node (node (lf 5436088337) (lf 1117009263874310228) (lf 5436088337) (lf 5436088337)) (node (lf 35738356244527) (lf 972878685319921696) (lf 35738356244527) (lf 35738356244527)) (lf 8121098341) (lf 14630871130)) (node (node (lf 8043618171440365453450) (lf 7010510420318724866056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 104465953325118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 1117015861950873696)) (node (node (lf 11476967587) (lf 6272586616372495335436) (lf 11476967587) (lf 11476967587)) (lf 62128917192781) (lf 3211553) (lf 14630469704)))) (node (node (node (node (lf 548899) (lf 14630551642) (lf 548899) (lf 548899)) (node (lf 15503581351) (lf 6494019602851450667020) (lf 15503581351) (lf 15503581351)) (lf 12544308436063486509076) (lf 3309873)) (node (node (lf 1155085) (lf 864793389747929146) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 855785094336987158) (lf 1466419) (lf 1466419)) (lf 53332690018385) (lf 3285391)) (node (node (lf 12013756563) (lf 765696606900404250) (lf 12013756563) (lf 12013756563)) (node (lf 9371810785588751483038) (lf 8781415881189735350308) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 110621361578709332299202606) (lf 7516553227)) (node (node (lf 2214846487) (lf 999900281473581064) (lf 2214846487) (lf 2214846487)) (node (lf 5973286981) (lf 7969876249829001691198) (lf 5973286981) (lf 5973286981)) (lf 140203706269886) (lf 10469900316))) (node (node (node (lf 1597603) (lf 17046683760) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 7231979437793722482700) (lf 101166882259080) (lf 101166882259080)) (lf 6510288981) (lf 3408193)) (node (node (lf 385055) (lf 9371954901322555981888) (lf 385055) (lf 385055)) (node (lf 101167217918116) (lf 6125039693076896153626) (lf 101167217918116) (lf 101167217918116)) (lf 1859779) (lf 3473789)) (node (node (lf 810733704834072708) (lf 7305577260705321746440) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 891813892429758502) (lf 1597507) (lf 1597507)) (lf 811091) (lf 1035930178205564986)) (node (node (lf 12819095703) (lf 8191246156226359771144) (lf 12819095703) (lf 12819095703)) (node (lf 14698504387) (lf 1071965570347958342) (lf 14698504387) (lf 14698504387)) (lf 3293449) (lf 126455917625396))) (node (node (node (lf 13221568645) (lf 126451354222636) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 7010483405318030360596) (lf 3288719403) (lf 3288719403)) (lf 1558297154224275530) (lf 3260747)) (node (node (lf 1695903) (lf 123152013983816) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 101165405175834) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1108016365720846534) (lf 1105974)) (node (node (lf 85232590831888008332066826) (lf 693629114774667272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 7969786166841337839658) (lf 55531042054213) (lf 55531042054213)) (lf 8523817079) (lf 1008922874092453972)) (node (node (lf 123708011454609) (lf 7305577262904345001996) (lf 123708011454609) (lf 123708011454609)) (lf 6375989319) (lf 3227925) (lf 12483067962))) (node (node (node (lf 1122313) (lf 1116998268757737526) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 891813891221798932) (lf 16040452267) (lf 16040452267)) (lf 6376087631) (lf 3391835)) (node (node (lf 11879456909) (lf 1008926170010091610) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956063) (lf 7305793446681575456800) (lf 69823350956063) (lf 69823350956063)) (lf 1621357445350457416) (lf 1138788)) (node (node (lf 18143888236557) (lf 7969741112153366380552) (lf 18143888236557) (lf 18143888236557)) (node (lf 126457193447558) (lf 909834889216999492) (lf 126457193447558) (lf 126457193447558)) (lf 16712122552) (lf 7517011979)) (node (node (lf 12013854883) (lf 7231817308207136849932) (lf 12013854883) (lf 12013854883)) (lf 101553901350691461298454544) (lf 3162407) (lf 917576))))) (node (node (node (node (node (lf 90117) (lf 819276) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 7010483400919983849484) (lf 1351717) (lf 1351717)) (lf 745555) (lf 3162411)) (node (node (lf 9731907717) (lf 139646433034294) (lf 9731907717) (lf 9731907717)) (node (lf 35737416622125) (lf 6125012669280108625942) (lf 35737416622125) (lf 35737416622125)) (lf 123710025195679) (lf 3318163)) (node (node (lf 1204243) (lf 9371981937213971415130) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608588390430) (lf 6272640672762163413028) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1663147) (lf 16644137080)) (node (node (lf 88521223397525) (lf 7231889363602151653384) (lf 88521223397525) (lf 88521223397525)) (node (lf 4899528773) (lf 108863999836230) (lf 4899528773) (lf 4899528773)) (lf 2089087) (lf 136348770959472))) (node (node (node (lf 1335429) (lf 15033303136) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 8191120057635816423436) (lf 12416589991) (lf 12416589991)) (lf 118761551708308) (lf 3408183)) (node (node (lf 80999653353768227677749252) (lf 1035930175722520634) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 7305766419586253045782) (lf 12148170915) (lf 12148170915)) (lf 1585320401457315872) (lf 3359091)) (node (node (lf 46731190509573) (lf 5682227753418909384712) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028272) (lf 7969786163542802956324) (lf 175926223028272) (lf 175926223028272)) (lf 17114718415) (lf 98962757812235)) (node (node (lf 6375596059) (lf 855758701360300040) (lf 6375596059) (lf 6375596059)) (node (lf 5436416009) (lf 972881979022901310) (lf 5436416009) (lf 5436416009)) (lf 3260675) (lf 12885426220))) (node (node (node (lf 2483101701) (lf 1035913683719208988) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 5903633724897170210836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8120901705) (lf 3227973)) (node (node (lf 1187975) (lf 136347495530568) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 7305631313796454940698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7449927751) (lf 3408255)) (node (node (lf 954862087519248516) (lf 6272568599774962565128) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13624713411) (lf 1071957877524906022) (lf 13624713411) (lf 13624713411)) (lf 2023635) (lf 116553870278667)) (node (node (lf 53330676293661) (lf 8191327221019652587528) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388872717) (lf 1071975465952673872) (lf 44535388872717) (lf 44535388872717)) (lf 3260685) (lf 12885426230))) (node (node (node (lf 13221666949) (lf 9150620987438333214772) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 7231862348601457147924) (lf 4228243499) (lf 4228243499)) (lf 122610245001371) (lf 3178833)) (node (node (lf 2214731789) (lf 136347495727176) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454634) (lf 999883785980477466) (lf 104466155454634) (lf 104466155454634)) (lf 9076870067985174806694) (lf 1105992)) (node (node (lf 102814874558611) (lf 6272631650169745866760) (lf 102814874558611) (lf 102814874558611)) (node (lf 116561454579844) (lf 7305793455477668479024) (lf 116561454579844) (lf 116561454579844)) (lf 1040503) (lf 1008926169741606923)) (node (node (lf 1008911880453079184) (lf 8781316788803793485836) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 16040714443) (lf 3162395) (lf 123158187999296)))) (node (node (node (node (lf 155655) (lf 123159530176596) (lf 155655) (lf 155655)) (node (lf 98967120789636) (lf 828752500785184780) (lf 98967120789636) (lf 98967120789636)) (lf 14698569923) (lf 3440941)) (node (node (lf 221195) (lf 123152819290166) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 8191048005539336503318) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140202699612319) (lf 3514795)) (node (node (lf 10134659219) (lf 1144037459111051360) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117039) (lf 7010528450110397169700) (lf 140200686117039) (lf 140200686117039)) (lf 130857051963562) (lf 85771235541020)) (node (node (lf 720662262378037388) (lf 7305703361494888349704) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453641) (lf 111063023091786) (lf 44535120453641) (lf 44535120453641)) (lf 1720444884563509310) (lf 10469425180))) (node (node (node (lf 1335431) (lf 917604) (lf 1335431) (lf 1335431)) (node (lf 11879620745) (lf 7969786150348663422988) (lf 11879620745) (lf 11879620745)) (lf 7986733145) (lf 3391803)) (node (node (lf 702640716170477700) (lf 1035930176393625658) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837768498751226002) (lf 882787995705966614) (lf 837768498751226002) (lf 837768498751226002)) (lf 15101313184) (lf 3449251)) (node (node (lf 99516339626131) (lf 6493884492663606050824) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691323553) (lf 882795692287361060) (lf 106115691323553) (lf 106115691323553)) (lf 7584211025) (lf 116557561364534)) (node (node (lf 10805829787) (lf 7453367386077380771848) (lf 10805829787) (lf 10805829787)) (node (lf 50032947060803) (lf 7969885260326791331908) (lf 50032947060803) (lf 50032947060803)) (lf 3482023) (lf 819244))) (node (node (node (lf 4630618117) (lf 136347495497772) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 6125012668180596998164) (lf 26941055131685) (lf 26941055131685)) (lf 136354476007636) (lf 3211591)) (node (node (lf 1302667) (lf 1035944469373550664) (lf 1302667) (lf 1302667)) (node (lf 16711622837) (lf 828752501724708890) (lf 16711622837) (lf 16711622837)) (lf 131407143526599) (lf 1105931)) (node (node (lf 10134634630) (lf 7969669054559328321544) (lf 10134634630) (lf 10134634630)) (node (lf 14161600707) (lf 8191327237512327004198) (lf 14161600707) (lf 14161600707)) (lf 1728691) (lf 123154631229516)) (node (node (lf 10625756967207516225552) (lf 6051198665889813790732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5436465227) (lf 3211535) (lf 819254))) (node (node (node (lf 188423) (lf 102261292744758) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 7010528441314304147476) (lf 7449600047) (lf 7449600047)) (lf 120410617757850) (lf 3293521)) (node (node (lf 3288473609) (lf 136347495825480) (lf 3288473609) (lf 3288473609)) (node (lf 855786745484361882) (lf 882806692772347936) (lf 855786745484361882) (lf 855786745484361882)) (lf 8121098343) (lf 14227767307)) (node (node (lf 6862900449933387776138) (lf 8191093033839028895752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14228693124) (lf 8781623053369664536624) (lf 14228693124) (lf 14228693124)) (lf 16712130791) (lf 1144034161448697946)) (node (node (lf 2885984291) (lf 6493929530858903093260) (lf 2885984291) (lf 2885984291)) (lf 62128917192783) (lf 3326235) (lf 139650862661696)))) (node (node (node (node (lf 548875) (lf 136353669906516) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 8191093036038052151308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 48933972254741) (lf 3178801)) (node (node (lf 1269899) (lf 1144040757645852726) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 828753600967917590) (lf 12953460911) (lf 12953460911)) (lf 1144037465621381278) (lf 3342697)) (node (node (lf 10403111059) (lf 1144050653250650212) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299262110) (lf 765702101975515172) (lf 864796144299262110) (lf 864796144299262110)) (lf 69826572574767) (lf 5100634123)) (node (node (lf 87971467526284) (lf 909828288926007304) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852101) (lf 1071978769453793374) (lf 48933703852101) (lf 48933703852101)) (lf 140204243271902) (lf 123155772080156))) (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 891813890684928012) (lf 96768164659336) (lf 96768164659336)) (lf 6375923735) (lf 3309887)) (node (node (lf 253969) (lf 1144019866924679232) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 8191327228716233981974) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1892579) (lf 3391869)) (node (node (lf 117108525670533) (lf 8190984947447971807240) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624206496) (lf 828759099599880230) (lf 106115624206496) (lf 106115624206496)) (lf 1657386792661942320) (lf 126453166161974)) (node (node (lf 10671579287) (lf 7453376393276635529224) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500754599946) (lf 999906875724660804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3211529) (lf 12080185396))) (node (node (node (lf 9463472261) (lf 1144030862041055276) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458404) (lf 7231817312605183361044) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 136354476007636) (lf 3162443)) (node (node (lf 1433735) (lf 119853479051336) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 7010528444612839030810) (lf 34638576050203) (lf 34638576050203)) (lf 135805726941351) (lf 1138732)) (node (node (lf 50031738740763) (lf 7231817306008113594376) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 7305703380186586021930) (lf 1613893) (lf 1613893)) (lf 958549) (lf 981901276328181844)) (node (node (lf 106113677893777) (lf 828743704692031500) (lf 106113677893777) (lf 106113677893777)) (lf 5302214727) (lf 3326223) (lf 105565599039546))) (node (node (node (lf 1237127) (lf 105559827677238) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 7010555462912068419604) (lf 16040468655) (lf 16040468655)) (lf 8523620447) (lf 3424599)) (node (node (lf 5436219409) (lf 9150621005030519259220) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956091) (lf 855771895499833376) (lf 69823350956091) (lf 69823350956091)) (lf 7584129097) (lf 15033491552)) (node (node (lf 8043618172539877081226) (lf 7305658325498614562824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007486173379) (lf 972881985465417790) (lf 127007486173379) (lf 127007486173379)) (lf 1693419988264583256) (lf 1117015862219309152)) (node (node (lf 12013838499) (lf 6493947545257412608012) (lf 12013838499) (lf 12013838499)) (lf 62128917192777) (lf 3244321) (lf 15033172040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630649946) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7010528436916257636364) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311307530437) (lf 3375413)) (node (node (lf 24740957921293) (lf 8486367067296275890234) (lf 24740957921293) (lf 24740957921293)) (node (lf 3691421747) (lf 882806692101259286) (lf 3691421747) (lf 3691421747)) (lf 53332690018337) (lf 3309935)) (node (node (lf 14161240211) (lf 101166210785318) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287591070) (lf 7010555471708161441828) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 13503584176538181550126) (lf 136348770959404)) (node (node (lf 4228128799) (lf 1071957875511640072) (lf 4228128799) (lf 4228128799)) (node (lf 48933166948361) (lf 8191237178713918963774) (lf 48933166948361) (lf 48933166948361)) (lf 3162371) (lf 136349911810076))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047874588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7305793435686459179020) (lf 1400875) (lf 1400875)) (lf 5973385289) (lf 3522881)) (node (node (lf 647199) (lf 1116998268758032448) (lf 647199) (lf 647199)) (node (lf 101167217918100) (lf 6272613645666841002010) (lf 101167217918100) (lf 101167217918100)) (lf 1859747) (lf 3506557)) (node (node (lf 954848892909928580) (lf 666607517010395144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 909828290939273254) (lf 4765294659) (lf 4765294659)) (lf 811059) (lf 1116994971498381370)) (node (node (lf 14966579351) (lf 909801896888844296) (lf 14966579351) (lf 14966579351)) (node (lf 981897982089117834) (lf 8191327255104513048646) (lf 981897982089117834) (lf 981897982089117834)) (lf 3326217) (lf 12080513076))) (node (node (node (lf 10000375941) (lf 864790089333997620) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 7231844334202947633172) (lf 3288719399) (lf 3288719399)) (lf 1558297154224275482) (lf 3293515)) (node (node (lf 1695919) (lf 1035951066443415624) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 7969849208440028119066) (lf 105015911276715) (lf 105015911276715)) (lf 1108016365720846502) (lf 1138742)) (node (node (lf 85232590957989897477251082) (lf 8191047997842755108872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 8191147095726255112234) (lf 55531042086981) (lf 55531042086981)) (lf 8121147495) (lf 116554944118795)) (node (node (lf 864779649745649808) (lf 7453151215494289850380) (lf 864779649745649808) (lf 864779649745649808)) (lf 7449731143) (lf 3277077) (lf 12483166266))) (node (node (node (lf 1188959098322862084) (lf 5100863542) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819226791) (lf 101165002522644) (lf 12819226791) (lf 12819226791)) (lf 8523604059) (lf 3440987)) (node (node (lf 10805715081) (lf 8486511200076538052698) (lf 10805715081) (lf 10805715081)) (node (lf 34638576148527) (lf 882793493264105504) (lf 34638576148527) (lf 34638576148527)) (lf 1621361844068073544) (lf 15435874315)) (node (node (lf 15944730714125) (lf 8191102041038283653128) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457663250566) (lf 107764488208452) (lf 126457663250566) (lf 126457663250566)) (lf 136905708208312) (lf 136347495727115)) (node (node (lf 15235080355) (lf 7305604284502109274124) (lf 15235080355) (lf 15235080355)) (lf 101553901350691461164236816) (lf 3211559) (lf 16643981384))))) (node (node (node (node (node (lf 155653) (lf 15435874380) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 7231844329804901122060) (lf 55528894341157) (lf 55528894341157)) (lf 14698586323) (lf 3195179)) (node (node (lf 79174032212100) (lf 126450682921014) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446959) (lf 6272586621870053474326) (lf 62126769446959) (lf 62126769446959)) (lf 140202833862863) (lf 3375457)) (node (node (lf 1543675923) (lf 1144034160576168026) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405487) (lf 828753601907441700) (lf 106115691405487) (lf 106115691405487)) (lf 16040878283) (lf 17046757502)) (node (node (lf 88521223397517) (lf 7305676339897124077576) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 972886383511928902) (lf 40136939708425) (lf 40136939708425)) (lf 69826438225983) (lf 139647305891952))) (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 8781415867995595816972) (lf 11879637129) (lf 11879637129)) (lf 117112082825364) (lf 3424567)) (node (node (lf 81000833945388945089052676) (lf 102262098395194) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 7969849206241004863510) (lf 12148170899) (lf 12148170899)) (lf 12986944728738332016672) (lf 3424627)) (node (node (lf 46732801187861) (lf 6051162634893771505672) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028256) (lf 8191147092427720228900) (lf 175926223028256) (lf 175926223028256)) (lf 17114718383) (lf 98963563118603)) (node (node (lf 4228112407) (lf 7969849198544423469064) (lf 4228112407) (lf 4228112407)) (node (lf 5973286921) (lf 999903577189777470) (lf 5973286921) (lf 5973286921)) (lf 3318163) (lf 589868))) (node (node (node (lf 4630585349) (lf 105557948629036) (lf 4630585349) (lf 4630585349)) (node (lf 12550791339) (lf 6272568606372032331796) (lf 12550791339) (lf 12550791339)) (lf 66526963769429) (lf 3260741)) (node (node (lf 1302673) (lf 139646433067080) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 720660608143589402) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7449927719) (lf 3441023)) (node (node (lf 10256632915856606773254) (lf 7010438362724686807048) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 891803991053746214) (lf 14161584323) (lf 14161584323)) (lf 2023603) (lf 6711476235)) (node (node (lf 10625612834976808796176) (lf 5534689831825006821388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1495239061920104460) (lf 3293453) (lf 589878))) (node (node (node (lf 13221798021) (lf 1116991671688364084) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 6272640663966070390804) (lf 7449468971) (lf 7449468971)) (lf 122060489244874) (lf 3211601)) (node (node (lf 3288473613) (lf 126451354222664) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454618) (lf 828753601639006240) (lf 104466155454618) (lf 104466155454618)) (lf 7584145509) (lf 1138760)) (node (node (lf 120407060603027) (lf 6493992579054663139336) (lf 120407060603027) (lf 120407060603027)) (node (lf 13222035588) (lf 882802289357127728) (lf 13222035588) (lf 13222035588)) (lf 8523800631) (lf 1008926172627337306)) (node (node (lf 1008911880453062800) (lf 5682272791614206427148) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 14966972615) (lf 3195163) (lf 12885721152)))) (node (node (node (node (lf 548871) (lf 14227898452) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 7010501415318493364236) (lf 1368103) (lf 1368103)) (lf 14698569875) (lf 3457325)) (node (node (lf 352267) (lf 1144037459110920246) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 6125039690877872898070) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1144037465621479630) (lf 3424613)) (node (node (lf 10403094675) (lf 126451354222692) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117023) (lf 7231889378995314442276) (lf 140200686117023) (lf 140200686117023)) (lf 1957999) (lf 954848892238331932)) (node (node (lf 87971467575444) (lf 855785093397463048) (lf 87971467575444) (lf 87971467575444)) (node (lf 5973286983) (lf 118759604551760) (lf 5973286983) (lf 5973286983)) (lf 140204310388959) (lf 105563585773596))) (node (node (node (lf 1597575) (lf 16643981412) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 8191147079233580695564) (lf 12416491657) (lf 12416491657)) (lf 6376071191) (lf 3440955)) (node (node (lf 79174300680324) (lf 9371981919621785370682) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 891795194960723990) (lf 1482805) (lf 1482805)) (lf 15101264032) (lf 3187075)) (node (node (lf 117108525670547) (lf 828739306377019400) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288670369) (lf 891802891542118436) (lf 106115288670369) (lf 106115288670369)) (lf 7584210993) (lf 119856096297014)) (node (node (lf 10805829783) (lf 882780299124572168) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 8191246189211708604484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3547567) (lf 917548))) (node (node (node (lf 2483200005) (lf 116553870311468) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 6272586620770541846548) (lf 26941055131661) (lf 26941055131661)) (lf 15034163412) (lf 3227975)) (node (node (lf 1433739) (lf 116555749425224) (lf 1433739) (lf 1433739)) (node (lf 16711688377) (lf 6272640667264605274138) (lf 16711688377) (lf 16711688377)) (lf 131407143526567) (lf 9328574471)) (node (node (lf 10604437638) (lf 8191029983444245594120) (lf 10604437638) (lf 10604437638)) (node (lf 15235342531) (lf 8781650069469870669862) (lf 15235342531) (lf 15235342531)) (lf 135255098540210) (lf 6711509003)) (node (node (lf 106113677910173) (lf 6124985642184786214924) (lf 106113677910173) (lf 106113677910173)) (lf 5436465223) (lf 3244303) (lf 15435874358))) (node (node (node (lf 319495) (lf 1035930175722176566) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 7231889370199221420052) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3342673)) (node (node (lf 5435957257) (lf 1144050653250650184) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 891813892027105312) (lf 1564735) (lf 1564735)) (lf 7584145481) (lf 14228217940)) (node (node (lf 8043492070650799079562) (lf 6272640657369000624136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 882809992917844030) (lf 1630279) (lf 1630279)) (lf 17114783975) (lf 123152013983755)) (node (node (lf 2886000675) (lf 6051225687487578062860) (lf 2886000675) (lf 2886000675)) (lf 53331750395977) (lf 3522845) (lf 622664)))) (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 6272640659568023879692) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12544308436063486623812) (lf 3211569)) (node (node (lf 1400971) (lf 864793387868880954) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 7305658333195195957270) (lf 12953460881) (lf 12953460881)) (lf 1144036915530023070) (lf 3162479)) (node (node (lf 12013723795) (lf 1117019159479058534) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689390) (lf 7969759141945038684196) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 13503521126143398363182) (lf 123151745122315)) (node (node (lf 1302559) (lf 101164197216264) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 7305793463174249873470) (lf 5436416069) (lf 5436416069)) (lf 140204243271870) (lf 10469802012))) (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 909828289194442764) (lf 101166211170440) (lf 101166211170440)) (lf 12618104422856315781190) (lf 3350935)) (node (node (lf 385041) (lf 1008911876358930496) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 8781623039076013375510) (lf 99517816152213) (lf 99517816152213)) (lf 15504007363) (lf 3416479)) (node (node (lf 117110136348821) (lf 5534689829625983565832) (lf 117110136348821) (lf 117110136348821)) (node (lf 869299194036617376) (lf 855785095410728998) (lf 869299194036617376) (lf 869299194036617376)) (lf 974947) (lf 139647305891894)) (node (node (lf 12819095707) (lf 891787498379329544) (lf 12819095707) (lf 12819095707)) (node (lf 13893198019) (lf 972886377069412422) (lf 13893198019) (lf 13893198019)) (lf 3227913) (lf 116560312827956))) (node (node (node (lf 10000343173) (lf 126450683117612) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 7305604288900155785236) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1794139) (lf 3195211)) (node (node (lf 1695879) (lf 1035947767908483144) (lf 1695879) (lf 1695879)) (node (lf 1414164371814629418) (lf 828759098794573850) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407143297191) (lf 12080701492)) (node (node (lf 50031738707987) (lf 7305604282303086018568) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 7453277332776530870314) (lf 46734412161093) (lf 46734412161093)) (lf 958517) (lf 1008922873824018516)) (node (node (lf 123705863938193) (lf 7010429357724455305228) (lf 123705863938193) (lf 123705863938193)) (lf 6375989323) (lf 3178773) (lf 12482838586))) (node (node (node (lf 1368199) (lf 1035933474257109046) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 7231916391796985692180) (lf 11745452199) (lf 11745452199)) (lf 6510338079) (lf 3490135)) (node (node (lf 9731940489) (lf 1117009263874408532) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211759) (lf 7969849211738563002400) (lf 35738356211759) (lf 35738356211759)) (lf 8121000009) (lf 15033524320)) (node (node (lf 1286173) (lf 7453232278088559411208) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 999903583229689918) (lf 113263053914246) (lf 113263053914246)) (lf 136905775325369) (lf 1144037459983581280)) (node (node (lf 15235063971) (lf 828747003226963980) (lf 15235063971) (lf 15235063971)) (lf 101553310987325458780586000) (lf 3277089) (lf 819272)))) (node (node (node (node (lf 1106053) (lf 139652607492186) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 7305676342096147333132) (lf 11879637157) (lf 11879637157)) (lf 119311307530389) (lf 3391797)) (node (node (lf 42334217707533) (lf 102259682246714) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959857203) (lf 891813891356016662) (lf 3959857203) (lf 3959857203)) (lf 53332689952801) (lf 3342703)) (node (node (lf 7748434236364146507923) (lf 999903578733396030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019321196232862) (lf 7231916400593078714404) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 17114718439) (lf 98965375074356)) (node (node (lf 6375612447) (lf 7231979435594699227144) (lf 6375612447) (lf 6375612447)) (node (lf 4899512329) (lf 891817185193279550) (lf 4899512329) (lf 4899512329)) (lf 3187075) (lf 139648446742556))) (node (node (node (lf 1089541) (lf 1116978477548503068) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 882782498147827724) (lf 32438747504683) (lf 32438747504683)) (lf 8120901717) (lf 3547567)) (node (node (lf 647215) (lf 1144019866924908608) (lf 647215) (lf 647215)) (node (lf 99517749035156) (lf 6493974574551758274586) (lf 99517749035156) (lf 99517749035156)) (lf 6778560549) (lf 3539325)) (node (node (lf 954862087519248530) (lf 8191020976244990836744) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5033730115) (lf 101166210482214) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 105557948629003)) (node (node (lf 14966841503) (lf 8191264170624869285896) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 8781623065464292442182) (lf 44535388921925) (lf 44535388921925)) (lf 3178765) (lf 136351522422836))) (node (node (node (lf 11074117765) (lf 1035926877187637300) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 7305631310497920057364) (lf 4228259887) (lf 4228259887)) (lf 1558295504352788506) (lf 3342667)) (node (node (lf 7600842271574581133446) (lf 1117015860944044104) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276699) (lf 8191210137324945391642) (lf 105015911276699) (lf 105015911276699)) (lf 1071983720075411622) (lf 12483354682)) (node (node (lf 85232590957989897410068490) (lf 6125039683181291503624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 8781442906086034505770) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 991351) (lf 1117009263874179083)) (node (node (lf 1008894837821505680) (lf 666609716033650700) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7449862223) (lf 3162391) (lf 139650460008506))) (node (node (node (lf 9740205138888510980100) (lf 116553870278710) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 999900282278887444) (lf 16040452263) (lf 16040452263)) (lf 105785658228184424664121374) (lf 3162463)) (node (node (lf 11879456905) (lf 1008926170815397978) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705591) (lf 891800692518862880) (lf 69823216705591) (lf 69823216705591)) (lf 1958091) (lf 15436177510)) (node (node (lf 18143888187405) (lf 8781397851398063046664) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 972885284000301124) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905708208312) (lf 136348770959460)) (node (node (lf 12013887651) (lf 7453178237092054122508) (lf 12013887651) (lf 12013887651)) (lf 1728595) (lf 3227943) (lf 17046683720))))) (node (node (node (node (node (lf 286725) (lf 917580) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 7305631306099873546252) (lf 12148056227) (lf 12148056227)) (lf 14295916739) (lf 3309867)) (node (node (lf 1138699) (lf 1035944469373550646) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 828747003898052630) (lf 62126769446957) (lf 62126769446957)) (lf 140202833862815) (lf 3408225)) (node (node (lf 1812111379) (lf 1144037459110953056) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 6494019616045590200356) (lf 106115691405471) (lf 106115691405471)) (lf 16040681643) (lf 17046790270)) (node (node (lf 86322065875085) (lf 7453250292487068925960) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 999907981276201030) (lf 48933703852103) (lf 48933703852103)) (lf 1720444884563640414) (lf 1144050654123114616))) (node (node (node (lf 1138823) (lf 139653010145376) (lf 1138823) (lf 1138823)) (node (lf 12416508041) (lf 7010555458514021908492) (lf 12416508041) (lf 12416508041)) (lf 118761551593620) (lf 3522871)) (node (node (lf 81000834017446539126980612) (lf 1116994970223149114) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8191210135125922136086) (lf 12550824099) (lf 12550824099)) (lf 123710025179297) (lf 3252619)) (node (node (lf 10182836931262867980292) (lf 6124949611188743929864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691389105) (lf 909828290805055524) (lf 106115691389105) (lf 106115691389105)) (lf 140203773452495) (lf 1116991672963498036)) (node (node (lf 6375596055) (lf 8191210127429340741640) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 8191327250706466537534) (lf 1663051) (lf 1663051)) (lf 3416479) (lf 622636))) (node (node (node (lf 1409392645) (lf 1008911876090232876) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 7010438369321756573716) (lf 12550758563) (lf 12550758563)) (lf 66526426865737) (lf 3342661)) (node (node (lf 1433745) (lf 1008922871206674504) (lf 1433745) (lf 1433745)) (node (lf 12953526453) (lf 6272631660065350516762) (lf 12953526453) (lf 12953526453)) (lf 6912794663) (lf 3506559)) (node (node (lf 86871553228934) (lf 7231799291609604079624) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235326147) (lf 7969885243834116915238) (lf 15235326147) (lf 15235326147)) (lf 1859795) (lf 136347495497739)) (node (node (lf 10625756950164884652048) (lf 5682263784414951669772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1495237412451287052) (lf 3326221) (lf 14227767350))) (node (node (node (lf 1105927) (lf 102259413696566) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 828753600833699860) (lf 4228243495) (lf 4228243495)) (lf 122060489244826) (lf 3244369)) (node (node (lf 5435957261) (lf 1117019159478976584) (lf 5435957261) (lf 5435957261)) (node (lf 104466155389082) (lf 747685504442744864) (lf 104466155389082) (lf 104466155389082)) (lf 8121016421) (lf 1105996)) (node (node (lf 120409073885339) (lf 828752500516749320) (lf 120409073885339) (lf 120409073885339)) (node (lf 116561454579844) (lf 891809488611885104) (lf 116561454579844) (lf 116561454579844)) (lf 974951) (lf 1035947770391609434)) (node (node (lf 1335331) (lf 6051207673089068548108) (lf 1335331) (lf 1335331)) (lf 16040714439) (lf 3244315) (lf 126456722931776)))) (node (node (node (node (lf 155659) (lf 126458065109076) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 7305649320498383061004) (lf 56628540203047) (lf 56628540203047)) (lf 981901281160872082) (lf 3506477)) (node (node (lf 614411) (lf 126450683117622) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 6272631657866327261206) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1008928926708908190) (lf 3228009)) (node (node (lf 12013707411) (lf 1117019159478976612) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866543) (lf 7305676355290286866468) (lf 140200551866543) (lf 140200551866543)) (lf 69826572574823) (lf 85771235917852)) (node (node (lf 87971467575436) (lf 882806691161735176) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964745) (lf 122058139484240) (lf 48933166964745) (lf 48933166964745)) (lf 140204310257855) (lf 10469572636))) (node (node (node (lf 1204363) (lf 17046683748) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 855785093665898508) (lf 12416589961) (lf 12416589961)) (lf 5973270551) (lf 3522875)) (node (node (lf 85771571798154) (lf 954868679756546112) (lf 85771571798154) (lf 85771571798154)) (node (lf 1387172460461703204) (lf 8191246163922941165590) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 6913040483) (lf 3219847)) (node (node (lf 117110136283283) (lf 7010393326728413020168) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624272048) (lf 6494019617145101828134) (lf 106115624272048) (lf 106115624272048)) (lf 62129856716849) (lf 123154631229494)) (node (node (lf 12819112095) (lf 7969876220142187741192) (lf 12819112095) (lf 12819112095)) (node (lf 12175202411205714526218) (lf 909834882237677636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3383707) (lf 17046683692))) (node (node (node (lf 4630683653) (lf 1035944469373550636) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 6493947549655459119124) (lf 24741897609229) (lf 24741897609229)) (lf 16644776148) (lf 3293511)) (node (node (lf 1695883) (lf 1117009263874179144) (lf 1695883) (lf 1695883)) (node (lf 136352328261812) (lf 828753601236353050) (lf 136352328261812) (lf 136352328261812)) (lf 127008828350631) (lf 136348770959367)) (node (node (lf 1269787) (lf 6125012661583527231496) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 7010555475006696325162) (lf 14161633475) (lf 14161633475)) (lf 991349) (lf 126453166161996)) (node (node (lf 123705863954589) (lf 6272559594774731063308) (lf 123705863954589) (lf 123705863954589)) (lf 6376005711) (lf 3260687) (lf 917558))) (node (node (node (lf 581639) (lf 105557948629046) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 765693305882492948) (lf 11879702695) (lf 11879702695)) (lf 6510338139) (lf 3424597)) (node (node (lf 3288604689) (lf 9150593983432754987092) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 101165807829024) (lf 35738356244535) (lf 35738356244535)) (lf 8121016393) (lf 14630838362)) (node (node (lf 8043618172539944263818) (lf 828753600028393480) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6912811079) (lf 891817192172601406) (lf 6912811079) (lf 6912811079)) (lf 139654621749478) (lf 123154631262304)) (node (node (lf 11208532131) (lf 6125012663782550487052) (lf 11208532131) (lf 11208532131)) (lf 62127843418185) (lf 3178785) (lf 14227767368)))) (node (node (node (node (lf 548883) (lf 123159932829786) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 828753600296828940) (lf 15503515811) (lf 15503515811)) (lf 12544308436063486623764) (lf 3244337)) (node (node (lf 1663115) (lf 8265006138411358617658) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 6494019608349008805910) (lf 105564995960976) (lf 105564995960976)) (lf 1843297) (lf 3244399)) (node (node (lf 14161207443) (lf 666609718516678668) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287689374) (lf 8191120070829955956772) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 13503584177088541343790) (lf 126453166161964)) (node (node (lf 2214846491) (lf 972878683709308936) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 882809985938522174) (lf 44535120437257) (lf 44535120437257)) (lf 140204243140798) (lf 126454307012636))) (node (node (node (lf 1597587) (lf 16643981424) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 101164465651724) (lf 101166882275464) (lf 101166882275464)) (lf 1777753) (lf 3375425)) (node (node (lf 647185) (lf 1008911877164236864) (lf 647185) (lf 647185)) (node (lf 101716973625493) (lf 6051252716781923729434) (lf 101716973625493) (lf 101716973625493)) (lf 15504007331) (lf 3441021)) (node (node (lf 117110136283269) (lf 828743704423596040) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115221553312) (lf 882806693175001126) (lf 106115221553312) (lf 106115221553312)) (lf 974931) (lf 102263910105146)) (node (node (lf 14966579355) (lf 7969885227341442498568) (lf 14966579355) (lf 14966579355)) (node (lf 14698537163) (lf 999907975236288582) (lf 14698537163) (lf 14698537163)) (lf 3260681) (lf 12080414772))) (node (node (node (lf 11074084997) (lf 7517012012) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 6272613642368306118676) (lf 1433647) (lf 1433647)) (lf 52232909840411) (lf 3244363)) (node (node (lf 1433759) (lf 1117012562409111624) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629402) (lf 882806692369694746) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 135805189808295) (lf 12080734260)) (node (node (lf 85231410240267290920763402) (lf 7453178234893030866952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 792726998274670634) (lf 55530505183301) (lf 55530505183301)) (lf 2023543) (lf 1008922871206674443)) (node (node (lf 123708011454621) (lf 7231790286609372577804) (lf 123708011454621) (lf 123708011454621)) (lf 7449731147) (lf 3195157) (lf 123157785346106))) (node (node (node (lf 1630343) (lf 105560632983606) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 882806691967041556) (lf 12819226795) (lf 12819226795)) (lf 69825498701855) (lf 3359067)) (node (node (lf 10805715085) (lf 9372062998708729348180) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 8191210140623480274976) (lf 69823350956087) (lf 69823350956087)) (lf 8121098313) (lf 819211)) (node (node (lf 18143888236565) (lf 747672310303211528) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 891820490707484740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712122584) (lf 126453166162020)) (node (node (lf 11476983971) (lf 7010456379322219577356) (lf 11476983971) (lf 11476983971)) (lf 101553901283135817486237712) (lf 3326241) (lf 15435874376)))) (node (node (node (node (lf 1138821) (lf 15033204832) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 7453250294686092181516) (lf 12416508069) (lf 12416508069)) (lf 119311307415701) (lf 3424565)) (node (node (lf 42334217674757) (lf 1144016568389795898) (lf 42334217674757) (lf 42334217674757)) (node (lf 3959873587) (lf 972878684648833046) (lf 3959873587) (lf 3959873587)) (lf 53332287299617) (lf 3457393)) (node (node (lf 1220629) (lf 5460866824533992112136) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 7305703376888051138596) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 98960878764043)) (node (node (lf 2080595991) (lf 7305766411889671651336) (lf 2080595991) (lf 2080595991)) (node (lf 5973352521) (lf 7969885257028256448574) (lf 5973352521) (lf 5973352521)) (lf 3195139) (lf 12080021548))) (node (node (node (lf 872488965) (lf 1035913683048103964) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 891789697402585100) (lf 32438613270563) (lf 32438613270563)) (lf 6510288969) (lf 3178821)) (node (node (lf 81605370723245044590002182) (lf 9371981922920320254016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101167217803412) (lf 7010483408616565243930) (lf 101167217803412) (lf 101167217803412)) (lf 13134604253569890156580) (lf 3359103)) (node (node (lf 954862087049461892) (lf 5682272789415183171592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 972878685722574886) (lf 5033746499) (lf 5033746499)) (lf 13651122103079349665842) (lf 9328754760)) (node (node (lf 1318945) (lf 972852292208951304) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 8781650087062056714310) (lf 44535388921869) (lf 44535388921869)) (lf 3195149) (lf 139650057355316))) (node (node (node (lf 13221601413) (lf 98963563511860) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 6272631656766815633428) (lf 7449485359) (lf 7449485359)) (lf 122610245066955) (lf 3457357)) (node (node (lf 1187857) (lf 126450683117640) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 882790194729222170) (lf 105015911211163) (lf 105015911211163)) (lf 1108012517094375590) (lf 12483387450)) (node (node (lf 87421711769747) (lf 7305631303900850290696) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 882806693443436586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121147447) (lf 1117009265149542484)) (node (node (lf 1008911880453079196) (lf 7969660049559096819724) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 13893198023) (lf 3277079) (lf 12885491776))) (node (node (node (lf 9740205138888510980100) (lf 123151745351734) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 891794095449096212) (lf 16040583343) (lf 16040583343)) (lf 123710025195727) (lf 3244383)) (node (node (lf 11879587985) (lf 1144034160576069722) (lf 11879587985) (lf 11879587985)) (node (lf 96111964126363120197550110) (lf 909815091028377632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1958059) (lf 1106032)) (node (node (lf 1279039888305635340) (lf 6494019600652427411464) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 44535120453701) (lf 999906881764573252) (lf 44535120453701) (lf 44535120453701)) (lf 16711876792) (lf 126453166243942)) (node (node (lf 15235113123) (lf 6272613637970259607564) (lf 15235113123) (lf 15235113123)) (lf 696403) (lf 3309863) (lf 14227767372))))))
set_option maxRecDepth 524288 in
private def p21426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a336c6350cd9191e31a86468d071a0c34d46918d061a42340c6990d0117d634c85f48c831abc32045818d7a160235cc6bb0b01168e35c85808037168c00d459b8b36006a03dc0e900d201ea65fc2d30342098c17f4c1f80da307a61cc10900d630e265cc197197118de2aa863698b706bc62d4c03812a300a1ddc097077502c604880b0815b02440564bd180ea2f4210dc0750435092604a824897a702545e940ab812202aa057c091015d05260398148979b024c5e6416d812605b20b5c09302d505c6049817086f301dc1bc437b80ee0dea65ec56b0aed2fb61a48bec98df01645f24bc780ea2f1a03dcc6f00f532ee0d68c2f80e630ba65cc08b020e05dc0ab4cb7897200ea65ac10b029701cc0a54bd581d62f520a3c073028d32ce12e80ef06420a2a0a6c073035a0532042c05300e203d40424cb180d201ea657c1b1094e0772656c4a703bd0df603b837c995706c424a4ca9894e329e0d884928c671a0c3194ca58a86165a32ec6350cb9178e35685e2994704140a24147835a051a650c1ad01b9173e2b1861a842701b410940bf8b9e02fa2d2c5a5014d327e14980dc8bb71a642ed4c9d84e20c7264dc52f07ed326619081c4992f19242d84c95867e0eca619cc33017d307e1308c1e9927192c32ac6af0ca9172604a826d01b901fe03480bf0b921ab42d8807f000e3082648c0ff03b9323e03a826f01b932361cb83f48bc30b042f04c8b807e029a644c0eb07a61682642c3cb00d20cfc6424c8780d232161c583709907198c1fb45d38ba602fa640c0bf0b921ab42d8807e98ff12745ee4c7d8b6a199a2d0c39100d2168263dc5c9017d3086610821297d701845f54c4380d2310a63cc5b50c2d31de074808180d20202621c04300f531060348c3a985b0c8414845ff893a0fe22f0c0690bc21a0c2ff8211002a001c61645e180d216e42f08c429867310410a459f803602fc619859e8c0f1a0c3034c75821631ce03981bb0291190e353864298e3042c62e46518c6a19422d2c5a5017d172e2e580be986b0b4c05f8c3502ad2f7605f83f917ba1722093c04100d203a40bb807d0bae049a637cc59038931b603480e1014601f4635c5b50b810906169824098d3100c237845a98cf023412046b585e60c8a315c6b50c55319633686350b8d315604880f918a91ace2c086a90d6a1aca0fdc55503f519e635a86788ba3174405f4637853a0ac2314c6370c51318e0eb833298c30a74157c555055d317e0da831c8c4f03dc31345d78bae1abc2d94c5d80e606e40a34c5b865203ec0ed41fb853a07ea301c6ad0c0517f635385fc98b317cc2dac6a70b692f560368bd48d83184c14841fb855e07ec16b46158d8218a2302c0d906390a3630286150519307602a8be497ab010403d45bf8d5e16fa351cc1d051914fe29f858117aa1a8a62bc5af0b1515662a7855898ab01740554c4b811a01b40f68c4b048617ec629c6af0c09310662085fc8c9b075c19b45f980da312a2d2c5c90d5a16f22cec05300aa0642004c5f90bfe16742d285b10c9e00222e6c5cd017d168605f85c90b9a16742d085b10c9a0026004807e98a302fc1b885cd189f1a9c3264c4d8bfe1a0c3274c4b83da084a624c1b9188f01cc0a64c4581ba00bc0a44c4380f600140a246158d5e185261fcc3f017d310635385cc987f173c2ef81448c33169430c400980120dc2313c0910312189a2eec6ad0bb930f6035804301d230ee03d869f817e1a7c2d845e98d3217a2614cc290bf130e60cf8144986f1ab42fc45e58d5e1792324c6ad0c9130d62f28c338d5e172a618c5ef038d05be049816e985f042c0a34c2d828a01ec615c5dd18531ab42d84c278be2309635785d6984716942ff4c218bfe02fc2d285d082e7024c0b94c1f83da08420b9c11302e5307605f86130d3f1ab42e4462780b602aa2d5c5ab0d3d186e2d78588862f024c0b94315862e035c18a45ad8b5a189a0fdc61b0c5107e60fc81fb0a99306e60a84a095632ac42628a94983315a460bc2cd0af115662d785590b15187635a861c8d7f036c24945af8d7e16bc358c6b10b0130562d38686982707d401d46378b5e18da337c5650b1516a633785a90d6f1adc2c04c118d7e186e360861a97df0ac430fc58117de187a607c3250c72169e2d386b30b0115ce2a785729773143c1b78bb88d4b1a9429f4c0d8d5619ba605c5690b2919de36086769813075c2564c078b521894162467b8a7e19ec35586a4980b1aac30f4c0384ee0922600c56505ee0b0a5ffc021006e0d8a5fec30905c912461a4849097f70b1c15c4bf997f226fc1c489b697f30e7c1c689b497ef0314064848e8c631ab43184bf5819203640ee437580ee0dd22efc6990bbd2fce15082b897e3033c06a803a97df1aac35b41f583e607d42a64bed80ee0f7c1ba4beb856e04e25f4c3e901b92f9e0d8848e8afb15ac2be4be581f62f8e03880848cfb1ab433e41e5821604ea0efc1e5018a077a5f0c0ff052d2f7e1fa864917bb1ab43314bdb84e614a2248c09707be0eea1bbc07706820dda246c49101b212325ecc58106461acc35a863897af160433b8bd58d821ac25e9c1f7049118362c0860d0d421ae25e8c4d5178d2f3e36086be979b046c0b64bcb8a9e157c2b94bc9880e102401d42d5853e0bbc16a4bc783ee09d410d4bc588061162129c28704a5) (ReplayFast.packedGroup 6 0x2b260488095143205ec5344a27849e092c513461f8c3e318252bc0cf0196025c04a809308d611a42a384930a16164419949f38122024c127824b13e52836506824d1635293604b8093090211a24ffc095149a27fc0bc817b14ad27fe5268091012a273c0bb89fe9577075c0c74a8196162a3c1608b02882f100420b4a478122024c08f8190948b025c0498918948329145208329148d290e36886d7024a1bb2520ca41138a05e45214a45948a0b4c5204a4b8122024c0c749ef8122025404989ed158e09345644919880a11aa30ac61505822904540817d13c9185604880931572292c0be89ee85b3025404982d912321852526c091012a024c4f88abb02fa29322d5c3d31a5514ce2d185ab0a652966048809313ef27dc501cdad14b205ec5014abf980e1b124fbc9f7157d2f5e5eb845a97df0a745f74c6b807e01f4635869a8ab311b417e855894a300bc06581488d67154c22286b28d2b1a5436245a98b5210524fbca5102fa27da6d6c17702f2275229cc05f015914d629a8539086907fe0fe81ff0a9936ae04682590ba136a604783d50d15369e13381a90b9936960da82df02d5368e2b085889b4303fc6cfc1af01b9367607f8d9b836203726cccb7d072e2e326cbc3e706f5365613681f10491364e0d7827106560c4a6c8c05717c5239627a84f111c9238627584ef09ce23826c7cd7b01ba024c1744bcb877e0ef44eb46b38d662f2a6c6c28717b1362e2b08c569b130eec2854d8781ee27726c2c03f077e02926c1c45707593606030813e9aff135410d4157833e04240ab4d7d98fa0fda665c04f199535ee04a827701b9175e1cd84130bae01f26bcc1050212271a2ebc5d7025135de08c83169aeb07ac1278c669ae709640f5824b048535c61ed84c306e135be29782909adb06cc6b5c1130291356e1ef8d5a9ad306d416f82770625359e16f8c029acb0bb411d82e29ac703e40564d6185960aea6afc2cd0afd050e086816a827b050c010813c9abb09dc18d4d5b86920df26acc5ed0301355e2a98d558b52105a20cc5a908310dae2aa85a286c30d84012836a9aa70a6c31082ae9aa3197c1e24d4f880a108a6a6c2a105d1352e2028424858b0a6c17b82c49a9318b460286369a8f075c19844a18d0e12826a2c16708cd350e20284649a8307540e780dc9a7f04d415e4d3d887a34e269bc08f011234da69dc6610aa21ae269cc6b30ae534de1f883c49a6b163c1724d338802117262fc27705be317a698c06d0c9e313c61185cd0022084a697c08f07ae1a2a696c09101ee0372545c05f01552a26544819f1a592a265458a89034e2b72545c1a5034206a45454d2d834606845534d2b867e0e4464b4d29808a03ac1ce807c85ff097419085d10c660bfa693c045070a325e1b88c9700f9349602980aa9a47044c0a34d218a56130c28a4ced814633b40e34d1f82320a840b5407b8642066c03d4d1d834a0b040a24d1b81ce012c1e180a69a3305ac0b7811b08c90a3612581eb0519345e0d781e29a2b010c03e4cb799ca14a225dc4bb196d134622a848e8997132c268854c9a2709c414b4d11869a0d2c2a64c35811a098c61a4c299852084a687c3cf0d1534360d783129a1700fc1cb83c300fa342663580a49a0f148c2c94ca180e63282682c05517c5340e06b81da9a0309942e64cff837a0c4a67ec2d30342055a67dc1af03b50c1e18380dc99f306f45f44cf78276050c08782b899eb127c1fa4cf380ca0d8a678c03706e933be0e380a519db16fc2f84ceb807e05e403d4cdd87d23372674c25b098a14b428a4be984fe2fa2673c3e506f5339625984de99c731640e34ce18682337e1f2837499bb16446684cdb8bc6056266cc3c30149335e157861d0c720c8a2efc49f038d006e2ef801a99ab11ac24a46158c2a1ac2669c34106e930c63458c3099071a2c6414cd184fe14a2667c0350415333609582070075332e20981289987330c1894cc98c3e0aba663c2d102ad07d60fa820a998b16d403e4c3d81d60e8461e4c2d898e30b42fc4cc384fe164a660c33b06e1328e13f8c9587ce0372146c259051a090a646c66307e9322e2c8827f0635322601a81150576082a643c2d1063e0c4a63dc34106cd31b62e085b519610d1e1a383450a9931360d1868a989732c46158c38987b14bc1e883f68d131a242504c338cc21ae2616cc4d06e1169604485a4984301b461046bd80da30ca35dc08f1911002603780088d5f066461e4241811a0902356c0ed191917fe1e785fe8d57097461646a7811e3252093c107024d1a960448c6c8d430664651469d879a321a34dc08919151a661308c4a80fb01a403e44bf8aa212fa0abc08b02ad08460368210814f02240534243811a090a0acc08b02b10576045815c86e301bc1b840a38112028a1d7c08f075d056e045815a842b01b410a414580d605121d6c08f07590ec604783b0814b022405240a9811202a2158c55505610ace2aa82b28833154c20c44178aa6105a1d9c08f076510562a984148d2b1aac35246738d5619ca312c6ab0c491a36355868c8d1f1a9c34745d98d4e1762345c6ad18f5166e356859a8ca71ab434a463d8d5a194a31dc63d0c7518be31e862e8c4318f431046118c7a18422f6c63d0bd91a2634586888ceb1a2c33a46718d1619c2330c68b0cc1197e350865e8c6b18d434e46938c6a)) (q (ReplayFast.packedGroup 6 0x324c1d646e1867e0eb236ec07700e20e2449c46d98032001c64b44a5894a1b8c37983ed0dcd1b562b18c56841f310c2d8820f0d1510561ff84148d8f0a6c66b46898676349a252c6c70d1212942bb468981aa034434446c78d8e0b3425280750daa2d2c0398ab301a6034436c82c10dba2e9a36ac4a50dc21b540398077155e0e3c37146e18d8e0b3421784a500ee034403a8b4901a61b641608ba10dbb0eac18d46d580ee01cc03889c3129a10bc4dc46c7894a1b1c039807717222e1c2178aa08d8f0354068857b0d1315a424946878d0e2d242618b4c8d0f131c2628bbe894b1cbc21b80d501a21bcc38286d50db21b1c2bc8545092612941768688894b1bcc06880c316ea0bf436e82e50662053c0df81dd094a059c34386ef0cf231a2363c6d90de61cbc38284370dc20bdc344c66f0d121b1a36ac72f0e0a15d436a473585ee19bc191872d8c761b2236ac07500e20b2c60b86d50dc21b6414d82f70aca162c36186c90c3a18ec157872d06451cbe21b844505961bcc36a855518351cb6101828104651cae283850909b11ca612d8c2080130024109471d83d21c4613482128e1f0fd4386ccc50ccd1c2e1f3837c8e13036406481e28ddb12cc26c46e986860eea36bc10702f60562230c461062d1b3e22b815c8d9b01ac0d385d08d67118c24846a1822e052233ac6350a29187e4f685148c2b350425545ed8f6e1e54092880c8ab301cc62243ab8ad215da1d4c56d0b250bee0d78d7a847f063c0c6805b015908f62aa861e82ff30a403e401b80361b7a04fc1810af1006e36d809f00361b4c2cf86d105f605fc0a88093012227d405086e882ff0bec1d5859f030215ec224817e8303033c0668097012a15042b585690d5105fe017801f02761bc452880cd0196025c0498a4d08d20c7425386148037027c2cf86db00360bec38d87110122024c3a880a102fe15643b4417f8efa1d4406680cb012200cc00f8a45149a1d7c1b4831d0f0e0d6c17e8a38813f006c0bf82fb03021d4452287690e361b3c04b8091010e007c04a803101261df42f68711032204d4393820b040a2b2c5058b271612054c0aa809f013a08f411f83a88bdb1d440488093014215660a889f483030bec00d817f0ee61e0c3a8875f0066007c1f8877d06d20d6c5bd417f85f606042368559088a05fa2acc097012611a20c0c2fb0db60604222c5690af110d60cb8cea83030bec06780cd01960c74249818087570334018821b05b315ac2bc418196ea0bf4383417f82fe1d94239876a82ff11bc23d877482470fc460d4121982a128a00dc2fb14a2025c049854f0da6111435982d90e161cbc2ac872b00361cb4526846908d61cd423683fd0a86151c2ae843d0e3a1ac433a8bcf086a161c1b684c30a1a1364399401b8e561b342a78091010e025404981510b021ac42f686771a661ca405083ab13e227940c0817f047e048c090801b0d411566522872d02a2024404989f501421ca216cc6d3088a294417d86b30dae0a7c2a78091012615640a8858105b227d4543862f049a093c16b8ad515960b0410e8ace8ab3280c2ac46d78e1e153c3588bcf0abe13c427387848ab31b4c22282fb0d661bb42ac874b0eb21dbc0488033003e028436b45598da6111417d86b30dda025c04880930e121d2405089f502a21d4c52684690ab21d82376c7090e191b5e1b4835b14611ace2cf86f4888b111435986d10a9e02440498191023e04d42c086210c6e1b5a359c6db0d661bb22b9c54f1a7111162a784450ae61cac3588a450cee1cb40a88c688d5314a428545738abe153c2d386a9088215ca222c44513e7153c4f7c5a70d5215742b94785812e02543bf84b30a16143428e878505fa162238ec54f0d710bee17d86d28e13157c2a78d3c8c2b27fc52c82d30c291b06048809303210bee17d86de8b3f02440498aba85f70b343818a510122025404982c70b3e292c19683290e121b0417d89ee8d83153c38e8a4717dd0bee1638a4b065a0ca438480cd012e0244043809500621b044f982fb141209444f482c11429282654b82c1165d0bee10d822705f527ce0488095169e094450d42fb8982068417d82fd1412287c4f48a19125201ac35d80eb143a1354512852d13e52826260825100922a5c4bf8b5500d603842d58b5309aa2d7469789f30b6213dc03e49f387ae14644f6c6830ba11b061638a4b065a0ca4384831f019a025c0488095006227b45858a81151e28245888b0703420bec10d822700d6039426089630d762c3c26a8b190a5a34bc36049ed803e00c410547098122007c01889ed05a6289c1058a0c8b3f0b1c528801f0062167c19683290da227cc384802f003e04e4048815105a629044ea824d14e527ce194832d0db600bc00f81390122025404989ef02a22b2452089cf04a227ca520ca431407291437849f3948229ac52f82c1043e29924f7c9f1150a2b4456982c104a22b3410f8ac693db007c018870993e6082c4f7459f858e0b34381854f0b3e1c2438782050c3d167e017801f058e04e40488031012627fc2cf8a49149e1b5c10586f9040a27b22cfc2c7005e007c09c89ff019a032c04882d314060c74193859f149a295a2cfc1510de10ea61d483ab0b3d293e126824f02fa2af41148ab69493024404989c7049a093c527822914912c0e6ac85808c2b0244049861514b1) (q (ReplayFast.packedGroup 6 0x291e077872e94870194030842494830bdc5ec45a986b616a2200c4010b5128e621989e0944f0a6c2aa8cc88c130c243044a258d22193a50fc4730b0d286e21b83aa87ff154c1ff45a98aa616a250cc5690b25285614d82ae84ab028412a4a0d8a8a2ff21ffc3ff1aa910561ad84148c1318242cb4a0b8386207a504c56308f6315a503c0d90635280e0868138894319e425049ff806a0c5a4fec56505ee16224fdc037004a04fa271c56d09c527d60d9811302d91d76184875c88b311ec22c49f1843608d24f7c44d0afd23962b584d88f1b04943ce4783824a1e323bdc0f319051de66cc89968eeb035c0f1476f888227ba3b6c50f1b451d8e0d580dc8ebb141c2cc475b8ad2165a0a0c10d02811d5e0d581e08e1f03b4387474d81c633b23a3c20919991d160d08c348e87042c644432d81c60cb2392c0f31add1c860368da68e3f03a40e3471987b6348238ac0910ee91c4e02487828e230e443b746dd87221b72367c1a30d9d1bfe27388e48def039c66c46eb84e23682373c0e71a15090613182408bff03c42ff46ab81de1aaa352c3d30d4d1a6e01f86a48cc30f2c388465f836e0352313c0470dfd183e13e8d7e8c1b0bdc337460b837a322a2d1c0e10d3511860db8460878b09d45e942558c1a09521b5c36b0ef20f1438c82050112023438f871889ef1324004445d82ce11a21e3c3e904f203721b5c3c50aaa30cc1e2871306d6022404783c708ba183c375445d811e022438983c706a634dc22e808b011a13dc2568427084206c431384050dce27f428189f086d70f143898555011e02241b585a31aa215542d1845d095213dc38983ef011e022432f83c70e42182c307c35b0ded182e3ad84f10eb90dae3898d370cbe0daa304c54505c513de22484f709e613c43a344f78e8a13dc3bd445d8e26023c044808d0e2a1db410282550c1618243078c050cee19841e3835306b61d5c22e8425023e0aca22ec08b011e0ff4202845d0ec51c8e0eb84aa8e4311243a2835b0e851c4e3a68713011a0224102871f84aa18442aa8580878b1c8438f87250e46023c04483ef1a760f124f6c56b182d27962a484de938730ac03e493b85420b9236cc24b1965002636c8008914713c427588a291cf20ac403835b1021238627984ed09ee243a3a8cbf907221d4246fc4e509e613c4473478791c6238446f4461823611823bac07101ea2fa23b0c0f51a49079602a81e48eb310142334143836e050a3aac54d068e12de25b803a8e230cf41de83ac8ddf0ba418e46e783062f32028c051072a12f41af46cb83de086a29fc25d01e614c45ee4447853614fa033c4c90e2100b631e83ae803b019c1c88775005a00741b2432d808e24ea06ac46302d9034e63386071b55034632a83ae80cf1b9c03b806707462e0a033c0670eb21b9a033c0d50dce111c19680d301a2030c03b807500ce1e1c08286cb0eaa0ca43b081db094e05d41d18b4516ce2edc12d80eb17aa069c2d885e30d1611e418981590dde059c57047558f0e01dc03a83a3168a2d9c5ce825b01d61d523c3c07700e61e1a196c32d13851dae1ce876a9387034c0618296888f1b9c223807707462bf23c3c3a31559111e4e189e50dce03540398077155a066408280e90082111c65887870b66125c6128129082211324f2c0d5018601dc00e817502fa270c0558a3e93870e8c37349b7833203a43c346ff82fa038c05246e780e201dc4da86e707de1bfa49dc17d19dd24e62a184228eeb01dc03887058ede24e44d444a5894a264206ac7750e0a01dc03880d5135201c403b8939872a26d23b7c3890edd035606a87050eea10cc03980710706251a3c3cce319611e162d88cb08eeb0e743ba478384a2029a3bac3910e0a01dc3b5c3a317511c16223870500e21dac06a807308660e4449a46dd873a0e945d54447888e0e443ac40d58dba0e4406a477383da30823b8c2611ae9035606a87590db917e613085f88eb301dc3a84755834a178236ec0d5088d13864db8383135d0ade189899e81ab1b7406a84e1056d1c1620f877289c301c4016801d07120e0c3a489ac856f035436e807700e200b400e89b5072a1d244d440d5873a1b7403b802d003a03543a4875881ab1b7406a84e10eaa129c3b882b7083e01dc1d1839117510ade074807700e600a400e813f02760adc0ba87730eea0e2c554870516511dd6074807315562cac382c1990e091dce016801d06cd1dc603b802d003a1d2457c838b15f51d56016801d0eaa0e2c3a48bb28eab01dc016801d175a1d2620f83668e0b338c62140d58e920352252c383131d035606a8391088f01dc0388bf881ab1384252877100ee01c43b580d50eaa111c382874b936e0e745d540d58e921dac06a80d100ee1dcc5dd874b08411dae3b586dc8ee7138425284430ee11dae03b8071005a00741b1841f0ed60e7c3a889b48ed700b400e8363083e01dc03889b70ea30e8c1d28bb48dbb01dc03886dd12720e8c53f46dd872201c436e893a89c3125c21f875109c21294228876a8edf0e0c4d6476b80e226fa3b2c2670bc113863a884a5074a0e44228807717691376270854109b91d8606880c303c51d7e0cc8ab88eb30e445bb47538ea62b0c0bd8a068ea705f40bb89fa8ea30e8c21f8077071201c43a489b68e9710142474749894a1142397c1e90e511c16252844a8de7) (ReplayFast.packedGroup 6 0xade2608095130a007c01889730bf217ec62982b7041625a215bc095130a07b40498955012224c406680cb049e1dc412082d1056d218637e86f909d21b923b4c46913661da242fc039006e0aaa42ec46b1b8611923d8c0fb1b211e2e3d887c7024a1e2a275c86110ba13ac42f4ddb88c62f9a6ecc0ed1ab935fe1df870e9a7b1fe427887f4903b013c6bf4817902e2074413461b8aca0bf430d4c918356324258cc30916321d6c6058d3d155934c628e84b31a6134ee14082309a6315b426d4c7986120cba0a1c46b028611925a2c51d09b12b061f48d3a9543147450c4a5d893a072252dc06901d6096405f4a5598f2310a45fc10503322a823dac5530aaa1ed244dc4c71a6121d645f889b05fa21d2529cc0319ae082a27bc3db09ed19de070807c8b0f11c45e78677168a161a186c30d0b2d2816224857693f327e40bd8177140927e64fc817d15811c9e39389d88efb294c0bc8a5a8e4f29740bc8a548e371df438d82050e4d375e01a81389bab00cc1b24dd3807e028a6e8c10902b107fe0ff82489b9f0f8423186e8936726e422b89b29b9b0f843744dcb807e26da6e4c45502d931e663c828a9b8f0b242bf4dc5804236f26e1c1b702d537060dd8c469b7f0e243fc4dbd806e0d921a3c039006e0aac1a34ab396720b045b7484380b22f8a323c6470b8d20ee41d84f31085177e07885de8937126c5594dbb80aa04fa6dcc0fb03c536de623814b018a36d60108be28d27131438e86010d2613e2698cd3106e2004c00c8c209b671fac41381c30f3933d61c38cf49b630f7428d4daf8902119a6d6c3cb07ed1a5634a858a9b570f841dd4da7877211926d1c06514412afe2b28abf0cdd326e0798c9a990301a46404da1877a01426ccc107032e05626c6c1130cbd175e02085d69aff0cec1c0841306b935be6b786389a8b2cfc1608b729a6b15142a181671a6a35126b7c62b1acb0a7416b4c5981d2071462c807c9ac325bc2648990853f0a7c17782c28e4b097c3924715837a1c52389c0e50e25111e2aa8446841f01b41074c3f80d630fa17fc19b05fd35761cb804500f9356602b8c128833154c20c4bff80c62ffc09d4d5580c60d8a6a8c1d9061934f61978d3b84e63672186c30d0616037269bc30b0b2a09cc6314d33890212aa695c4710cdd1b76049809708d5138636e84e0823b150c2a2811c91df032c066831b11dd349e5f281929a4b032c2494d2189a61532685c1d703251f0617987c099672abc6594ced880a102418b4cb3996600ea3bac0c70ee933ae0d58316999b018c09f4b158326063c0958b1496b3309c0944b2384960c8a58ac093007527fe4ff824894570c5c0c74a21812e3332508ca1116b228ac1278b2294232844125825114412846508824d1629306e0b28c1a99c7124c2344cd984da092237bc04b0ded335e15082ba999b0d0c01d4cc981b609221a7c34f07752fa62a5854917d12ee60628bb882bf057c0c681ad02390b162b282c4998b0bcc1924cb3825a058c561486785e6219a64bc04100f932561a08c34956f110455b4c93822e1532645c38907462642644c12b007530d615182a500752d8613e821a955730d45554af196e62d841908af08fbb0bbc3ee481788e611ec40b4af388722bca40ec46f103931a62b7854c98c318943624c45821e04442a64c3583620632619c29d053621a2614c2fd16e91db6179876c983710342334307860a0c1a21dc81508761ff25dfc02f177d305621e84430fdd3046409843b0ff5218627384f110c12fe60e7818315992fbe06380c506352fa61a88aae97bb0d041bc4bd5846e3644118491589d224525e9cb5d05712eb61ad8bac977f007c09f86c097770b241984bb9819212522d7c2f70b5e1db2188c31102c20b925d6c35911851dbe1ad876e970f12142cc476f86b22302346c54f0edd14f66b283228a77154409044bf8a8e101c54044b7896a12da22dc53d08b50ace2a882050d6e1a3460282b3055e047c29d84bf08492d76103820900752d5618d827f04f613725a7c2c705752d3663283f481a709640694b4b8aa236325a4c55318ad2d1629b845a897f0d4c25f4b2f8c1a304450a4b278aa2315a58dc2a1026a358258ccc0b07d21d6a588c3e1091d2c2e03b8c94961300e4207491982ce2462583c2cb08892bee688837c95f3016c09f4af3887e1fba570c43b0fe52b5608b814a8a670a1c2998bd90a1a0bb46054533850e14ca569c46d05da1d6a568c05f03212b361748d5d05c92b2e06484929593047c563c18d032203dc056488780b208ca371c55f0ab6221a00ec01d0dc523be04980271575231e46384390882204a463c8c7087a2b1a463c8ef0886231a563c43b11b91286634846f09412b0e55582e5157b06bc0c64abb85ca0b9c04a8aae9573030406581e314952ade22187f28937126c5d2849f15ed126e24d849915e52ace57a8ba3093a2e9a557c2a7055200ea506ca0d150d2ab61848330955706340c880f703c52aa624783e90b292a860948c27038d2a1e184859685330a641574a858a86106c2bb44598d6219dc22c4a8189be136c539c3e706e929ae1f78bb888b3100c22c4a1f80760a9c3aa475d8d6215842878bcf143d18263ae860894cb0a1c10286c694bf060c0b64a5980b602aa52bc205144d293e1cf8399071a2ea2524c4050842353c1a1806306c9)))) (q (q (ReplayFast.packedGroup 6 0x5407d87a900e20f3403787bf0026006419f89db0fd60f8c2ac84c7139a09f406e8195036206bc4f089d5093214fc3ee455981f601c41e6842f085227144f081ad1ada15645608cf9138e09f44e889d50342273407987288f7f1efc3f5c9e302421f723dfc0fb0f520f343df8371098e10bc21489cd138a278413e81ad07d215623dfc01501f61ea403883cd0c9e313c61186670fd608bc4e887bf0f811fae62786670f520f341f489e109321f043eec9d1045f08bc4e947c181e614c41fc47bf893227840d880dd04ae09e413e89cf139a07b426382128f530e2c1bf891f18de275a3cfc4c313ae02741c18d71144a13e23b9c08d0ee51c664e78d69138d13de0798269071613da380c01519f119d629684c504b6187c00882130cea180230fc25b00da187a34bc4c502fe1c02347c22d13a505fe001801102fd184e26081b107ca01dc26a89cd04b6005429080dd13ba03ec48f83a30882178604783cb00fd11d61e5844197da276a17cc5e1138907060a489c48243184c39284c30712097c1e6812106e2193c34187188243004c297825f01e6130c1c483cd00de245c09086670d2e17341fc851908ea158c17c8c568243004c297825f01e6130c1c483cd00de245c34784fb0e3218d432985d30cc60fe40e0847508820482309c25f0c26194c38c468d93a2097c079838b09ee2734346878d843e274a346c9d109860e2c29783cd01e6272c021807d0b7216ec348866d09f61a341fc450587b614144f147899ada271a3c0cd491ac91dfe3bf89af07162ec23bfc37f070a26fa3bbca6314da092c53a477190ea22b417788928ed7224445e82ef11511d9e3b3887305fa22623b3c2f705e621aa3a9c87505ee0bcc436474f8dde1f743f547458d9608e2377c6ef0fa11cfe43882fd112d1ce607481c48e6f1cdc127824b13d51cde4f3824d15211cce37688148e4f1ea43c481250f3d1c6e076870d0e051c5e1e6849f070e0fe2388c0e118d503461de870301a21992381c3bd1b591c06134807e8dfb03b41d0870d07f11be663283f68de705a449d46ef8f821f0a376c78d0f7d1b9617982f710d11aa608c816a8cb70bdc4334659872a2ed225ec1350d81005600a86f909e21c02013ca45004e0244019802f003e00c409d8b15027d0bae06780cb012e024c6714015802a033c0198374813f093c1268a6080371cec00d4015802a027c381418185960b6200ac0150e060bac52584bd0cb206042bb46598066007c06580c103c611241b186e50a370e443b542eb897a032c06081db05d512f606680cb012a024c60b89310a8a15a437742eb803e00bc09c809101261b4415b83910dc90ade3a9872684831bb41208925049624aa120c24d049e259200ac0a10029055e2a289e4813f0b2c04f40a1803e03045f1409d939612f44eb4015802a0adc0ab809d098e1e0405084c70e6615943bb8551012e0254049850b0a8e152436e82e90ece1ce423d82fd18ad028606680cf0a51027606680cf0a520334018821b012e25d41e98091124e024c4a7809512da01bc065897d0986142c2a487170e9e1bbc12080a1013a1d144b84157819a00c410d8097012a160c0ab82eb12da25d44be83d3067e130c132851b0eee1a5c627877f09e60dc20abc15705d7131c37e42418126253c065802f021209020abc02f01960334018821b02ae09060a4894082af0334018821b012e25d419f83d30122249c049894f012a25b403780cf019604240cf843312f616444b882d3085e25e40ab848f08aa05742f5865d0765055e253897712ba039c0bc8744810f033c0668097012a1aa200ac6d30482055c0438015056e0334065801f00622d5418e873b13da1c6c105843312d509063698015019a032c04b8095012611ac2a586ee810f130415b8097012200cc00f808714a224844a4815708aa29141208369128d090619f83d307060f04379837082af1b4c3b8409b82f2071a043ca5109820adc04b80910066007c049893f124225344a4845707b2068c19f8087075a195c32c8c4f0bd20dc436b8429070624d44a58749128d021e04b894901222484019801f07820d944a340158da60adc03780970122021c04a80930e06294449782eb1512055c49f8921128625344a4845707b20cfc1d9826308ae0b4c32d86590cba181c2f485d30d9e056c04d801504810bae528892f0ee229141758737012a025c4c38091125200cc00f83670e22260a39bc771148a025c0488033003e024c169892312ae0d9c4a987118e221cfa175c771148a025c019801f012a024c1b3846b0a961c44175873682af0b64528892f098202440178095012610cc499895b13120b4c13189450c96314c2f28d7502ae25ac0ba817b17d624f24a2c097137a0cfc1e9837107122702497c92f128a10cc4d3492f812e2684048892f0ad600cc00f8955140a0d9c388899d0e7f0f0439f4955819e3492498c01b0ed3025404982e68e7702540498d4c8ddb24a44b1825112fd1b4e2b684b316890ade43082b70ed21b4c2b686ed0b221cea369c7690da61b743b8c0cf01961252369c0cd0196025404985430a961bb436985910ddd1b4e0498955012a26144cf82eb0da51da60498955012e1da239dc09312aa02544c280270066007c4cf8abb0da70b4c39d42b78ad615e404a898513da0b2c15b8223043e262c4b4824b0da5) (ReplayFast.packedGroup 6 0x1b621789c5085237044f0405184b615644e480ef07ce0664036847909820df46ad8ce706720d044ed89e113ae36a45e5863f00a111e612d80ef03d2084c2fd8c230c8211e44f083cf0d9a023c220447987ce2fb4670837513b6275c19c8da0837303a403e407f88f201fc4ee81b913b203641cb889880ff277403f83cb13b606e45f689d880ff01fc23cc91f0372276406c80c5045f0dd404ec02517c501fe4ee821f013a273403f808b0006003c4e381b3036a27144ea89c31a3901fe11789c913ba087c30b809d139a065448b847900fe2784133825b093a02042db85f517b2072a340c66d07e908be4ee821f0c2e02744e68195045e06ac0d7891f138e2754045826700fd087e07680f1043d185e26081b913b203641bd41b9813a273430b89c50372275413389dd035a27240788697123e0e2c1e680090992278c4ee8617138a06b44e480f1079a06cc4e3808b032a02744e6806d0372275413381bb13c2127434b891f071602fc34080d901ae1304294858308fa115422b89db19021ba402289d68d2f185c6db89c48c2f27741e6809d139a065430b89c901e210cc4f081bd036e27544e38d7904ce0b040458c3e8c2f06c451c45dd86f6276227cc2690d2d11e604e89cd032a06ec0de89c505eb1d944ea42918a0e276a04ec923013a0a2e07780eb043f27242ac891e813b24ac0ca89d3044e087c48f89cb00d224c449485b913c2186423c89d504ba36a44ed809d138a06b44e483210db20a444e7850713c502764e9822708f2275412e891f126216e430c892913c216d4034821f139624ac2f185dd013a185c4f189c905ea0a2c219824b13b22f444e74479837224cc4e289d9013a278c27c860e85eb06540d681ab035e249c4e289c71af2275417a82ef0116057423c85cc926706e40de8a39138924ae2d8893112550a4612f82909263248c06c80eb1a5202044eb8391125f334c4ec4927835a06ac49389c4925306f40d8892892430f6c1eb844113b1027649081af013a2722495c53f123d248629f89210116271c0d589298c2e2722490c91f13aa09ac30b89c9035606c44e389e107ba24a402189cb043a248407589d0925306c44f083dd04d601ac0ca8c3b01d6248e49289d0813b14fc0de89e107ba06d44e3819501b2247c074809d1245185e4928616924f30e44e346178c2e278c4e8891f13aa0c8412e80e90f1a272c0218a550496273c5e88bc713b2130428385ab13b5185e48f80e913aa24944e8852d0d56185c3c685b51886272a492c22313a50a4629682909243022c0ca89211881248e219892313b1027606c891f04d6097c4ea89d1037206f44e289e1043a10cc4ec8cd313ae02741ce87f49247022c62080451133334c4eb47858d16001c3c2477b80ee005406e8d7b04ae09ec13889cf139a27440f6877b0426180431a8ce888ef09a41e483e507be14644f089dd13b60e8c07685e108ee0fe23cfc0ed19011c2e22f8d8889f307dc4e781ef139600c4015870b09aa13e43cf89d88e1707dc4e781ef139600e4018802b0e162764219842f13c2277c1f48cf90b22226465481008d97135438540b584ae01d400a80b509822f1c10d86cb139e00d44e5825913a231744e28433113233e44f040b5816a16ac490c04310d522f61f881cb05ea2f623c4c0ff19411a4e1e5833d075d193e112812113a11566117853f844e274a117c6930f1214fc4ef855913c231bc4eb8693139a005407d84c707060cec1ec83710c9e313c61186670bf2273c13c88bd138a32841f189dd13b608bc4e880f30a621c0a45ec53f13be156451c453f93ba1a4c29f87898f122762349cc6f13c622f44eb89cd0f621a4c1ca89dc917b14b43ee4693939602743494815873a0df41a089d68f132f940128a728ef7005426384c513b2328c4f146a38a5e1dea27cc08d09aa276403780df0192031406380c109f2247c07d886913ba27244e883cd0a62096412588150d4513e626a89d901be010c1c8807d0b62180c27c8d7313a113e64ee84f9079a0f444ec84d513c513e607f89c913ba037c06480c50086023427c89d907161ca42db85f50f1202e4131826513aa278c26684d31152271421989e10b22182c249831f115b125c0e548a982920454649478980d21abc34589c5032e1e2227cc9dd0192010c1d187290982080c2d885b9186e1a4445489cd09aa278c1d1852b09f2334c04e48a983d60984109489993ba22a406f80fd123e277407f89c91132273406388bd13b222b410d48bd81fe272407e891f0332023403489dd01be0e2c2198d1513c216c42da868b0c2609944ea8cdd13c522b601c80c906f922a61e583cd13b6356c4ec4899811a066413086af0eca0f3c1e889d313aa27844f18897864e182a449c259049629546438c66912310cc0e04875879e31fa438c081123d21b60de85910a0e3352435c9d3043e272a347c68f139521a603880fd01b9219e0cd825d0d15184e04682630b9902de05b80bb079a0f2c1e783d113b2276c4f089e3012e356c560861313a1156603880fb18de06c425389d71b72219c4ec89dd06760f341bf80150ab20fa406e825704f209f44e78c2d1399219e67389ed08a120560ca8199032e27146b589c68fd7131c1b847bf834e068c3c489c48f3f33e451c472981da01f22accc6f13ae0cec4f181210a562744115879e8a7f)) (q (ReplayFast.packedGroup 6 0x7a44e543038722002217cc01500a2247c03f827313ba037410f83a307ce0f8c4ec89db190a19442dd827980a221c20e0c25f0b9901463ee89dd0a7e00a403f81c104b60a2c2ac89c9033201444ec83cd0712226a028c55913920664145847513a619d411689e300a2272a137c34b084908561e6837f198105964e885310516086c0f781f713960a344e7415d874601a4047825f07921a8c6408bcb007a0d045f8406799c20e8c4eb8d5b008a276c49289d10a621c6a00ccc370c92019c00c8d70823b27140d282f8822f36944e3402f8eca2732014c77b13b22264300877b13b2133c4e2842f13be09bc4e683b313c204744e38029005e045c0cc81a5139227542ac84a705fe247c4f1815d13ba13dc4e88d9d06561c220aec4a7018e036c6548be7061605943ab411784de27340ae89d50ef62764263826f139a04744e38117006a1dcc6b389ce82bb1dec4ec84cf138a09bc4e682c1042a278c0ae84c7022e09bc35e89cc842b085413789cd0ef6276408b84c90d7a1dec4ec826f139a132428683b313c204744e38029005e01fc046808f0df6273c4ed83e108c603745dc850909c5085613789cd0766278408e89c70ef6276403f80db042a023404789cf13b609e423189e3092a142426484e30df5085613789cd099e271403581170b9a17f410a89e304f2307c4e742158ef6276408b84c9042909be1d989e1060609d44e7808d022e09bc4e8828b099e2714035827b13aa06942e9865d0a0a1a2c2f780db00fe0f644e48321034a22b42474505823a271c3bd89d908aa118c35289da87b30c0c13a89cf011a045c13789d10516133c4e2806b04f627540d285d30cba036c1d989e1023a271c3bd89d9085e277c25382d317ce276c22a86a4860704744e3811b023200d41ec89dd0606247c3bd89d9124a1a321ecc5fb13c50c0e3bd864f13b10bfe1f4859119510b4e1f08dda85230ea462f415d811a023c14889ce823b1dec4ec84cf138a28e42e883030b42133c0a7811d0ef627640ae83d313b6141426f415d8d1e278c17f89d50b2200bc2e889d105a600a403f828b07b2037426789c5033e022c03581170206172c2f2831d05a2057422a8bb885ff17444e885a1139a133c4e282c105fd174634789e30b42273426789c5033e022c3bd89d9022e040c30089dd079a274c2198c3f13c20b0444b89d487b31a3c4f184cf138a1dec1ec89d886071a3c4f184cf138a1dec4ec830307b30fa451c43b38ef62764267843313890c0e3bd89d9099e271403f814f0d1e278c4e882d3060616844e682c113aa28e40178029006e00842c8831d155e185c174430393a20bfc4ea868f13c6133c4e2877b13b210cc66e89e085ff0b4c145868f13c6133c4e2819f01161dec4ec806b022e00a4017807f07b2172c2e882ff0caa18cc219842f139e27844ef863501ba141c4ed833f076611545dc848f0b06129c181832113910f663bd889913b10b4e145868f13c616844e684cf138a067c3bd89d9022e040c03f80db04fe09e44ea89cf05820b4c36582ff02ba0f6422a89e10a4a1252347c6010ef627641ed85a1139a133c4e2819f011601ac08b85d118461c744e8868f00ce1e1448f471d899e27142d089cd13a61dec4ec83db033e045c045806b0ba2308c26482290e3a272a2d0c03510ea168414589d1125309bc10d45a190ea24a426789c5033e022c3bd89d9022e24ac4f189d3044e247c26185a0925721d401a8b6092531dec4ec803507b62d844f149278b222ee217fc77b13b2133c4e2808b033e040c08b842f13be10cc4f0806b0ba218cc2e585e519fa0b4c65f817505fe0c7c65689c890eb1dec4ec887511330f344ee48758c02130426789c5033e022c3bd89d9022e274c11385a1123d1fae17b85188a7f14fc4e646b3808a1c6c35989da8ef700dc1bc8cf107ca278426789c50792069c4ee821f022e0f7c4ed808f00d6174c33685d10d060f9c4f180c9004213045f1891f074614ac1fc84730a311b663bd89e28d9f24944e646cb8bce17f40f686a785820842347c28b09921cbc347469d93b613046ad469785a21b3a31ac3c907ce0fa41f189d913c2276c22b86a68c03087c4ee44cf80fe311a23bc4cf09ae153208bc03504ae11dc30089e3043618d44e28115022e133231ac02f04ae00a403f860113c600d423b821b0a3e037428e863513b21a5c03f843313c210bc24989df094e24940804697844a27444ee85311b7d18d623b86350c02278a31ac0370d95180623b825f124517ee10d84cd899a348223bc9cd04c2273c13389d50bf60b7c23b826913c601fc30089e10c2f1644436840d092918064e68261139e09a44f1850713b6099c4ea85fb05be271c16880bd020600dc22b86cf0bd619741d9833f14e627622fdc9cd04ce275413089cf006a300a23bc9cd04ce275412b807f08ee0c7413489e307c6276c1f389d9067e0fa44f089dd04c2273c13389d5017a040c16882df138e1b3c2f38c4f07121faa23bc2690a46278a136c19d10e900c6262826904261804336863508ed00ae01a807f038213040158217139900ae015821f03ce00c403f82690bf6023404789cf13b609b40f883df139621a448f8213186e16c462145fb84d20f4410f81e7184100ae018802b034e06640d289e1139227541f286ea88f3130426a869d13b10ce61e8826b0b99) (q (ReplayFast.packedGroup 6 0x366a03dc07b049a093c58e83c3164101ee03d825116a20f0c5ab407b961a0f0c589407588e623ea039c8fd08e62412036c1b71621019e2a28b4e80a306f42494043835627fc66b810d14bd00be13f8d9e805303bc0e040198dde1d3c17b82fd0fa5004e0788d0e80231e1c37f88df11d5003e02f8a208013003c00489cd0022275412e8922802300244e6892500122734028891f001e274412f82590022278c4e789d9178e02d4269872b13b500264e9800f04c2273c13389d504d2278c00489dd04b6274426789c500a2247c00989c9017a02e406f8917064e00644e58043188616dc2dd85f50cda0e8c44b8d6913c2271c24e85ff189622f43874019801e096c11489d08027003c00480ff13a209744ea825f13c6133c4e2801113b201b421989df05fe2782008c00f04b2273c12f89e304b62f444e6400f8012030c0078011016e361a008c051002204040044011801e02ec26789c50012037c028891f124227744f183cf002227844e689d3112e0bd2008c89913b2014448f83cf07a227844f184d500cd003e26789c5003201d4004801900f616c430184cf138a067c4e3800f00262734017801113a2037c0638051123e00a403f8117139e01cc43541179b4a074c6b4407383d6224a00cc00f00262734017801113a2002406f8051123e01a461d803d008a010c00c89d6805f023404589cf138e07dc6b34013801e133c4e2800901be031c028891f005201fc08e89cb03d201cc2d885b70c0617d44e9802f13a2224c4e78013063e0ca44e481990e721abc0ba808b022d004e028891f00fe04744e581e90012037c063800f00e616c461b82110c0600bc4e88893139e084c26789c5002635a4107819f138d047600784cf138a002406f8051123e01a448b811d063e01cc2d885b7028a17d44e481990e721a2c0458b0280e7002406f8051123e32c403d800300e5051619489d2823b00bc4e8800f099e27140048051123e004c03981a7033227844e48d8700f616c461b811d13b213dc30589e2823b002426789c5033227246c381a713c2067c4e380c901860304028891f005204740a289d70a621aca0a2c065068200ec0f38213024313041bb411d8012133c4e281991392361c0d389e100a2247c1cb8ce113ad01ee00484cf138a06644e48d87034e278406f8051123e357404089d70f5233844ec40738012037c0648051123e01a434585cd187616c42fe80070102084c1b784c10bb900be00789d3064e0044009c08d01161c62008c4cf138a002407f89c90332277406f80c900a2247c034868b187616c4022808113ae0e2c497400f899e271400480df00a2247c4ea81a5005e248c00480df00a2247c26789c513aa069401784cf138a27540d28051123e01a400480df001e1a2c2d8801113ae004c01e80430033272c0f78009018e030c0608051123e00a410d84c1007628841a089db0d762762009c4cf138a27540d28051123e01a400480df001e30ea008c051123e0114009400f93aa133c4e280030022003c4e580130b6230dc353878d1399004e00480df00a232c448f400f8502014410182330012275403989c91b0e02344e78bc70982014448f8013001e133c4e281a50012037c62180190b6216e432486530c3211e44f1852d0fd61c92039c051123e022c4e3808f13b6000c26789c5034a002406f802900fe0c8403d8c4302ea16c42db816b0cbe18c42fa82d113c2072c23983008063129c1694019828a30ac62140098012276400c803107ca1efc4f040318012276400c84cf138a06944ea807300fe067c4e3809300ee069c4f08cf90db100664ee80730012276400c8031139a096c028891f051604744eb8045072e32040bf808f0d39047600489d9068200244ec837513ba01cc00489d9003200c44e6828b07ce0f7c4f189db0a5e023c1bc84c10c3d01d60cc89c880e700244ec807313c60f5c220407380e6278400c8031139a096c1458051123e133c08e89d50012276403b870080e70f3c4ee400993ba006401889cd04b6014448f828b07160f342638008806300c413a89cf04fa278c00c828b0a5a1e3414689ca8063277403a8019050201fc00a80dd02ca014448f8019051600a403f807313b213541f283df13c627844ed8217029200c40ae40738032048428f89e28063069c4e2401993a21b3c00c801500fe131426389e313b200ae1398b0a8033014448f802b00e601d403b89c50c0227344ec839100621cc416089d513a608a44e5804300fa16c400c81ed13c500c64e9802b006201dc03a84dd13b201cc4e281ed912e28e2018c051123e01d44e680730c022754133811c80570be44f1801500a2247c03f81ed0056273426e80310b9203744e7860104e202342fc89d50bfa30dc2d8808100a2247c1ce89d719c2248439089e0805707b417c89e3002a01fc647802b13b208744e5860104f100ae1e4802907ca0dcc4ee89e1043e00f40158bf0843f014448f89dd074614ac10f87290b7216ec348866d09f60fe42b88497093211444ef41ed83da1b3a13cc051123e010c014807f0b56276c1f0889113c107b617c89e300a2247c03f8269006217244e786010bf230dc2d881ed13b20f6c18141ed80a2247c40a8278806309a4028891f0792180418189d907ca0f7c4ee89e113b614ac1d185e10062068c0d481ed138e27544e782df1b2a) (ReplayFast.packedGroup 6 0x185600e8614801f007400746cb803a368a017c01d005d1b1e00e8c9e8d7b00746a846bb803a2b02359c01d17d11abe00e8cb2860f007418346a7803a30d2352c01d155d1a8e00e8a1e8d4300743aa42fb803a0bea2e4c01d0b911a7600e8d9c8d2700746c74691803a1baa347c01d1a591a3600e8d408d0b00743a34675803a33e206ec01d01b900ee00e803a8ce700745e44415882a1fba2aec1250f65105620a855c86b70d6c3f6455d8aba1fea327c8eb1186193c33a88dc8abb10f42ae828d1a7119263d282870c9219cc3e246799a3211a233bc01d01b2185220aca1b0fea0a3435b8c0d082a1fb233ac3f1176119ce17786c68cbb34f43fd4035806a2c22160c0110da634c424882c08cb312cc28e850a8ca3236443f8a651091193e4678bad11c50da600e83691b4e00ea324c7b3040a1fd2154c2a9054204e2323c4490c8d12ee00e84ba8c8f120425446358902164a319c01d17a50f1e00e820716ba12e41e34609950e150c3048464875314741d4463199d6064a0b7c2df02dd18ae00e81311911187e19d835c8c17182c15d4617826a182c69f41e185420782305c54b084518065028449127117f6084845502b10b561778b2305a917ee09a8426887710ec55345f9833a071a2f6cd45153d178609a84250a960aea2eecab31545175e2198ab48ba710ec5524247848e0ba22e8c06315a116ae2028bcc8b47153417081fe8a6b19cc29a45a1877e168a2cec52b0a622daa2c3c0930ec514661a080c906e9117e1c18658869f117c1f0834e8633032c39d831888ff0f4412f852f0a3111e62a8855311e1029e1e583bf07ea3194053443b887610cc2168b9e88772e842178ba6881b01bc1ed8c50878f15341b4c40d081600ea185c3d10a5e0fe2182c0ff06560a5a175c2eb032e067c54642eb8ebe2a0a169c07d091601040044095812a0f1a155c08b189909de0da82dd0d51083e23d890683c30c2417140cf80b20da202bc1af01f6033c0ee814f00ae11b43ac80cf18b6119c2a184a90af2113a03dccd7062901c625c83b90a15015e06780fb035e01c40a781dd03b601ec04f8057060a03746c7854b0db9027e1db847e80f70c2c6d78a4d0a860b4a02bc14f01f606bc0678c4903b60cac60e8c5b05da0c7406d825704ee09fc13d876105d6142c1dc80570a96101438582bb0f6229f4393807b14462d6c1288b1680f701ec516824b142501ee126824f1649015e3b0814f01f6119c657842317c6008c010805900ae0afc155854d0aae078403d84790dda10ec2d087ae80f71eb4107806b0a02027c03d45018f3204943dd44798aae2d2221dca6914e214bc53741e180ae01643b081e108f20df43f7843b013e214c427884d14d6214204fc00914221ddc04f839314dd10ee39385ed1422154462b843a85d7151c280846a83c30784100c81109e220320f0c8f7164e23c2067c0fb035e01c40a781e1019e0bac04b83b901ba09ec2c3875908ce306c2a3854b0b3a2b1c01d8dbb0e8e080203dc0090116083c04f807b033e29bc5348a7107a21a8a2d0c09f0011161e0a7807101f6078417580cf012e06bc06e85871b720c2c249452d978614b45b44587829e078403880fb05d6025c2ce81af0772075c2408315155e2b32175c0cf035e11a423585470a1609fc017859105d6075c18d40cf819e0edc234846b19f2151c28541e180e202540f083b708fe11ac2a58405081a102c2ce8ac7007636ec0f88bfb0e1111fe23f84688ae3165456085968ab3023412c85cc8a7f2adc3fd433386120cca284c54b080e10245ae8d3e8a0b10a42168aa289f7032406c81da89ef0f8c37444ef8cb6227a00fc01f1ba9138e6b7832484cf204c3cd81250f79098e13382631661137641187e903861e62158cc330561134e0bb8cc4899f1d9c3b542f385e63592266c11518b9026e0cb809a858312cc16044c981e21c5a25bc08d14b503ae075808089470f4464d449987a61b82247c3bd0d25078603881e0891700fc33b445b82ee36620d9c03308b502f60c180bc82e706cc0b9448980e2356223cc56b09b511d6010874288b7007c4774441982a3042137c34104dd0f661e2823687af1d1411b406d88c601b21d9c0611825026e071809a870309346e9432986521dfc1c78387070226b2194c74b06520e6c1c989b486532ea41d089a8864f15042a480ba861b04cc09684b686070a540e983368603158c17986b50e5a162a17fc44908450be63508c2f08450bd62248d5e85af09f411b42d385a60374245830c85a7122468342c18a3a0f14285428d8aa2154c464428b95e62b84405427980c61d22107c20f0e6e27a213ac85f1a2108361068d3a84d309ec10d4261879a0fda12dc04b06ba191c052422989a613340fc82aa843f0a5419b4217831e16440de827f07d212540b3831c842706640e342118d8618ac33c845b05ad01de03b8c94841f026439b8a8f04a22a5a0fbcd1106e907be0118035027507b613d8cfe83d7031c68141e98f2e203c09287b883c303ec17d41c19986165a0bfc2ef05fa22ca0b2c5df184e332a0aec1070bad05161ea8d82823b063c02d818c822f030406581e0818704340b640bd821a06ac0b640bb9a220de205cc4710b0e1a1425140118022238405c84f509de243205cc8e11222238448a40b781f208da05ac037004a04e203fc09707c2))))) (q (q (q (ReplayFast.packedGroup 6 0x27b41b0865d13da1104227809f058e08dc19484d50e5a14b4473409f858e0a4c04f81ef0c6e0ae45f982bf0a92336467b8025043a12944f844c78f3e32040708a36894b27b4227844109c2197210ecbed14e6142a04fc09f058e1974227844106c21de204fc01b043a31541048293052a0b1c31989ed0af215fc22289ef0a86151415d8361027600dc0868379013e0cac65781d1151224ec23380dd0a3613e423084fd098e12944cc44c78792146c26344f990f6231444e87471851131e2528b8f17262d0407684f8894b129421ac435098a131c5c444359672130c5a143078ff21fdc3fe850f0c35027e16389ef0af2151415d8209027604345dd801b052a0a4c10389ed088a150401b8605060e027c176837906c2315418f84350aa51d1e462847b11811296474847b11a910d6252839d0869181666c8605063a334428f8d888e8b27b438e47439b2e142a30dc7d50f8a186c3fe473996721cde1c58b3c8e63307415f472d97620e8c4d7472b89aa365a394c0e101d22802393c3410ea11c9601b802502751c8667b82be83bb031c06b81dc8aa71ff43f787f10aa6282238ec23704d20cba38dc0e9039519de33b83a3072a263a38ccd9117c604dc15f443594622bac21a8ad68e0310fc41240738e0201ca38bc12f05751c2e6738d9714311bee37d8b7c8e0b13b44144073921611ec039470188de01ca302c0db0c091bfe5c484c716851bee4cb838517091bce064837a8cef26541ce8b7a8c6f19dc15f44d385e6134c31b46ef84fa1652375c7830fc1140628088108dc7019c468415f8296311c08a815e8dbb339c25546c78f2a282c3f2430b86f20d2c21040f381e60c2a1c0c0e107011ace07886c68a9f03c4359416f836a05ba182c271060911e62a7847883e307c452940d18796034236cc3e910d91b3e077886680270674009443d887a20ca363c3cd19e91ace0ce8a5c8cef018c67b4633996a052c15282ba86330d641ab87fe819b033418c45a98412018c15f459d858e152c20484070c6514b62ce852c89cf22ac27388a48a4314846b1457382d211aa2afc7530ee1156e16783d68a6f15cc29b855f0ab61b8c44285a9111d01d623d80748cb706f4198462b8cb60824103862a8cb70ae415f81310d4d18ae31586a70575147e0e8851e83df0a8c0f74651977212aa28dc51b0e091926645899507222e0a318c46f11fd110e22189f28c2b031c10c8bd48a77032414b4533988a04ea290c05d00c2064a28fc483095510f621e880e841f083c47c4143880a050a284c0c5159513be02f8192825f04dc09744bd868229ca24ac493036e11aa238c065110d105624a84aa825f04bc01d4333825a00ea17fc1d9043d0bf6086813a84230bf4695847102a208420f0c135097a142421141c38a3e148406e417f838621bc0e1817f1129070e27782ef0cb6220a033c7f900ce19743fa89ed09ca1fda021c1e10085019e03383ab0cb9019e3ef84150fea1974224843700ce1fcc0e185510a762b4c607406780ce1e3a0e6cbe107ad0706686859880cf14cc1d584150382019c29981cd0666192425686150266358c0c7816105fe1b7230ac42703260c2602f8d62839b192418481d703a6073430a8183141a2ff41738545003a165230ac4230a861b72299c1c100ce0c243b486cf0382019c1848769082a185429983330326063c0968133083e10740b084bb0c621514171845109fe2e1c36c463186121da454385950a9a147427e8ce70d65185618487690a660ccc07c8d63047e14e40998161084a1b1c2a1858f8a461652299c1d708a1019e0e08c1900cd11862308533077e0ef4518453396f20f0c51a4461946e2e2c1e08b7a86cb096459842c18c620642033c41500ce1014160406780ce10541b28451026a0bfc230436588a2353c21184270812101c1b286ef00be18c217fc56d0021019e0e0841503ae019c2a182ff025a34cc0eb8723090e163c18b8c63031e03e411f42ff83ae342c21285390e4634cc06380c5019219da033c06703ae0bfc09681330c2a14cc20e84ac8a67167c25d8d3703fe153442f85328c2b120431a84fd1a8514ce2cf84bb03ae1c8c24284871b1235dc2c8818f1ac6318a033c13500ce0bfe2cf8d370a66121424082fe8a67164c291861485ff121c33b41c18fbe1fe432e82ff0fea07042a887b30ca214cc3f646518ca20bb42728c0b0a3a236a0e0c1c10cba2c6c20a46499492246217fc2ff0cb9185e09a8cd6838307043fa861710b62114102823d1129185e30b87f88a670fc429987a48c2f07043ea86490f651186211842102660d1e1a3836485ff15a450284148383197420a813505fe1fd42a881c108da2aac2308135084610dc3f987ed02461fe20e0c5690eb61bac0e042ff826a112417f8617084e101c03283648ddf17441b246ed846a08c4370c0fd17c51b0642f81f685af09cc16b46778d821b843468ced0319032e06580d70ced1bae0da8abc8dc3108c21284a70326063402f8dbd062d1b3e16686ce8abb15743c742bd8ede234a0f7c1ef05791b761848aa9150d010e18482c7008631e455686f3052a077236cc7690c130a5436341e180860256240860880870c2449d81e1058e31e455682930085007600e80948b0f00742c343b3803a0eca284c01d0a1115c600e85708d9f007458c430d803a0c3203fc01d00fd) (ReplayFast.packedGroup 6 0x20e01383430bc20a2c03d84b902fe239401383430bc20ee40f5801b006e0c5404280830286052408f82c08287050c5ca8395173907ae2f08025006e006c28d829302920c5c5644149851a052435c867103d505fe1a180270bc21974225817e80f7009c00d807b03c32ae4315407b83c2009c03d83e706f60d042f0844d0af901ee01381e10682178401c860f0696009400d86ed002201ec15a84ca857b025c1a4862a84f3228445c82ef111907860f0802704f212941b042798bc227ba12ac0c7019214a210fc273052d078600d802708a20784463821f06c205fa11cc2d70a5214ec1eb421f862a087a110c1e3145505fe527817e83ff231c0bf41eb8972355c20c841707fa0d441dc82bc82ff117c5d883891755052614688cb119a1b8c45785af10f9027e1b0809e8277229c48888bb12261db4487412f847224a411a408383fe05fa03ac3b908160d42039c0731721009e0138075026212b403a82c9018a006c041825502761c8411080c917de04bc22781810af20dec2a282bb0e4a09e400c81370bba0ca40a1c38907062e5a09dc2a119ae0bf4566412f88ea052203ac12f0afe01d4150801b19ae2fcc1048027025e112409d810d159a035c0c081ea826f1f3c3e684e50f9504be03a82a119ae2fcc104801b028604bc09d87251aaa043456680d906ea110437d865c825f01d466b873b17e6081c0a182090ce610840978341026d050e0a1844e8527035c0f5c4f907ad050e03a81430cb9073669e88b111020bdc476414399ae107c33b407580ea073415d85450af601d40a1801b062a07aa0e6c1430e4a01d46aa857f039907ae00c844116e5073632e807700eb01d41498181003607ac0e64075852606040a183070526060403a80268527113c0a1c2550c160954013801b02860a4c27d8cab09510a4e01384ad04ab009c11dc44904231974066c44309a901d636e8648804f006c0ef80750e76033411d80270db61bd438386df0da20844378423b8122024c00c89f70da1050e52481428163031c10d407580ea27bc058421f82fe2dca0ffc55f09d2133a058c075118e114c1b0809f0036077c15f8075041207fc229821f00360b24115822117de02c203dccd700f600641da41ff88ea052a0b8c5ed15e221cc27a887880eb0afc103820907e612e401b86730406006c03a82a119ae15340b882c9018a14241b484d682e300dc25c867302e20ee42b9836909260f941f4835100e207fc11d857f052609520b8c03709ae035c27c81710ad60f5a0b8c32f08a214fc32e40758412006c03a40b1865e114457885ed10f221dc278887280eb0d5c01b8075016205c21abc03706ad01d618a84b903be0ad403a854d091a155c00c881715ee247462b8db289f3035c062829689af05b456644599ada31c4172417180320c540ef817113ee1e3c3cc84f30f290afe15f863700362fcc18a81df089a0a2c00c8b9915ea1b1c18c804317450c1e1468306876b197422988c707da2e8a15fc01b05720afc5f982a3025e01d418a8019091a205c5ba43a586f63324299435989ca20da03ac3b9028501ce03a807286af0ee442e431d8972142a17fc0731721083e480841711e501d6107807509ca11cc318407580ea11bc481420f85fe139410742ff80ea2422164cd9117c6015415f421f843e01da163c35706b22132149c51b03fe1d4210fc72706cd07fe20f8bfe80ef01dc1d28399073e26b20f8c36103fd04c63d887308037006c163829303e20afa00dc2c70526006c0988c1d043e2f8a065c1bd01950a4e00d84590592135c149864d03ae0afc2908d0a8527006c098812b08b20a4c26b844906c20b246a3864d04e2167c0eb84f9056a358c0c781b5097615e422282d90a86317c18e853305fe1a1434983b506a113e61648d470c9a075c5f982b91ac6063c0da8d77193a120439144d7803611641648293089a129627c85e088b30a4c00d82c708a2075c326844f026a17840c985a91ac50a4e6e38293003607841b042938036302400d85fb088207fe03b809f9a7a193a03bc72d072a0e744df401b858e006a021c7f90fda0fc43f9401b813e006c38c829501f60cda00dc09f0a82010c2d4829305720afc00d807703fd095669e884b11c6230c41e855104a90a4e2a0809f0086006c10385a907e60d04324865c83ff107c09bc7510cb9010e2a0809f00860ae415f8239046a006c2a582a30cba04dc14983f3043612940ff4043840e010c38e8043046e081c1048541013e185400d859d07e607fc1d38bed07721b4c28d8d3d11c6235c476855108b107fe259835108ee135c39582a103fe142a021c54100862fb428d865c80870a5414982070412150404f801b0b3a0fcc25c83510aa614cc66c82a1008631a22a9c4b906a20dcc06e842108a2074432d84aa8a83027c16c84f90cee0ca229fc48d07da205c5e043ed87da208c1f788008a672fb43a144f98af215fc2a2841f0575138639c896e89ab20dc279882c865f0cbc29f44a597da146a1f9c6a70e2d0fb61f683f3100d0cbe55b8700813f0b1c04f832f05720afc2a2854900aa14ca197c09f058e07c611587b1066d07be2a18350813f027c163823903de0d840f883298fee1fe427287f483e30b1c04f81ef041207c4252832883e32fb41bc8d97064e00dc285813b03e20cba252c207013e0b1c3a2844e83df)) (q (ReplayFast.packedGroup 6 0x5141d68433159e115454982df02e50be60ce82790a1a2cf41e7831701be032448d835b0cce19fc1fa83bf07862cec59b86e90a0e115413185cf08f909e659e83cf062e037c5a182f9166603f44b7827916760efc1fa82ef86b6199a13ccb4305f22ccc07e896f01fe2b940378317167a0bbc13c83590bfd09e617c8b3301fe2b940ce80fd12de2cf41e7831701be0324288851304f22cdc1ad867f08fa1154374435b862e0c62177cae501122cf418b80130b620bba17cc08900de2cf41e7831701be097c07986630d160aac0b7c1a7060d03ae07c80f5046d000e5a0800301d62cec0b78a1701f20be20b7cb41000603ac59d816f12de03f417ccb3304be096417c8b4286b3199c18cc5b5091505be59e83cf062e037c064816f0b7619b418c416f862e122a075cb3d079e0c5c1ab86670cca16d432a85bf01d62ccc07c80fd05de285a075cb3d04ba096459a8b3101d6285c0b78519166d05be33086f708aa115c0ba816f159d03ae18b80f501d625ba1abc317167a037c1fa83bf142e03e43e08b3280072cf45a083cf062e003450b80f501f203dc59987c112de2b9459e831701be000a1a8cd6d159d000e03486670cc616d4009800300f90d3618b87c11679003659e8b41079e0c5c06f80c901120034549806b034e1a2c331831987ea0f0c18c400d967a2d041e7831701be032406380c1001a2b9407d878912de2ccc01f807d0b7619b43e0434992de00fc59e83cf062e35fa006c089167a2d041e783490c7a004c0068bed16760efc1d74349862e2cf406f866307ea0efc197cbed16750ca66698b38864f01ac549431d94ce0c6e06a8b3a862f2cf40648317072a0c666698b36862f2cf41c48b38861b172c0cb8199060f2b3c17fcd6d152503560ba8179159e043406a42fd8e22093417cc50716610bbe245896e83c709540f142e98ad6113a171c0e918610b5e2ae87ee847308e42e942d3901220e41f888268597118c6d542c982f6041c045806f07b6097c05f85e902b211541dd42c3883e333215fc41b06cd07d60fa82be8583008c6eb42bf80221eda15ec08d1a010aee38a8216844b0db415d822508690aee261899a857314ac1fb42b588aa1232106c203041909f62b282c318c219ba0c8c38b05a5027e2a185770a86281438484070a96151c20d8a8103ee136413e8543140a1c242a581f703be10242028191058206ac6dc851b00ce13fc04f42a58c76188431784d285472d1c2168a948543064c0c7810d1b750a4e1868424851b264c4cc845712a10a2e360837484f30f0c5ef821481cb03942ac426f87960ef4356426186fe0982136c04500fa37640748ae684ab06bc0d8875a848b209c3e482f70fc508e6282843a845309c4605409d86f60de4064809c844301a403789908437339c6cb8592841f093c5a942098e0a1fd2103c0b504dd07fe09985d1084907d643284e510c507c61b0851a83db070c26d408198fa02020f5c0e319dd078631e8c8c839b01846678138835b200c40683550fe901c618c807083030044114417f802207d20b8c0f104d9034619e80d0814f039c053414983ae08fa0a1c51b00cd00d601a81f880bb149429180dc804f01746b14011804e2c1c008413b8c92019a004c9f90efa002209ac21b04d21bba021c3ed008504c61f484aa825715b428e84b309b614742b683a903da1652066c8a309cd02c613c86e50e7d027e171831b05c606d41744087978e01d61938532804f01ec01382cb0036033403a407b888634f203ac1cd11d6238c4588b4b109501ce6a1881680e31fbc1ad87f4806706b417c402780660a8466b802708b2006c0398bf90e7618ac24b814900e2021c0b881ef01961052038c0270066335c0958bf304121cec25d862b029201ec150801b00e6185c17682e3048a0044043850306c215e41eb8543052e1bcc1a8401180f60042019c07b004e00cc430862a8067009c03882bb026a0ae41b0820700f612e41d28075004e01c415d813500e600cc15c836100f6081c25c83a5010e15fc21b81ea810f0b2409886508067009c03882bb00f6027c095856f026a0ae423c801b023e082401983c703e21ae43588671179e04ec04383590879021e0bf84e5041d01c6013807b0a92021c31580250162078415a818100e2050c6ca83d88163009c03d8549010e18ac01282a3016107c660a853683c30ad415282c1158e02b40628316816304bc37680b10591060603d801b03c105c60ba82e5030e05c20bfc3ff11e905c64c68ae91532372c517409f802a18aa03dc181042101ce013807b0e7618ac0a4861703fe027c0a4848d00e615fc463414982ce102c1dc846a813f009c03d861703fe15f4463817f0036123404f8bef1a2614b417f409f804e01ec150861703fe15f4463801b0e7618ac0bf8bf319ae116417282e30306140c0a4834b08ee07c404f822b02e105261b0814883ff01ec0138617089907be06d8a0682ff009c03d861713de05fa0f0c255059208e20bfc07b004e0a8430b873b0c56114c4638361013e07fc1a584cb002101ee013801b00f607820a1c0851a4d020e3848ca880f701ec041834d00720e9203dc083004e0af403d801b06e6009401b803300720c7412480c701ae050a0a4c4b503de1362041c025006e00cc01c807b004e006c041831d0492031c06b80db028702b4110849306d1) (q (ReplayFast.packedGroup 6 0xb84000800701a62cc2028c00f12de03d450b800300c22b940808b3d0bbe17dc336806500a20d041a18b3916760efc3594065967a018457280030202177c2f885bf093e003c4b780f5142e03f459980df0e9a029403283bf06862cea080c19b03322cd405bc4cd1525014607a8a17000615142a580c10092011c5828a67021e1222007c06115ca2cf4062807902b62a4c0cc800f167e127c06185b70b7617d4336871f00a22cec05f80b7142d02fe0be80be80a32cf41e58356801f0184572815b1526066403c806900062cf406f8ce116720f3408080f9166601442da8559166207f40b9808f01162cec5678119001d05ce001807900c22b946708b39020203e4599806902b62a4c0cc8b3d079a037c02885b50ab22cc40fe854b02e62cd40148b431ace1b620b9c07900c22b946708b39020203e45998b3d079a01a436785b10185056e001811518e501860308b3701820324063869d166603143478a1701f625bc00185450a960c5c59e848b0b62180c0ad83bf16760d0c1658acf00ca1a6c0bd8a67021e018c01d83b303fa2c146b98b3080cb000c06380c104a209345828b3103e60194352824882b70c5c24585b30b7e000c2a2854b0e262c14032817e80c3030406480c70d3a2ccc062868f142e03ec4b780030a8a152c18b8b3d0786056c56786e70e2205ec1288a67160a01840bf415b818a031c064868f142e2cf41e180c10d3a2ccc07d896f062e035438840e588aa039206ac0030a9215142a580c7049a0352072c661167503562d18b30818725bc028c31718ed0016008810f0585000e07580d50182032400180c701862b9434e8b3300a225bc0028b3f062e2cf424587110b7609343368b31187a2d0c28380e507962cea06ac0c10192000c06380c315ca1a74599805112de0224034846d062e2cf406f891b077e0f0c59d8b3706860b2c56780d516860f4412f852f091616c4329868b0a2e14540d08d8a81ab2cf41df84fd1675030e028896f007e001459f8003062e2cf424f81b90b6616dc2dd85bf0bea19b404d8acf01862cdc06a83bf0389035618b8b3d01be031431380a507ea299c1e5831a818701444b78005167e00fc18b81b90b7619b42d985bf167a127c00180c507861bdc1378627063902fe06a8a6680a3001459f8003062e2cf406f80c501ea03ec50b8ae5093e014459b83c3017e05d40be817914ce2b3c06a80c3167611541e581e10cc102fe07a8a17167a014459b83c3000a2cfc07d8ae5093e03f4599831701be1bdc2e3866d0a620fea028c0510a322ce2028c0f5142e022407d8ae501fa2ccc0028b3f00062cf406f8051166e056c1df8b3b068637341658455159e05e40cb80bf02b2040c0848c73152502fe1e6806f093e17ac2f485e30cda02fc2f784c9050a07220adcb3d01f62b9407a8a17000a2cfc06286b30cca16fc3138a67085e30bc549414581862b3a028c0fb15ca03d450b8317167a037c1e1804b0d66199c33286430b7e10bc30f881d014a2a4c2088a6702ea0792002c003167a037c0a28b3900de0f340288a1702b603f407d8b3315ca001459b83c3009605cc59a853104c2199c3328c4f0caa16fc10a81e7086a1154493417381f62b9407e8b3301120c5c59e80df04ba066c2988c82800b056c07d8ae501fa2ccc0288a1701122cf40a28b39079a01bc00180df0192016400283bf16760d0c6e682cb06c61154567841f032e299c22d82c90bd22d0c05f850706c900160ad8051142e051459c8003062e019c07d8ae5167a0f3418b80df018a14245dc849708aa0fd433285e50caa16fc0f384990c4e001459d8a6708c6035463a8acf05d605620adc051142e2cf40a28b39079a000c06480c7018225bc0808ae50d3a2ccc072805112de285c18b83190006014459e80c10192031c0a28b3902022b9434e8b33062e199c0ad83f10ff1056e59e814516720f3418b87c08203285c4b7803f167a0f3421b831701be06fc1ad81010b82179c2f986570cce0a0424585b102e62cdc0ad83f501360efc121cacf038b373c59d415b81122cf41e6806f01be246c24b8bf708aa079c1df8b3b08c62b3c0bc8197038a056c34582f117b1079e06f80c50c4e029424c831c82e7122c2d98641007e0f0c31383ff0c3d014618b80f501ee25bc5728c77167a000c0a28b3901ee2b9407c8b33079a0c5c06f80c90b6216e42dd86530c3219b40b983f9092e1aac59a80510b0616445a1843508fd05ce07c8b330a622cf20b8c2ed06421b3c19a873c828b0514075c0eb142d0516064800319c22cdc18b8b3d01be0f0c0a28b3301fa25bc1778173168605c457d858d17b505ce1e882b882e32cdc59e83c300060c5c06f84cb069e2cec1e583f5092e14742844145967a0c5c29887f881cb0c5c59e80df091614c46be400380062cf45a0849d15ca03ec07f823680072d040018b3901d6285c0a28ae501f603941a48b3a81cb03ec4b7803f04f22cf41e783170e1e03fc59980fb12de02240378b3d079e0c5c06f80c50786141c59b8b3104b2039462986070b961b340d18a931ad62b3a072c24d04b201bc1218d7303ce2c14365831901ca068c0d38acf02262a4a0a2c08900de2cf41e7831701be06740a281710b9a0d6c4b780fd0a622cca0a2c279167a0f3c17c896f01fa2ccc12e8259166a2cc41a686650caa141c59d833f077e) (ReplayFast.packedGroup 6 0x38624b80010f822ccc13980dd0a3e087a06fc001079e0f445a08b430906070c1be409b81a62cfc1d0848b0b7619b42db85f501c2016c054849707ea0f3c1e883cb16822d0c59d865f012e0bf45678b330136003c57240bd8682042c54980d3017a2cfa069c0df01a62cdc031841f18f5034e59e80df000234144b780d307960cba07ac00100b6296206fc0011a0a25bc59c8b3d09c20f340698b37083e034c59b80ed00b602a424b80011516355450b834309162cec2dd83bf0d01000e02d800281a7016c05484970186376463e86ac80b7034c50b805b0002037c072cbe312dd037e0698a1703122b940c38acf032e02a424b8175167a03c40e385f30b6a31dc1d18b3c81a702a40ba849701ca2cdc07a896f01a62b9459e80df01ab038424580d50b6e2d042fa85f881ef2cc41c08b3281bf12ac67084e081a703d40728b3702ea02a40c18acf01a625bc24b8b3d033e00fc07083a301be122c1df85b10b762cec2f1866d1ba2115437484f707922d0c29583f881eb039459b80eb80020012072c175000234144b786e71679037e24580e11a110356078848b0b6616dc2df85f51b0a026c12140d399762a4a040c0f1010100a6000802904ba2d0c33a8b34818700041e180bf94b2285a05ec42d19be2d0205bcdd90b7619b4137832e814f029c59f40a980862cf2053c42f08522a4c63a8b40814710bc549408d88522ce2044c4291681009e013823480cb000429c40618d2208da028c14d1525012607386f90149004e0a38a92801f0f441e78b430d762d02006c3c304b5001e0008db50295001602c86ed04562f52001c0110279000607580051682000c5728b3d093a0f3c18b80df011200341fa86650cc619a42df85f5000e153c0528001009200fc0098b0512de08ac59982830151001e0078a6700062b9400380c502ea05e40a2400d967a0f0c0068b36801f2cf40028b4100062b9424e83cf062e037c023817d001e2cdc0068b4d014900360038b3d01920efc0304003800a2d0400180c9018a031c34780ff142e2ccc0068a6700a2179c032824d01aa2cc456781a303fa09240bd8107198d019602885c1018a031c064868f142e03ec4b78007167a346c2d08b3700c31ba459d4051818a031c064868f142e03ec1ad896e801b001c0028b41017a2b3c0d18003001a07cc06280c701921a3c50b808901f625bc01f80ff16662cf40028b41079e0c5c263825d04b22cd459882db0491003606280c701921a3c50b808901f625bc01f80ff16662cf40028b41079e0c5c582848b098e09442d9825f04b216fc5a18b310b42141c59d4007800a000c2a5845508ce001c0ba8b3d000a2d041e78003018a046413b816b166a0b840d48b31001a285c07a80f901ee25bc5998ae5096e127419085f50e350036001800702ea0464062816b05c22cc40468277166a098c0028b41035200344b780fb15ca05f40288a66801b2cf40028b41079e0c5c01f879e800f000c18b8007142e003457280fb12de01840328a93014e37440518ace814f0c642f340a381fe2ccc07d896f062e035434d4065822a051a030c0051682068c0b7400d800e285c59e800516820f3c001831701be12740068b35099a2a4c0078b37000a2d0406484330651003e1e18b4d0ded00360028b41033a2cf424e8007142e037c0e380051682067459e849d01120f3c18b80df0bde17dc33e866d08fa0fd42c283bf16862cec2838263001a1a2c0378b38800f2cf40028b41079e000c06f80f501f203dc4b78b3315ca01a400384cd166a0c8412e854f0bde0aac1a84007967a00145a080f715ca127407a80df1526084c2f985b5018500160018317167a037c0308ae50202001459b800f12de09b402285b10b6616dc2f185bf0bea001c56780650dee31640e38a17092e03e45fb8b3308aa0c840ac8b35021202da032c06501d5001e0028b37062e0184007896f04da16c431e800700062cf4062811902da197c0724065800a2cdc18b8061001e25bc13685b10c7a001c5728003167a03140bc80bf159e2cec08c816d08aa1982007c00700c22b9400180c501ea285c007817902fa2b3c53386a900a30154154400f800a2cdc59e80f5142e0f0c07e8b33000e000c0308ae502020c5c37b85bd0b8e178c33684a31686003c2668277124e2a4c2fe8ace801f2cf407a8a17000a2cdc37b85c30bea03f4599800300c22b9408080df19322cd2003c061000e003c025c0f5031d003e0038acf02ea001459b800300c22b940808317167a037c4b7826d008a1b9c2d885b718b2285c2f185f501f2071c599849706422fdc59a8455099a05640848a92800f05d40028b37167a001c4b786e701d5001e0ba8005166e000c0308ae5020215242a28317167a037c06280fd01ea2ccc50b804b07861bdc06a85c30b8a171c2fa86190cda128c5a182bb166a0c8412e81c9051e0fac45483270b490016001806115ca040418b8b3d01be003c4b780fd01ea01645998a170112001c59f8ce1167201bc1e6805100ca0014533818b008e035405185bd02e21a2c59a825f042e2d0a032c06115ca003c4b7805901ea285c0038b3f00a20c5c3c74051800603140ba817902fa2b3c5338d1f083e0502003c00f12de03d450b80fd1666000c0308ae502020c5c59e80df018a127c028817502f202fc5678b3b01aa1aa41e580a705a2)))) (q (q (ReplayFast.packedGroup 6 0x338459c400580522d0400a8b39000a0e0c59b40059682000401480151672001439b896e8053000c5338b4100a225bc02080e900fa16c42da8049002a2ce40108a1700be015c54981990051015e5a080490042285c02f80151672000c533805112de0104074807d0b6216d4014819706a100a6048800f16760f4c037808f0d1600a46b18b3280a300040028049801e2cec00a8b3907a60cfc59b805700921994028837100de023c59e80f10e060c3426082570a222d0c1f480670a51015e59b800f1676005459c83d30006299c24b8b3d01e20ef404d83f512de19942df8627014d01460078b3b002a2ce41e9864b189e199c0248497167a03c41de83f48093003c59d8b3d00631954330845500ce1232016c02d0b6100560018ce107ca0dd41a58031084a0052018cce705b2114200bc4950919003e00b8a17001e2b94010c0030112299a00bc00f15ca012459b800314ce000459e80f1002e03641e483df07c20f8c59c8b4100622d0c1bf819d093a071c0ba81770ec202ac567896f00423764344808102da16c42ff84550cfa143c23e4017814a005c013c08512dd005e59e83cd00922cdc19d806f002e009c236800f15ca03c40018a67009e0e9c48d8dd90d1216c42f1856700a2125c0368acf0116041c0cb8177024e056465c859b178a100c14e84b10cf5014659e8049166e37642db85f5079a01bc013800f15ca03c404b800314ce000401f80dd04ae014456782cb004a02b2028c08b032e05dc1714027801e2b9459e80f100922cdc0018a6700022d041e7819d093a00c40e381cb02ea05dc18f876101562b3c4b780251bb20eec2d884550cfa11f42c18051004e2ce2028cb3d00922cdc0018d4b002a016c0da816901622cd2018c0a500922cdc2f985b51bb225bc5a080078866001a00bc049166e0dfc052400f80922cdc04b8001167a00c44b7806901da37642d8801716720f7c00780dd00fe161c0d78b41159e2cd41e782ab04d6098c2838b42801f025c59e8031002e2ce41ef814d1526012459b896f1bb216d406b8b3d12de03b4034800100c22cd40d28237001e17243098b30802f01441e6801700922cdc018896f1bb216d40768069000210cc5a084a700da01fc56782570116067c2e640138006299c0818105002500c6053800314ce015c00b8d23152600c45a084330149012600b800314ce019450b8bed167200340be817b15ca2b3c6918a93086600c45a04017811a0f840018a67002e2b3c0838049142e2cfc0008099166e02bc056808502ea00944b78ccb02ba0eec2ea80b308aa336a04cc04900ca285a00bcb3f002e2d042318099152610bc2488b388133005c5a0811318e5023600b8b40811305f400640498006299c0248057959e05ec0064049874e01245a08b3f17da2ce400681751b1a028a024cb3b002f2cfc5f6808c801b000c5338017001a2cf40018a67008e012459f8099068602a402b896f091616cc6128129082233cc11a405781322fb40068049167e02640018a67008e2ce405b81290baa178c04483430006299c1658dcd159e115422d86d715ca068402b8b34816f003404c83430822033a054c387014b2fb459c409980922cfc59e80e70006299c0238b3b077e02942e085d902520e7c0018a67008e2cf459f8b3b077e039c05285c70cda0f2c21c83f480932cf4073800314ce011c024896f01322cec6368d84813301244b78437001a2cf4073800314ce011c04c8bed167213840c885b10b66178c6128129016e2b9405f800301ce02645f68b3903220d0c04b84a71b5601b405440b7967a000c533800d06a602dc06a8b41092e01b4200845b159d0126075800d967a2cdc1ca8b3d166e000c533804701862cfc006841100922ce400a844c80931bdc2e08643189e0f0c024833b042a13941af4017820a041c183400d8dee17042ec80e7008e003400b812881871bdc2e085d901ce104c6658017001902a622a80a9159d02fe5a0843300a101261e68048817b11bc5a0404987860dfc02440b78006299c0be849d01a902a60018a6702f6041c2d885b30bc616fc0ac800314ce05ec00081a303422d0459a83e105f61a4407b402b81de3262013c43305fd005600080271086009c1a08497167a000c533896f008203b41ba80d907920e8c386801500020fe43e0852b166600ac5a1403f8006299c0dd81b1036e2a4c5728acf02ee084a013c497167a000c5338b37007e02a40ca80b712de376407685b70bea009c1e78b41094e06dc5728acf02ee071a013cb3d12de37642dd866d092e0e5c35687c107862ccc0138a16816f0364000822e815300fc59b8497167a02a42538b41079e016c4b7844f05b2027202dc001072e3764076809b0b762cec33680971ab6016c1fc40a9966e125c59e8ae5015202dc4b740a997da02a4003c007152502a659b8b3d16760ef407884970006299c0cc832d142e1d840ba82130be2195424740a7810a285a04dcdd918fa09ba02dc52b03862d0a01fcb37167e000c53384130afe0804409400380b6034c01f81110842000a031c399167d016e01f8b3700b6000459e80c300c625bc04d80be80c701540088138808b01140dc403f807e2ce406980a6807f018c00080e5167a03d450b803f017a0d040698b3f0152125c1d0848b0b7619b404d83bf1676025c1ef849101be1bf4070852b1685) (q (ReplayFast.packedGroup 6 0x28642248011017e12ac0ea8bbf00b902fe2b480bf1542086a05fc4450ad2165c0a18c5b0955017612a805c817b2ca41288a3a816f254c22b89aa800f001c01440b387122d8a057c569015207dc16d823317a2302a055c51b005102a62b480110515029e014802519be146a052c7810fad028e15980148137290c0bf40998c9200a2031c55500c50226276802880c70224031406b80d6206204ac3a3005102461c88028811f0e74014408d871200a2045c3950051018e2d385810d86018a044c5510b4e1b0c3118561095e111c16284310c1900862aa85af004102061538246806b00d409a406f8852175a031c9fd0c1a0f7417b829b0c7618842d68323064a285460080ef033a01ba010c063004101f60318c3080ef018c523406f80c61cba036c1b5036e1d6a035c7f109e6206a034c24d04a22c3a02bc0151866015a033c4e90051019631486b480c700441b5406185620052025cc1d00962f8a02dcab9022d015e1578014807700ec55c813880a71d445ee807680a3081c1ba404f8d2215c2024cc1d084901165f18059084900fe1398228807309546dc4031887e00a2017c36f005100b63ed87d9005713cc014c7f5002200543d28205144e1f12010c5a70d8618e435b862505ee290419282890041009e1a282be80430a6c4fe860d144e30041ee819d0e5d000e24083a90005001e003883b107d001e27484ed1081000e6998a4d0902000c2cb85990a8636bc0d5805d000612042cb854308ca356c3ad8011004203ec167813a8007009c00180c701f600a4323870b03e2019a001c1af004229342408003005e09fc1f1802d0625000e0d782ed004e00ac13d830f0902008450c8011059e08dc2408a190022008416786350a8636bc0a784651ab608c400182031066001c0fd80cc8057120431a85431b5e0084526802b01b9009e0108a4d01fe009c6c981af0d2200c431a8d3503b500c60d7802109020f8c016c45d03b5009e07f84810b2e16642a1827308ca0f8c013402b81b613ec0b381c080530044010855a804f29342408587005e32946d74021949a12040108d3303a21af40ec80dd0a4a1662010cd3301b2120404a81d7076e19e200ec011002b1eec3d984f30f6d004e16b836f03d1003e65a8ad502bd003604282a0801700e4012820a800f13ac0fa40059ac2266a001c007098a1bfa000cb3d001e2cec0008b37000e25bc1cb8dd9013616c42d984970c7a00c405e8660800300041a0837514e62f740028ae50026053400083e51682001c4b78b3d01da2d0c1e484c10006299c020800f1676023c54981a7001a002c599825f188100360d3800712de03b45a18069001e2cec047800314ce2cc415e82650b6a1b342e58c970d0619546d8851508f60fbc1d8400b80020f945a08a93034e001c4b780ed1686036406d8069000a2b940078b3b011e002c2d885b50bc60ce459a832b05220c4c34b8ace8017001c4b780ed0006299c0208cb0800f2cf40028ae5001e31bc0428b3708c20e543f64001800a2b940a68b39000a2b940008a93000e10cc2178b41167e32bc0ba8085001a285a003c96f000e2ce439b800314ce01040078b3b16720cfc1e98b3d01da00b403e4007967a003c59d83bf077a285c0328b36800b008450b800500d2009a002c005167a1274078800f16760f540ce808f000e30c40ba8021142e002c59b80011515001e0058b37003a001c25e8b4304be0052003c021142e2ce4003808509c1001e2da8b3d01e2000c5338007192e25ba00ec021142e002c59b805f000a2cf424e80f1033a00042f98049038d00565998021142e002c1848b368017008450b8005167a12740078b3b07aa06741de809b12de0e5407883f50cd217d40e381750ec1001e0038005801e2cec00283cb167900160028b3f00162d0400a8057166d00560028b3f0732002e0158b4300522cd40cd8005167e2d040078b3b011e000c5338001001625bc02080e9037201442db82630bea007401f849f1679002e0018a67168200ac5a1800100522cd4029800b008a098c00e81b7159e05dc08381bb1526066c0028b3f167a059421780148017001459f8b41001e2cec0018a6700d6002c0378a9316722cf46708b3708260ef4027405381c6029a022c029166a001459f80010042285c0298045009305d405540458336003c59d808f0d1617bc2ef8b3c805700a459a819b1682003c59d808f0006299c286826b008a2cdc0248a17008e038c0be805b00a2338459c806f067e103469782250bde00ac599405180d2014202dc045166e001459f8b4100af33841c68b3880a31a7c0dc4049808a2cdc0148b3504d6001459f8b4119c22ce40378b3d0336003c59d808f000203c424f8c3102ea2a2a022c005167e000c53383530826011402484270e81013e0078b3b067a000c533804f06ba18fc322863d0bb60eb4094845502ea05dc4fa8ace809300140314045800a2cfc1cc8005167e00a459a804501e22cf2022c00f1676023c0cd826b008a25bc19e800314ce104c02785cd0c860d741e080a6808b01a41cd80e90d3e0112014c005167e2cf40008b410042285c0488675168600a4078849f00922ce40078b3b067e14ac6b88c4f0cce1322024c001012219d45a181bd001e2cec1f280dd04ae09c459980f30a5e19ac0688683166e048428a4029967e0e4c1c38015966e) (ReplayFast.packedGroup 6 0x2814108415b800236ca0acc0011b71053600081b2829700045f7414980021c220a3c001155505160008ac28287000455c4141950a084209fc001159904ee50c8210826b239410841318eb60842097c3ab042104a62bb8210824f15d410841238ad60842090c0010629046e00088b4823300040ef410d80021f92084c0010fd103de00087e281db00043f340eb80021f0a072c5790421034e00087a28197000442340bd800222da05bccbd042102be00084f88107000404140738002042201cc0011a2d000e0018b8d007203ac5c14039807201cc04e899480e700e40018b8d01da2f745bd4039842215f4001c07316f600e4001407386c200e60008211015e29ec224806500e62e0c06580bd013202dc0428039146e2bbc0be8193005e1e5a065c21100ca01cc5c18449088a032c4218509171e00bc08940b7821e03da057c211015e02dc16c8072816f084400889fb05b20de4057407384222fb42248ce70e1601cc5c740af9706004406580e900aa2dec20f82c3027a0434025408199c20392011c001004501fe5ee830a8093180410840378022005440887c7000200843f0402599a62fb41ba802506962f9401b80ae8013002407482b68017111410840018422002c6af80010899002e10882cd00160214024406585b20842024c21100920b6408b401b803620ac0338830803700ac104400b8422357c00d80150aaa002c4f682f501022fd40328c19008601fc108804918de002c17a81dd13da15e41eb854506563244172807d005a043c0a88ae2810308446af801b002a1554005804913da2f7420f82f5086e020460c82108103010c03f8081005e044c418882102462012040ca7f147e05f457e407f8f2e1e643ce875d0f25012610882cd00920cdc1088c170a860a540698211182e150c2128211059a27b4005801b0582073409740498422305c2a182cd13da002c17a8bf506f6012404c403797da0dd403a80370101003e087800e80170844166800a80f70254045808d135101d603a807f016e023c03d8958816f2ebc22b8ade80ff025404580b680eb003c04a808b1361002e10881190af2150c212813305b211140058331066e1b846b1818f18be01d404c400b842204642bc8543084a11146af82f5183a002a007cbb3011e2702005c07f056a02645f681830016003a08cc211059a084416c83031086045e5ee8098822b1e8410287ca81e32f740788b6c82272084088c473106903c60788b70821f11ec23788268213060c0ef41078afe0842072cbed01f103862b1858b08da11ec03e40278602009c236847b029e01f2051c551141202fc051407f817e060c0e9807d01c2039403f40f7856a2e3a072c0d70d7d00d62aa803481bf046c07240d589a2163c15a400f883a060c00780ae8017002c078828c819702440468994815b15242a284db07ce055a035c0dd00d502060d58dc880f726ec22b89c080e32c0457f8457158900fe143863b0c2214f412940318062128201ec0dd017e07fc06e803d01020ccc563403d81aa037c07040239572037405f80e1010207fc06f86ae801f041c5c5400d81ba038a002c10d1b9100060008210800701c40d6400185ea000c4f682cd002201ec24b80ad02ea075c2cf800d0c9a351c18180cb001e32740a483610c12058c62f8075079204c4110800114ee2bac4c78a9b17022d7c57c81990e5200fa000c011021204fc6c08af9004600f4134800101ee26040028967125a093c34c40f781ee2bb44db8a9c821324dc07b8a78815b0bd44f682cd002201ec053c13d0113022453b8bdd14f2023453d4089811629ea03dc0a70022042403d89ed03d2022428040a783ae12ac08f82111a160b341818085015a14e4053410b82162bf404889608217023404a895e82130bd41084107971e115c56c4069848202440344105934e02445d041038d8e00ac26e4101817e108a07fc44f05d215e207ec1b109a103e605f80ae80530e1c01440f7870a00a207ac38b005103ce1c7802881e30e5c01440ed873600a2075c38d005103a61c1802881cf0e8401440e588aa103a035c46700d5038e234806a81c311ac03540df877201aa06ec16700d50356205806a8073000c01c40cd8006078a034c0cd00d228741258a2880d301a410740d39a0a1092037c06f0986034a037c06f156210b45de40d3898a0a8a029c0530051034668284250899033e0fc8134819b2c3c507824d163d029605280148187000c108407b80f6099a05fc40500d502f66a5806a81670a4c2a640af88ca01aa03ec75900d5019660c8ca880bb0d54014403f84ca01f201ac5a70b0208f431c862f05a9009e03282f280172dfc5bc845715ad000e0148027006a146c0018035007e339c2428cdf00222fb400580af0cb100fe0018035004e00a428d8ce7088a088c69840358006121424380a1006a00fc4344035806a11140018ce7044e34c201ac445045a02140138029006a01741d5844900520b1c3d383551019017602e8029004e0214222822d006a2ea4059836f0da62152059c4f30f5901760148027010a11141168035072a02cc29886d310ae13a442c4035806a0e540598389017900d601a838316ca2cac1288a3c806b28fc5b382511659009e1d5844906c1000e2b4859707561124001805d09560c146378027154200d2013c4710466009c0bf405d8756))) (q (ReplayFast.packedGroup 6 0x50c00480070166107c27786a0801b008c0054009800e002c0068009001e006411d814906f602ac20f801d00d603740a3401d803208ec02d800702920174004800d003a013c067809b0465007600c823b001200340a4837b01fa005e08780168033001c00c400f800e003c00cc0250845003e11d8118801303ec0038c1d0089001e00585430a9605040ae8129083a001c0068119017605140b081590155001e00380bf0a86057400c82b50282010c00740078a8604a420e8085032600242a18003097e001a004c01d01b2150c0948141003202fc0ae854b03ee021420e801107fa00540048555029e043c5eb401d8a8604a4042841d032616ac00c854b027e002a00cc543025210740a08547004e0074042800309be00a40c985ab003100a62a38543004e007400184df028204a4042841d0a96002c188806d0031009e2a1854b02da011c0fb401d828202aa005c00b00361b4c0058047015100660048006802702fc5f6801301f1005e01e8bb7012a26e2009c3e517da005a005c121003a125c005800d00320524653837b004e11cc00940278016007424b8149194e0064006812106f6004c088802f05a62e72009c105174231bc0748b9a8017009c00e849700160ad428480bf0026210c0684013804e0174005801d092e004c23680110156042c20f8019002a155401486d502b500a628485390325004e008827519bd002e013805d0242002c2a3854b0836101c00c801300062a0405d802a8017002c00c8011004e017400e8121005200ac02c8346805300a4085400b804e0174008801d092e04845f680f90516032400c80331086002c0878ba48017125c087800a806703440094029805212740824029973a02444d14027803a125c09485430246108c03f8cb500a6000c68280c701921424294806e803b006400e8027047600940244027803a048401480110106009c00a4029801a00cc026807f047200a42848842809b003421080bf02920ad40818238803b007403d87d7024210441568c3300f2009c032806700d205440a98155104e11ec0708ba715ee2e94361861d00ae01840268b590bbd01a656d8add1aca11ec215842d0c5a301c446406780f6053c039811f00d1019603d807d0202053c08f8072804f30cc2aa87d7024210dc413856301ee009c03285630806043c34a8ba50b16023429a86c480cb209c15687d700fa053c03284e31aca18b431786250d9216242c583dd00ce067403b829f0f9101ee11d84ac80f303dc3eb8c3308da0ab420888270ac6009c2c586c30d92187431d82a500ae0184192804d01de22fc55f87c880e7126c052403f853200fa033c0670a1e20aa034c4230a8604a2001c227000501760938002804b003460e8052801b048c006811902ba0d840018123016e003408c8169094e0094055822719c900ae015808b01d22e72015cb97011a2e52009c0130116023c4d14013972e02544ce400d800602dc091802b094e01a400981d5039e057425981c300ba01cc26c822704322fb4346850b001a0dcc03a80df0b45004e04980970142004a039c4b30022048c0e1805d09b20f1413a821c80d300ac091815d06c100f60468091138100e601b80aa805702dc0a4844d005603340958079018200f2015c003016e1134259814902ea0044091802b0516136465b82270156106c6e28180805706fc05b843702ea0524226802b02ce12cc091814d007a00e40a780730356061404f81590136168c2128cd309b2143405c80690f5d00e605b844d0292329c01c84b305ca0b9c2a584ff03fe04d45f280368057209c03d80bd010e0bdc0158888810f00ac08d407b802200542aa8c0f0196028c08d407982e213441d44065802a02c40fd87d680bb048c25981ec808f149c1f2813a8083030c06a8130806f2fb4669801380ea038a001c003188e039409180d7002602bc1eb40139b6e000a005c095134d000e00880150016000c01b87cb021a207c2398012806f004400a800b0b060194001813700ce03b408980128017002c01b8067105d00de00580651069004e14d82f7165e1cd4106827c800703fc03d80c3000602741bd816f01e22632001c10704760044001808701861ccc03d8497008e017400a801313222dbc020814b02ee2bb44db8125006d01760438003020e08ec00880131539011e083823b0022000c043807b0026000c083823b0186125c54e808500f22dbc519814b008e05dc0738aed02fa06643c8805d03d5021e00881070476000c053407b8022041c11d8003027a030c04487330f160bdc0b58014800703d407980ff01ea000c36e8098800703d400181d501fe01ec1bd808701b605945ea40f5820e03fc04e80850476004415081d50006022c07a40ff820e08ec07f40f580f2023407340f3820e08ec07f8116817b02f417b888a81cf2ddc42189908073052c01c406f824201ba014c0f301ea039c014899e81e7268c5ce80f3174503d64d280f5173d01be11c815f00de1a1a081c37d06ee101c21040018002040a054c0a9042101b6036821082ef000467d417580021dd201dc0010075016e000805a813f0844000809e819b084400080cc82e70004122417184aa0842095c001025505be00081ee81630004058416d8e1608420b5c0010dd505a600084fa82cf00045f0416580020a5a0afc0010abd0066000801882bb) (q (ReplayFast.packedGroup 4 0x1adc2c08c05022a00fa004c7ab0f5e018c3d04007802a08f408a8021006a1eba002c0030022005441c87cf1056018c0844003800204bc061844c80030044005800101b2014400140018036048c0038005084a000c005808119c22fb40ae80091b8a3724006800100e1003600d812302ba010a001c007000a10940048dc5003e000c006810a8007006c091800700b21a8400d800302ad0036005801b0246057400040058016006c09181290022107c0068a0300aa02ac0068011001602d45f6837519be03e406c8004801b006c091800d09663112006c01b024604a4008800b083e04e402a800d00a202aa006c00b002204e402a801b0022002c0918129016a107c0ae80ab17da011c66f80750025002e004800b031a04b400e400b8036048c0ae800b003203640a1800d0012001c0b1800f015a0b74001804101aa0074212819300be1a8c1b98016803b006c09181290022002c0078019015a000c153815d0266107c01d83730155006600d812302ba00340058019003a058c0b0800f05ba010200ec01b0246057400681290012063408e804b083e02ac01b84d1018a08fa00cc01b02460574006812900120ad400c818d023a012c20f80388033002c0a78163001e0b7400d812302ba003415a810f00862e940188172801f006c091812902ba) (ReplayFast.packedGroup 1 0x80110f6a0054001810d01a616041028d5301d5000e0008005000600443da8015000e00b4004800b105e295c3e8400b8042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21426 : (runProg 6 (evenMask 217) (s21426,get4 s21426 0) p21426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s21426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4852 u12 12) u76 76) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,(R Z6936 u28 28),Z859,Z859⟩,(R u57 Z2089 57),Z3506⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5452 u91 91) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1182,Z7173,Z1182,Z1182⟩,Z2430,Z3754⟩,⟨⟨(R Z386 u104 104),Z5830,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1577,(R Z7480 u104 104),Z1577,Z1577⟩,(R u118 (R u117 Z2751 117) 118),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6819 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1820,(R Z7747 u28 28),Z1820,Z1820⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4708⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4884 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),Z6978,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2183 u110 110) u122 122),Z3570⟩,⟨⟨Z267,Z5571,Z267,Z267⟩,⟨(R u121 Z1268 121),(R Z7254 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2475 u46 46) u64 64),Z3830⟩,⟨⟨Z447,Z6714,Z447,Z447⟩,⟨Z1614,(R Z7517 u104 104),Z1614,Z1614⟩,(R u117 Z2864 117),(R Z4271 u102 102)⟩,⟨⟨(R u7 Z719 7),Z6850,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,Z7779,Z1836,Z1836⟩,Z3322,(R (R (R (R Z4769 u12 12) u76 76) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5044 u114 114) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z7037,Z1044,Z1044⟩,(R u43 Z2248 43),Z3633⟩,⟨⟨(R u71 Z318 71),(R (R Z5655 u100 100) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z7299,Z1358,Z1358⟩,Z2613,Z3881⟩,⟨⟨Z491,Z6751,Z491,Z491⟩,⟨(R u65 Z1689 65),(R Z7594 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2955 121),(R Z4473 u100 100)⟩,⟨⟨Z768,(R Z6875 u104 104),Z768,Z768⟩,⟨Z1931,(R Z7843 u104 104),Z1931,Z1931⟩,Z3375,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5409 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z7084,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2334,Z3677⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1490,(R Z7378 u104 104),Z1490,Z1490⟩,(R Z2664 u116 116),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z628,(R Z6788 u104 104),Z628,Z628⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z7693 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,(R u57 Z3029 57),Z4588⟩,⟨⟨Z808,Z6898,Z808,Z808⟩,(R u71 Z2018 71),Z3428,(R (R Z4828 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4858 u12 12) u76 76) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z6947,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 Z2119 121),Z3527⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5488 u91 91) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,Z7179,Z1202,Z1202⟩,Z2441,Z3762⟩,⟨⟨(R u1 Z398 1),Z5846,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1583,(R Z7502 u28 28),Z1583,Z1583⟩,(R u117 Z2764 117),Z4060⟩,⟨⟨Z689,Z6826,Z689,Z689⟩,⟨(R u52 Z1824 52),(R Z7753 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1007 84),Z6985,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u43 Z2194 43),Z3589⟩,⟨⟨Z271,(R Z5576 u114 114),Z271,Z271⟩,⟨(R u121 Z1280 121),Z7265,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3859⟩,⟨⟨(R Z462 u12 12),Z6719,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1638,Z7539,Z1638,Z1638⟩,(R Z2876 u120 120),(R (R Z4328 u91 91) u102 102)⟩,⟨⟨(R u7 Z725 7),Z6856,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1873,(R Z7798 u104 104),Z1873,Z1873⟩,Z3333,(R (R (R Z4774 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5251 u86 86) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),Z7054,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2280,Z3642⟩,⟨⟨(R u71 Z322 71),(R (R Z5666 u100 100) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1433,Z7309,Z1433,Z1433⟩,Z2632,Z3886⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6758,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z7615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2962 121),(R Z4516 u102 102)⟩,⟨⟨Z782,Z6886,Z782,Z782⟩,Z1977,Z3382,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5424 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z7107,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2345 u110 110) u125 125),Z3692⟩,⟨⟨(R u7 Z339 7),(R Z5701 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7444 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u52 Z2669 52),(R (R (R Z4008 u12 12) u76 76) u102 102)⟩,⟨⟨Z641,Z6799,Z641,Z641⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7723 u104 104),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u121 Z3045 121),Z4644⟩,⟨⟨(R u1 Z814 1),Z6905,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3446,(R (R (R Z4835 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z6955,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2136,Z3534⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5498 u91 91) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u20 20),Z7204,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2450 u107 107),Z3799⟩,⟨⟨(R u65 Z422 65),(R (R Z5860 u114 114) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1595,Z7506,Z1595,Z1595⟩,Z2832,Z4116⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6841 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u52 Z1828 52),(R Z7763 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3257,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6993 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u43 Z2202 43),Z3606⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5596 u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7277,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z2522 57),Z3873⟩,⟨⟨Z483,Z6724,Z483,Z483⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7568 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u52 Z2897 52),(R Z4350 u91 91)⟩,⟨⟨(R u71 Z740 71),Z6860,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1895 u53 53),(R Z7808 u104 104),(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z3351,(R (R (R Z4784 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5274 u86 86) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z7059,Z1088,Z1088⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3651⟩,⟨⟨(R u71 Z327 71),(R Z5671 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,Z7332,Z1447,Z1447⟩,Z2656,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z609,(R Z6769 u28 28),Z609,Z609⟩,⟨Z1706,Z7635,Z1706,Z1706⟩,(R u62 (R u57 Z2970 57) 62),(R Z4548 u102 102)⟩,⟨⟨Z794,Z6890,Z794,Z794⟩,(R u7 Z1987 7),Z3388,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5436 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z7117,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2404,Z3713⟩,⟨⟨(R u7 Z343 7),(R Z5777 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1555,(R Z7449 u28 28),Z1555,Z1555⟩,(R u52 Z2677 52),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z650,Z6809,Z650,Z650⟩,⟨Z1788,(R (R Z7736 u28 28) u104 104),Z1788,Z1788⟩,Z3071,Z4666⟩,⟨⟨(R u65 Z843 65),Z6920,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2044,Z3470,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z950 84),Z6971,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2162 u46 46),Z3550⟩,⟨⟨Z247,(R Z5515 u114 114),Z247,Z247⟩,⟨Z1235,(R Z7248 u28 28),Z1235,Z1235⟩,Z2459,Z3823⟩,⟨⟨(R u65 Z430 65),Z6245,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1603,Z7511,Z1603,Z1603⟩,Z2850,(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z6845 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1832 52),Z7772,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7001,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u43 Z2243 43),Z3615⟩,⟨⟨(R u7 Z314 7),Z5637,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7294,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 (R u117 Z2550 117) 121),Z3877⟩,⟨⟨(R Z487 u76 76),Z6741,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,(R Z7590 u28 28),Z1659,Z1659⟩,(R u57 Z2945 57),Z4404⟩,⟨⟨(R u71 Z748 71),Z6866,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1914 117),(R Z7826 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3357,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5304 u86 86) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z7073,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2316 u46 46) u61 61),Z3666⟩,⟨⟨(R u71 Z331 71),(R (R Z5687 u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7357 u28 28) u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2660 u116 116),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z621,(R Z6774 u104 104),Z621,Z621⟩,⟨Z1726,Z7639,Z1726,Z1726⟩,(R u57 Z3019 57),Z4564⟩,⟨⟨Z804,Z6894,Z804,Z804⟩,(R u7 Z1995 7),Z3415,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5441 u91 91),Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z7130 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2412 43),Z3735⟩,⟨⟨(R u71 Z363 71),(R Z5817 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1563,Z7461,Z1563,Z1563⟩,(R u52 (R Z2689 u20 20) 52),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨Z654,Z6814,Z654,Z654⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7742 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u65 Z851 65),Z6924,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2055,Z3498,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z6937,Z864,Z864⟩,(R u57 (R u43 Z2095 43) 57),Z3517⟩,⟨⟨(R u84 Z179 84),(R (R Z5453 u91 91) u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1184,Z7175,Z1184,Z1184⟩,Z2431,Z3756⟩,⟨⟨Z387,Z5831,Z387,Z387⟩,⟨Z1578,Z7489,Z1578,Z1578⟩,(R u118 (R u117 Z2755 117) 118),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z679,Z6821,Z679,Z679⟩,⟨(R u52 Z1821 52),(R (R Z7749 u28 28) u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3211,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z6979,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z2185 u110 110) u122 122),Z3574⟩,⟨⟨Z268,(R Z5572 u114 114),Z268,Z268⟩,⟨(R u121 Z1270 121),Z7258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2477 u46 46) u64 64),Z3833⟩,⟨⟨Z458,Z6715,Z458,Z458⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7518,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2865 117),(R Z4291 u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z6851 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1837 52),(R Z7787 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3323,(R (R (R Z4771 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5048 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),Z7038,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u43 Z2250 43),Z3635⟩,⟨⟨(R u71 Z319 71),(R (R Z5661 u100 100) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z7300,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u52 Z2619 52),Z3882⟩,⟨⟨(R Z492 u76 76),Z6752,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1692 65),(R Z7596 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2956 121),(R Z4475 u100 100)⟩,⟨⟨Z774,Z6878,Z774,Z774⟩,⟨Z1937,(R Z7845 u104 104),Z1937,Z1937⟩,Z3376,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5410,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z7087,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2336,Z3689⟩,⟨⟨(R u7 Z336 7),(R (R Z5696 u100 100) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7389 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2665,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z631,Z6794,Z631,Z631⟩,⟨(R (R Z1760 u100 100) u102 102),Z7705,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u57 (R u43 Z3030 43) 57),Z4623⟩,⟨⟨(R Z809 u76 76),Z6900,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2019 71),Z3441,(R (R Z4831 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4861 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z6949 u28 28),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u121 Z2126 121),Z3530⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5491 u91 91) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u20 20),Z7185,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2443,Z3763⟩,⟨⟨(R u65 Z415 65),(R Z5851 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1588,Z7503,Z1588,Z1588⟩,(R (R u117 Z2771 117) u125 125),(R Z4064 u91 91)⟩,⟨⟨(R Z700 u110 110),Z6832,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1825,(R (R Z7754 u28 28) u104 104),Z1825,Z1825⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4891 u12 12) u76 76) u114 114) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1008 84),Z6988,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u43 Z2195 43),Z3591⟩,⟨⟨(R Z294 u86 86),(R Z5578 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1282 u91 91),(R Z7267 u104 104),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3861⟩,⟨⟨Z472,Z6720,Z472,Z472⟩,⟨Z1640,(R Z7541 u104 104),Z1640,Z1640⟩,(R u52 Z2884 52),(R Z4332 u91 91)⟩,⟨⟨(R u71 Z733 71),Z6857,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1876,Z7799,Z1876,Z1876⟩,Z3335,(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5256 u86 86) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z7055,Z1077,Z1077⟩,(R (R Z2289 u100 100) u107 107),Z3644⟩,⟨⟨(R u71 Z324 71),(R Z5667 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1435 84),(R Z7310 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2651,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z6760,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1700 65),Z7627,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2963 121),(R Z4528 u102 102)⟩,⟨⟨(R Z783 u12 12),Z6887,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1981 7),Z3384,(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5425 u91 91) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z7109,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2346 u110 110) u125 125),Z3694⟩,⟨⟨(R u7 Z340 7),(R (R Z5705 u100 100) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1499 u125 125),(R Z7445 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u52 Z2671 52),(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z646,Z6803,Z646,Z646⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z7729,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R u121 Z3046 121),Z4648⟩,⟨⟨(R u1 Z817 1),Z6906,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2038,Z3449,(R (R Z4837 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4866 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z6956,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2151,Z3545⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5502 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1213 84),(R Z7217 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2452 u107 107),Z3800⟩,⟨⟨(R u65 Z424 65),(R Z5862 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u91 91),(R Z7507 u104 104),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2834,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6842 u28 28),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1829,(R Z7767 u28 28),Z1829,Z1829⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4896 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6994 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u43 Z2207 43),Z3611⟩,⟨⟨(R u7 Z304 7),(R Z5597 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7287,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u121 (R u117 Z2544 117) 121),Z3874⟩,⟨⟨Z484,Z6728,Z484,Z484⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7578 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2902 u54 54) u64 64),(R Z4352 u91 91)⟩,⟨⟨(R u71 Z742 71),Z6863,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1897 u53 53),(R Z7809 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3352,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5276 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7060,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2294 u76 76) u100 100),Z3661⟩,⟨⟨(R u71 Z328 71),(R (R Z5681 u100 100) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z7334,Z1461,Z1461⟩,Z2657,(R (R (R Z3984 u12 12) u76 76) u86 86)⟩,⟨⟨Z615,Z6771,Z615,Z615⟩,⟨Z1712,Z7636,Z1712,Z1712⟩,(R u62 (R u57 Z2971 57) 62),Z4560⟩,⟨⟨Z798,(R Z6891 u28 28),Z798,Z798⟩,(R u7 Z1990 7),Z3390,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5437 u91 91) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z7119,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2407 43),Z3719⟩,⟨⟨(R u7 Z344 7),Z5781,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1557,(R Z7456 u104 104),Z1557,Z1557⟩,(R u52 Z2678 52),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z651,Z6811,Z651,Z651⟩,⟨Z1803,(R Z7737 u28 28),Z1803,Z1803⟩,(R (R Z3094 u28 28) u64 64),Z4668⟩,⟨⟨(R u65 Z845 65),Z6921,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2047,Z3471,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z6973,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2164,Z3563⟩,⟨⟨Z261,Z5516,Z261,Z261⟩,⟨(R u57 Z1239 57),(R Z7249 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2461,Z3824⟩,⟨⟨(R u65 Z431 65),(R Z6409 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u91 91),Z7513,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R Z2851 u53 53),(R Z4248 u86 86)⟩,⟨⟨(R u7 Z713 7),(R Z6847 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1833,Z7773,Z1833,Z1833⟩,Z3317,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4997 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z7009,Z1023,Z1023⟩,(R u43 Z2244 43),Z3619⟩,⟨⟨(R u7 Z315 7),(R Z5641 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7295,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u121 (R u117 Z2551 117) 121),Z3878⟩,⟨⟨(R Z488 u76 76),(R Z6743 u104 104),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R Z7591 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2946 57),Z4416⟩,⟨⟨(R u71 Z749 71),(R Z6869 u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1919 u102 102),Z7827,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3359,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5340 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z7074,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2318 u46 46) u61 61),Z3668⟩,⟨⟨(R u71 Z332 71),(R Z5688 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,Z7366,Z1484,Z1484⟩,(R Z2661 u116 116),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨Z623,Z6776,Z623,Z623⟩,⟨Z1729,Z7640,Z1729,Z1729⟩,(R u57 Z3020 57),(R Z4567 u114 114)⟩,⟨⟨(R Z805 u76 76),Z6895,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1996 7),Z3417,(R (R (R Z4823 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5443 u91 91) u100 100) u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z7132 u28 28) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2413 43),Z3737⟩,⟨⟨(R u71 Z365 71),Z5818,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1564,(R Z7463 u104 104),Z1564,Z1564⟩,(R u52 (R Z2691 u20 20) 52),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z657,Z6815,Z657,Z657⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7743 u28 28) u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R Z3120 u122 122) u128 128),(R Z4687 u114 114)⟩,⟨⟨(R u65 Z853 65),Z6925,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2056,Z3500,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4854 u12 12) u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z6938,Z882,Z882⟩,(R u121 Z2115 121),Z3519⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5459 u91 91) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1191,Z7176,Z1191,Z1191⟩,Z2435,Z3758⟩,⟨⟨(R u1 Z389 1),(R Z5836 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1581,(R Z7491 u28 28),Z1581,Z1581⟩,(R u117 Z2757 117),(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z680,Z6822,Z680,Z680⟩,⟨Z1822,(R Z7750 u28 28),Z1822,Z1822⟩,Z3231,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4887 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z6981,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2187 u110 110) u122 122),Z3575⟩,⟨⟨Z269,(R (R Z5574 u114 114) u120 120),Z269,Z269⟩,⟨(R u121 Z1271 121),Z7261,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2479 u64 64),Z3837⟩,⟨⟨Z459,Z6717,Z459,Z459⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2866 117),(R Z4303 u120 120)⟩,⟨⟨(R u7 Z722 7),Z6852,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1838 52),(R Z7788 u104 104),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3326,(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5235 u86 86) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1064 117),Z7041,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2254,Z3637⟩,⟨⟨(R u71 Z320 71),(R (R Z5662 u100 100) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z7302 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u52 Z2620 52),Z3883⟩,⟨⟨(R Z514 u12 12),Z6755,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1694 65),(R Z7613 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2957 121),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R Z779 u12 12),Z6884,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1948 u46 46) u54 54),Z3378,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5415 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z7095,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2342 u110 110) u125 125),Z3690⟩,⟨⟨(R u7 Z337 7),(R (R Z5699 u100 100) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7413 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u52 Z2667 52),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨Z632,Z6795,Z632,Z632⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z7707 u104 104),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u57 Z3031 57),Z4624⟩,⟨⟨(R Z810 u76 76),Z6901,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u71 Z2021 71),Z3443,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,Z6950,Z917,Z917⟩,(R u121 Z2128 121),Z3531⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5493 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u20 20),Z7189,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2448 u107 107),Z3778⟩,⟨⟨(R u65 Z418 65),(R (R Z5854 u114 114) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1589,Z7504,Z1589,Z1589⟩,Z2825,Z4084⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6839 u28 28),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u52 Z1826 52),(R (R Z7759 u28 28) u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3254,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),Z6989,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u43 Z2196 43),Z3593⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5580,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1288,(R Z7273 u104 104),Z1288,Z1288⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3866⟩,⟨⟨Z473,(R Z6721 u28 28),Z473,Z473⟩,⟨Z1649,(R Z7547 u104 104),Z1649,Z1649⟩,(R u52 Z2885 52),(R Z4340 u91 91)⟩,⟨⟨(R u71 Z736 71),(R Z6858 u104 104),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,Z7800,Z1893,Z1893⟩,Z3339,(R (R (R (R Z4781 u12 12) u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5258 u86 86) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z7056,Z1079,Z1079⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3645⟩,⟨⟨(R u71 Z325 71),(R (R Z5669 u100 100) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1438 84),Z7320,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2652,(R Z3914 u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z6761,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1701 65),Z7631,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z787,Z6888,Z787,Z787⟩,(R u7 Z1984 7),Z3385,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5426 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z7110,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3696⟩,⟨⟨(R u7 Z341 7),(R Z5707 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z7446 u28 28),Z1553,Z1553⟩,(R u52 Z2672 52),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z647,Z6806,Z647,Z647⟩,⟨Z1765,(R Z7733 u28 28),Z1765,Z1765⟩,(R u121 Z3055 121),(R Z4651 u114 114)⟩,⟨⟨(R u1 Z823 1),Z6918,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2041,Z3458,(R (R (R (R Z4838 u12 12) u76 76) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4867 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z6959,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2157 u46 46),Z3546⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5509 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),Z7220,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2453 u107 107),Z3818⟩,⟨⟨(R u65 Z427 65),(R Z5866 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1601 u91 91),Z7508,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R Z2848 u53 53),(R Z4227 u86 86)⟩,⟨⟨Z705,(R (R Z6843 u28 28) u104 104),Z705,Z705⟩,⟨(R u52 Z1830 52),Z7769,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4897 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6995 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u43 Z2210 43),Z3613⟩,⟨⟨(R u7 Z305 7),(R Z5632 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,Z7289,Z1322,Z1322⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z485,Z6731,Z485,Z485⟩,⟨(R Z1657 u128 128),(R Z7588 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2939 57),(R Z4368 u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z6864 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u117 Z1909 117),(R Z7823 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3353,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5298 u86 86) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7061,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2295,Z3663⟩,⟨⟨(R u71 Z329 71),(R Z5682 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7343 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2658,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z618,Z6772,Z618,Z618⟩,⟨Z1723,Z7637,Z1723,Z1723⟩,(R u62 (R u57 Z2972 57) 62),Z4562⟩,⟨⟨Z799,Z6892,Z799,Z799⟩,(R u7 Z1992 7),Z3412,(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5438 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z7120,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2408 43),Z3722⟩,⟨⟨(R u71 Z361 71),(R Z5786 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1558,Z7457,Z1558,Z1558⟩,(R u52 Z2680 52),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z652,Z6812,Z652,Z652⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7738 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3107,Z4672⟩,⟨⟨(R u65 Z847 65),(R Z6922 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2052,Z3472,(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4882 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),Z6975,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2166,Z3564⟩,⟨⟨Z263,(R (R Z5521 u100 100) u102 102),Z263,Z263⟩,⟨(R u57 Z1242 57),(R Z7250 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2463,Z3825⟩,⟨⟨Z436,Z6589,Z436,Z436⟩,⟨(R Z1605 u91 91),Z7514,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u117 Z2862 117),(R Z4256 u91 91)⟩,⟨⟨(R u7 Z714 7),Z6848,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1834 52),(R Z7777 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3318,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5000 u100 100),Z35,Z35⟩,⟨Z1025,(R Z7011 u104 104),Z1025,Z1025⟩,(R u43 Z2245 43),Z3620⟩,⟨⟨(R u7 Z316 7),(R Z5642 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7296,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u52 Z2576 52),Z3879⟩,⟨⟨(R Z489 u76 76),Z6745,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z7592 u28 28) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R Z4423 u100 100)⟩,⟨⟨(R u71 Z751 71),Z6871,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,Z7829,Z1925,Z1925⟩,Z3372,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5403 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z7075,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2320 u46 46) u61 61),Z3670⟩,⟨⟨(R u71 Z333 71),(R Z5691 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1485,Z7367,Z1485,Z1485⟩,(R Z2662 u116 116),(R (R Z3994 u12 12) u76 76)⟩,⟨⟨Z625,Z6780,Z625,Z625⟩,⟨Z1734,Z7642,Z1734,Z1734⟩,(R u57 (R u43 Z3021 43) 57),Z4583⟩,⟨⟨(R Z806 u76 76),(R Z6896 u104 104),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1997 7),Z3422,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5444 u91 91) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R Z7134 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2425,Z3750⟩,⟨⟨(R u71 Z366 71),(R Z5820 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1566,(R Z7469 u104 104),Z1566,Z1566⟩,(R u118 (R u117 Z2748 117) 118),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z663,Z6817,Z663,Z663⟩,⟨(R Z1817 u107 107),(R Z7744 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3121 u116 116) u122 122),(R Z4688 u114 114)⟩,⟨⟨(R u65 Z854 65),Z6926,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2083,Z3501,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4856 u12 12) u76 76) u102 102) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z6939,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u121 Z2117 121),Z3524⟩,⟨⟨Z194,(R Z5468 u91 91),Z194,Z194⟩,⟨Z1197,(R Z7178 u28 28),Z1197,Z1197⟩,Z2437,Z3759⟩,⟨⟨(R u1 Z392 1),(R Z5842 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,Z7501,Z1582,Z1582⟩,(R u117 Z2761 117),(R (R Z4048 u12 12) u76 76)⟩,⟨⟨Z683,Z6823,Z683,Z683⟩,⟨Z1823,(R Z7751 u28 28),Z1823,Z1823⟩,(R (R Z3232 u61 61) u64 64),Z4732⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4888 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),Z6983,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2188 u110 110) u122 122),Z3579⟩,⟨⟨Z270,(R Z5575 u114 114),Z270,Z270⟩,⟨(R u121 Z1279 121),Z7262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2487,Z3854⟩,⟨⟨(R Z461 u12 12),Z6718,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1637,(R Z7525 u28 28),Z1637,Z1637⟩,Z2868,Z4308⟩,⟨⟨(R u7 Z723 7),Z6853,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z7791,Z1871,Z1871⟩,Z3331,(R (R (R (R Z4773 u12 12) u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5240 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),Z7044,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2256,Z3641⟩,⟨⟨(R u71 Z321 71),(R Z5665 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1431 84),Z7308,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u52 Z2623 52),Z3885⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z6756,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1695 65),Z7614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2961 121),(R Z4507 u100 100)⟩,⟨⟨(R Z780 u12 12),Z6885,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1949 u46 46) u54 54),Z3380,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5419 u91 91) u100 100),Z88,Z88⟩,⟨(R u7 Z1146 7),(R Z7097 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2344 u110 110) u125 125),Z3691⟩,⟨⟨(R u7 Z338 7),(R Z5700 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7418 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u52 Z2668 52),(R (R (R Z4006 u12 12) u76 76) u102 102)⟩,⟨⟨Z635,(R Z6796 u28 28),Z635,Z635⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7713 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 (R u43 Z3032 43) 57),Z4632⟩,⟨⟨Z811,Z6903,Z811,Z811⟩,(R u71 Z2022 71),Z3445,(R (R Z4833 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4863 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z6952,Z935,Z935⟩,(R Z2131 u107 107),Z3533⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5494 u91 91) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,Z7203,Z1206,Z1206⟩,(R Z2449 u107 107),Z3795⟩,⟨⟨(R u65 Z421 65),(R Z5855 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1594,Z7505,Z1594,Z1594⟩,Z2830,(R Z4100 u114 114)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6840 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1827,(R (R Z7760 u28 28) u104 104),Z1827,Z1827⟩,Z3256,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4893 u12 12) u76 76) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z6992 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u43 Z2198 43),Z3596⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5588 u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7275,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨Z476,Z6722,Z476,Z476⟩,⟨(R (R Z1654 u94 94) u128 128),Z7567,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2888,(R Z4344 u91 91)⟩,⟨⟨(R u71 Z739 71),Z6859,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1894 u53 53),(R Z7803 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3341,(R (R (R Z4783 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5272 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z7057,Z1082,Z1082⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3649⟩,⟨⟨(R u71 Z326 71),(R Z5670 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7322 u28 28),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2655,Z3966⟩,⟨⟨Z599,Z6766,Z599,Z599⟩,⟨(R u65 Z1703 65),Z7634,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4536 u102 102)⟩,⟨⟨Z788,Z6889,Z788,Z788⟩,(R u7 Z1986 7),Z3386,(R (R (R (R Z4810 u12 12) u76 76) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5431 u91 91) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z7113 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2402 43),Z3710⟩,⟨⟨(R u7 Z342 7),Z5772,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R (R Z7448 u28 28) u104 104),Z1554,Z1554⟩,(R u52 Z2674 52),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z649,(R Z6808 u28 28),Z649,Z649⟩,⟨(R u43 Z1773 43),(R Z7734 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R Z3069 u91 91) u107 107),(R Z4652 u114 114)⟩,⟨⟨(R u65 Z840 65),Z6919,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2042,Z3469,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4876 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z947 84),(R Z6961 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2159 u46 46),Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5514,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z7227,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2454,Z3821⟩,⟨⟨(R u65 Z428 65),Z6029,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1602 u91 91),Z7509,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R Z2849 u53 53),(R Z4236 u86 86)⟩,⟨⟨(R u7 Z707 7),(R Z6844 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R Z7771 u104 104),Z1831,Z1831⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z6996 u28 28) u104 104),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2242,Z3614⟩,⟨⟨(R u7 Z306 7),(R Z5635 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1328,Z7293,Z1328,Z1328⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨Z486,(R Z6738 u28 28),Z486,Z486⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7589 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u57 Z2940 57),(R Z4376 u100 100)⟩,⟨⟨(R u71 Z746 71),Z6865,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1911 117),(R Z7824 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3355,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z7070,Z1129,Z1129⟩,Z2310,Z3665⟩,⟨⟨(R u71 Z330 71),(R Z5685 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7354 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2659,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z620,Z6773,Z620,Z620⟩,⟨Z1724,(R Z7638 u104 104),Z1724,Z1724⟩,Z3018,Z4563⟩,⟨⟨Z800,Z6893,Z800,Z800⟩,(R u7 Z1993 7),Z3413,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5440 u91 91) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7129 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2411,Z3733⟩,⟨⟨(R u71 Z362 71),Z5788,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,Z7458,Z1560,Z1560⟩,(R u52 Z2683 52),(R (R (R Z4027 u12 12) u76 76) u114 114)⟩,⟨⟨Z653,(R Z6813 u104 104),Z653,Z653⟩,⟨(R Z1814 u100 100),(R Z7741 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4676 u114 114)⟩,⟨⟨(R u65 Z849 65),Z6923,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2053,Z3475,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),Z6976,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2177,Z3566⟩,⟨⟨Z266,(R Z5531 u100 100),Z266,Z266⟩,⟨(R u57 Z1248 57),(R Z7253 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2472,Z3829⟩,⟨⟨Z440,Z6713,Z440,Z440⟩,⟨Z1606,Z7515,Z1606,Z1606⟩,(R u117 Z2863 117),(R Z4267 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6849,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1835 52),Z7778,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z3319,(R (R (R Z4768 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5042 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z7017 u104 104),Z1028,Z1028⟩,(R u43 Z2247 43),Z3632⟩,⟨⟨(R u7 Z317 7),Z5646,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7298,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R Z2585 u54 54),Z3880⟩,⟨⟨(R Z490 u76 76),Z6748,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),(R Z7593 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨Z758,(R Z6874 u104 104),Z758,Z758⟩,⟨Z1928,Z7831,Z1928,Z1928⟩,Z3373,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5405 u114 114) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z7083,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2332,Z3675⟩,⟨⟨Z334,(R (R Z5693 u100 100) u114 114),Z334,Z334⟩,⟨Z1487,(R Z7372 u104 104),Z1487,Z1487⟩,(R Z2663 u116 116),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z626,Z6786,Z626,Z626⟩,⟨Z1735,(R Z7644 u28 28),Z1735,Z1735⟩,(R u57 Z3022 57),Z4584⟩,⟨⟨(R Z807 u76 76),Z6897,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u71 Z2016 71),Z3427,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5447 u91 91) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),(R Z7153 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2429,Z3753⟩,⟨⟨(R u71 Z368 71),(R Z5827 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1574,(R Z7474 u104 104),Z1574,Z1574⟩,(R u118 (R u117 Z2749 117) 118),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6818,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1819,(R Z7745 u28 28),Z1819,Z1819⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4700 u120 120)⟩,⟨⟨(R u65 Z856 65),Z6934,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 (R u43 Z2086 43) 57),Z3505,(R (R (R Z4849 u12 12) u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21426 ok21426)
