import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s39565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 8412724203990356328502) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027619828400288) (lf 1130485979774369812) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 666609713483513868) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 8855211860285916020764) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827026571307) (lf 123158187999296) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979607107) (lf 1130514567479771162) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503521126143666798638) (lf 882809985133166634) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29139004465157) (lf 102266124582956) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686353) (lf 131955623329876) (lf 16174686353) (lf 16174686353)) (node (lf 1974417) (lf 1130512369261789222) (lf 1974417) (lf 1974417)) (lf 16577781943)) (node (node (lf 102265051635858) (lf 9150539922645040398388) (lf 102265051635858) (lf 102265051635858)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1103500668712976446) (lf 15101305045) (lf 15101305045)) (lf 3277079))) (node (node (node (lf 1204359) (lf 1035927978913873974) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 131953610063926) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505150531) (lf 1103492969312894996) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 972878683977744396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 102265050841116) (lf 647179) (lf 647179)) (node (lf 24741830492172) (lf 116561923440716) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336164282380) (lf 134702523744288) (lf 42336164282380) (lf 42336164282380)) (node (lf 1974385) (lf 122058139566174) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 1080958476085805100) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 1053967664244621398) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 134703328297002) (lf 48933972254741) (lf 48933972254741)) (lf 2056429)) (node (node (lf 720662262378037388) (lf 9150593965840568942644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 134701985955848) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212510) (lf 1103492972668338246) (lf 15034212510) (lf 15034212510)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 123154362794070) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 1116994970223034426) (lf 12148056197) (lf 12148056197)) (node (lf 14295867589) (lf 1103478675795738646) (lf 14295867589) (lf 14295867589)) (node (lf 1621361844068098148) (lf 891795196571336726) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 927837191354318982) (lf 1116978477548617756) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 8855473095452583051340) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 8781650087062056714310) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 8855491092258906521644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680295) (lf 15301640282) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1103489672657010736) (lf 52232641470535) (lf 52232641470535)) (lf 3162371)) (node (node (lf 10805829787) (lf 837769592289312822) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 134706147213320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101272225) (lf 1103503968992739416) (lf 15101272225) (lf 15101272225)) (lf 3178821))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 136351925076026) (lf 12282355879) (lf 12282355879)) (node (lf 13893165251) (lf 1130534358420930582) (lf 13893165251) (lf 13893165251)) (node (lf 15906726117) (lf 828759099599880230) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 6715425585324827770924) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 14227816532) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972615) (lf 1130525563267301412) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 118759605141652) (lf 7084387492795500675124) (lf 118759605141652) (lf 118759605141652)) (node (lf 105015642742935) (lf 9150666047623862812768) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 138001998348358) (lf 15101272277) (lf 15101272277)) (lf 3326217)) (node (node (lf 53330676293649) (lf 112162400469046) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738289045536) (lf 134702523580428) (lf 35738289045536) (lf 35738289045536)) (node (lf 15772442819) (lf 101164465094664) (lf 15772442819) (lf 15772442819)) (lf 3277151)))) (node (node (node (node (lf 286727) (lf 819754097288069172) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 9150593966940080570422) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103473178103300116) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 8855247889082935050268) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831894059) (lf 9150620994035402981440) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 1130525562596212762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 1071978764487606314) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981046450943836164) (lf 918828887755554860) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 126450683035734) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1103503965637296166) (lf 5839167571) (lf 5839167571)) (lf 66528373178456)) (node (node (lf 18143888236557) (lf 1026919677798563892) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 134700106678280) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 134702925938750) (lf 14832803997) (lf 14832803997)) (lf 3195163))) (node (node (node (lf 1597587) (lf 12214255627) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 8633941019886220738618) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 134700107366420) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 828753600833699860) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 8855355975473992138780) (lf 647215) (lf 647215)) (node (lf 96768634421388) (lf 1080976068271849548) (lf 96768634421388) (lf 96768634421388)) (node (lf 15906480331) (lf 1103489671583268896) (lf 15906480331) (lf 15906480331)) (node (lf 7584202800) (lf 7453376422963449479230) (lf 7584202800) (lf 7584202800))) (node (node (lf 117110136348821) (lf 1053936877918961708) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 1053968763756265558) (lf 3557179428) (lf 3557179428)) (node (lf 48384216432660) (lf 134704670638122) (lf 48384216432660) (lf 48384216432660)) (lf 2105565)) (node (node (lf 990879889489035404) (lf 9150611980239078457396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 137451705688242) (lf 134702925594632) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 136348502523990) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 8634085135074296856634) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 1103486372377247766) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 7231844337501482516506) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 128656551526476) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1130500274499485732) (lf 6375989323) (lf 6375989323)) (lf 2023669)) (node (node (lf 12416458903) (lf 131952938975276) (lf 12416458903) (lf 12416458903)) (node (lf 65425170161703) (lf 1080992560946430042) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 1130514568956166192) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1130485979237498892) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 1130534362850115672) (lf 6913040483) (lf 6913040483)) (lf 3211591))) (node (node (node (lf 145136138895364) (lf 1117019160485757030) (lf 145136138895364) (lf 145136138895364)) (node (lf 8486322024707295297670) (lf 8265096213702441074752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1130494776270176282) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 909828290939273254) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (node (lf 15101190349) (lf 1130534359360454692) (lf 15101190349) (lf 15101190349)) (lf 2007269)) (node (node (lf 50031738724379) (lf 7822338320538517733428) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 9150621013826612281444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 138003206307928) (lf 16711885013) (lf 16711885013)) (lf 3260685)) (node (node (lf 10625756967207516225552) (lf 8486457137089800208438) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362469408) (lf 1130511268005314572) (lf 4362469408) (lf 4362469408)) (node (lf 57731139264549) (lf 101166210138120) (lf 57731139264549) (lf 57731139264549)) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 1080962875676033076) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 9150611981338590085174) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 1103478675661520916) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 8191020978444014092300) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828891648401540) (lf 8412535038512355262492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 128655746220096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 1103472079396962336) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 999903583229689918) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295408787) (lf 954857684774584364) (lf 14295408787) (lf 14295408787)) (node (lf 3691405347) (lf 737366) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 1103512761730449446) (lf 6107586627) (lf 6107586627)) (lf 1153058410315284696)) (node (node (lf 17594132414476) (lf 12080300084) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622837) (lf 134700509380616) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 1103490773510832196) (lf 53332690034775) (lf 53332690034775)) (lf 3211553))) (node (node (node (lf 872488965) (lf 116557292945492) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8633995063081749282874) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 1103469879702585366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 8486511192379956658252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793849485) (lf 1103492970118201376) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419363505) (lf 8781541996272953114686) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 47832446984211) (lf 8634085127377715462188) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 1080992560946430038) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 16442523690) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058959936815324)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 138001997414408) (lf 1564735) (lf 1564735)) (node (lf 6510329888) (lf 1130534361642156102) (lf 6510329888) (lf 6510329888)) (lf 3244337))) (node (node (node (lf 882795696851353733) (lf 128649974726663) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10846928735012479320070) (lf 125356808634426) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 1103490770423824406) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830449360938) (lf 828753601639006240) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10805715085) (lf 9150611967044938924060) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1008922871206690900) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1130507971080994852) (lf 7449862223) (lf 7449862223)) (lf 2056439)) (node (node (lf 14563942549) (lf 819754093999734836) (lf 14563942549) (lf 14563942549)) (node (lf 531458844581576726) (lf 8486529217773582450784) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287348821) (lf 134701986414640) (lf 53332287348821) (lf 53332287348821)) (lf 3293443)) (node (node (lf 14966579351) (lf 7822338321638029361206) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 1130491476795719692) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181459523) (lf 1130534363252768862) (lf 7181459523) (lf 7181459523)) (lf 3342663))) (node (node (node (lf 352267) (lf 15704342535) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 1008911876090413120) (lf 12416589989) (lf 12416589989)) (node (lf 1777861) (lf 134702523695130) (lf 1777861) (lf 1777861)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 8412535047308448284716) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 125358553464916) (lf 12953460909) (lf 12953460909)) (node (lf 1843405) (lf 1130500274633703462) (lf 1843405) (lf 1843405)) (lf 8121147495)) (node (node (lf 85232590831888008332066826) (lf 112162266251316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 9150666049822886068324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 16845832296) (lf 2040025) (lf 2040025)) (lf 3260687)) (node (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 1130514566540247052) (lf 141300197744817) (lf 141300197744817)) (node (lf 57181383442468) (lf 118759604551688) (lf 57181383442468) (lf 57181383442468)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 954863185621057590) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7231844329804901122060) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 9150404801462079504412) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 954875276960628812) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656686538946) (lf 134700912164896) (lf 128656686538946) (lf 128656686538946)) (node (lf 8855513644349823500462) (lf 108864000032838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312389) (lf 9150539918246993887276) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 1080987063388209238) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 16443179050) (lf 1744981) (lf 1744981)) (lf 1153058410180837560)) (node (node (lf 88521223397517) (lf 8412724202890844700724) (lf 88521223397517) (lf 88521223397517)) (node (lf 2039993) (lf 134701180551176) (lf 2039993) (lf 2039993)) (node (lf 12913153249393756454942) (lf 1130525565414785092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 1080980467862077524) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 102260621885498) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 1103473178237517846) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 999900282413105174) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 1008892084881113116) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8486529206778466173004) (lf 4228259887) (lf 4228259887)) (node (lf 13758931085) (lf 1130525562998865952) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011731837104) (lf 1071961172301643838) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84023517546408279781031942) (lf 9150611975841031946284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 16107044950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 134702523875376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248952545)) (node (node (lf 6375596059) (lf 131953475846196) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 134705073340424) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179297) (lf 134703731245130) (lf 123710025179297) (lf 123710025179297)) (lf 3244351))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9150639005135377612858) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 1103503964563554326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764565946570) (lf 855785095276511268) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1319057) (lf 128653330300956) (lf 1319057) (lf 1319057)) (node (lf 35737416622125) (lf 1117009263874195540) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958095) (lf 1103492970386636836) (lf 1958095) (lf 1958095)) (lf 2056419)) (node (node (lf 118757994446996) (lf 8633895980591412068404) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015777091735) (lf 8855473106447699329120) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054346977364) (lf 134702926594110) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3211529)) (node (node (lf 53330676293663) (lf 8412634131997808754742) (lf 53330676293663) (lf 53330676293663)) (node (lf 864796144030826654) (lf 134699569987596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 738667307118723080) (lf 15369789603) (lf 15369789603)) (lf 3260747))) (node (node (node (lf 80999653353768227677749252) (lf 16644104312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349391012) (lf 1053947873035239488) (lf 12349391012) (lf 12349391012)) (node (lf 58829174317131) (lf 1103489671180615706) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929839) (lf 7969885243834116915238) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 100067101294636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 8855491114249139077204) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101173905) (lf 1130507971215212582) (lf 15101173905) (lf 15101173905)) (lf 7986798647)) (node (node (lf 102814874558611) (lf 8412670159695316156468) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 128658296356966) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1130511271360757822) (lf 50033349713947) (lf 50033349713947)) (lf 3195157)) (node (node (lf 12953329821) (lf 1080963973643943990) (lf 12953329821) (lf 12953329821)) (node (lf 869299194036617376) (lf 134699570495500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 5682263784414951669772) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 1116978478555529244) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 8486511180285328752694) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 1130491477332590612) (lf 1597507) (lf 1597507)) (node (lf 61029942616163) (lf 6493920523659648335884) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112711552868493) (lf 9150359765465805717532) (lf 112711552868493) (lf 112711552868493)) (node (lf 58826892337187) (lf 9150611986836148224064) (lf 58826892337187) (lf 58826892337187)) (node (lf 99739700883462732043010058) (lf 1103500666297057306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503521126143398363182) (lf 891817184522125354) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 864785692495446060) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16175079569) (lf 1130514568285077542) (lf 16175079569) (lf 16175079569)) (lf 136356019617974)) (node (node (lf 102265185853586) (lf 116560312827956) (lf 102265185853586) (lf 102265185853586)) (node (lf 1515703) (lf 136355548954736) (lf 1515703) (lf 1515703)) (node (lf 15101305037) (lf 1130522266477199422) (lf 15101305037) (lf 15101305037)) (lf 3293463))) (node (node (node (lf 1335431) (lf 1080963975187660854) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 136351656640566) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 1130514567077117972) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 7305766414088694906892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647175) (lf 9150449837458353291292) (lf 647175) (lf 647175)) (node (lf 26391299260428) (lf 1008918473160179788) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167939596) (lf 138001058627616) (lf 5167939596) (lf 5167939596)) (node (lf 62129856913457) (lf 1071978769453793374) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295670933) (lf 1116987273641639980) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 1080989262411497558) (lf 12550824083) (lf 12550824083)) (node (lf 48384216547396) (lf 138001863180330) (lf 48384216547396) (lf 48384216547396)) (lf 2056413)) (node (node (lf 990879889489084564) (lf 123157382692916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34088820293674) (lf 138000520839176) (lf 34088820293674) (lf 34088820293674)) (node (lf 123160269275294) (lf 1130514570432561222) (lf 123160269275294) (lf 123160269275294)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 125353386082390) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 12482953274) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 1130500273559961622) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 8781541974282720559126) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 10469687324) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150621000632472748108) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 134701180600356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 8781650096957661364312) (lf 811059) (lf 811059))) (node (node (lf 10805764245) (lf 9150638997438796218412) (lf 10805764245) (lf 10805764245)) (node (lf 34638307680279) (lf 1053968763756265562) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470487) (lf 1103490772168654896) (lf 52232641470487) (lf 52232641470487)) (lf 3187075)) (node (node (lf 10805829783) (lf 8633913996089433210934) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405495) (lf 138004682096648) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821409) (lf 1130525566756962392) (lf 17248821409) (lf 17248821409)) (lf 3195205))) (node (node (node (lf 1188959098322862084) (lf 15301640203) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 9150503900445091135552) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 1103469879971020826) (lf 15503777987) (lf 15503777987)) (node (lf 15906726093) (lf 855785095410728998) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812127763) (lf 810742496698466348) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 8634085149367948017748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 134701181108260) (lf 16040714439) (lf 16040714439)) (lf 1728691)) (node (node (lf 1269787) (lf 9150422829054728552500) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 131956428636256) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 134703731900490) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 10625612834976808796176) (lf 954863182332723254) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584112) (lf 138001058463756) (lf 4362584112) (lf 4362584112)) (node (lf 15772442787) (lf 101165136265224) (lf 15772442787) (lf 15772442787)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 954862086109429812) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1130494775867523092) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 7305577262904345001996) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 112711552966797) (lf 9150395794262824747036) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 126456722931776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 134700510019610) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 8191210149419573297200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645083369476) (lf 8855355984270085161004) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187619) (lf 128649974726742) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1130525563401519142) (lf 6107603027) (lf 6107603027)) (lf 8121139304)) (node (node (lf 15944730714125) (lf 1053941275965440052) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 137998641561608) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 138001460822078) (lf 14832738461) (lf 14832738461)) (lf 3244315))) (node (node (node (lf 1597603) (lf 1116994971229945914) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 9150449853951027707962) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115702338) (lf 137998642249748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1071983720075411622) (lf 1071957876316946452) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 9150503880653881835548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129754184655012) (lf 1117004865827684428) (lf 129754184655012) (lf 129754184655012)) (node (lf 13758980237) (lf 1130511269347491872) (lf 13758980237) (lf 13758980237)) (node (lf 7584153648) (lf 7969885257028256448574) (lf 7584153648) (lf 7584153648))) (node (node (lf 117110136283269) (lf 1080958476085837868) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 1080990361923141718) (lf 3557179412) (lf 3557179412)) (node (lf 117112149942421) (lf 138003205521450) (lf 117112149942421) (lf 117112149942421)) (lf 2007277)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (node (lf 137451705688218) (lf 138001460477960) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332690018337) (lf 134703462809670) (lf 53332690018337) (lf 53332690018337)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 136347495612427) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 9150593969139103825978) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1130507970141470742) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 828753601236353050) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 9150666036628746534988) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 134702523777060) (lf 7449731147) (lf 7449731147)) (lf 2056437)) (node (node (lf 14563942551) (lf 136350985551916) (lf 14563942551) (lf 14563942551)) (node (lf 65425170161687) (lf 15704342618) (lf 65425170161687) (lf 65425170161687)) (node (lf 65427317907479) (lf 1103500667773452336) (lf 65427317907479) (lf 65427317907479)) (lf 3252619)) (node (node (lf 12819095707) (lf 7822284278442500816950) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1103466580496564236) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 134705073422430) (lf 7181475939) (lf 7181475939)) (lf 3227975))) (node (node (node (lf 145136608681990) (lf 15436144742) (lf 145136608681990) (lf 145136608681990)) (node (lf 11879637157) (lf 8855392024062220468288) (lf 11879637157) (lf 11879637157)) (node (lf 1630405) (lf 137999044395034) (lf 1630405) (lf 1630405)) (node (lf 16175177901) (lf 972878685722574886) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 7822239236948668891180) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 8486529211176512684116) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174932173) (lf 134701314818086) (lf 16174932173) (lf 16174932173)) (lf 2007253)) (node (node (lf 50031738740763) (lf 918833285802065972) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 134705074077790) (lf 16711950553) (lf 16711950553)) (lf 3162383)) (node (node (lf 10625756967207516209168) (lf 8634031089679745056822) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691389105) (lf 1103490769752735756) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 96760244813832) (lf 55531981545509) (lf 55531981545509)) (lf 3342697)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 125356540198966) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 666609717644263436) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 918828892453732493) (lf 8486322014807327686684) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 9150666030031676768320) (lf 1417261) (lf 1417261)) (node (lf 113263389532354) (lf 1130493677161185312) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407411994799) (lf 104465953521726) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626131) (lf 8265096202707324796972) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1026943867054456918) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (lf 1153058410315284664)) (node (node (lf 15944663597068) (lf 1008905279020679220) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581241) (lf 137999044263944) (lf 1581241) (lf 1581241)) (node (lf 53332690001999) (lf 1130514570298343492) (lf 53332690001999) (lf 53332690001999)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 1008922873824018516) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8855392020763685584954) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565911115702276) (lf 1130491477466808342) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129454243941) (lf 7305658333195195957270) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 8855392004271011168284) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8855446073854818779212) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1130514567882424352) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194289) (lf 8191327250706466537534) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256632915856606773254) (lf 9150593961442522431532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973625493) (lf 1117021358502264918) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 16845176874) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249018097)) (node (node (lf 6375612447) (lf 9150639001836842729524) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 134703730999304) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510280736) (lf 1103500669518282826) (lf 6510280736) (lf 6510280736)) (lf 3260721))) (node (node (node (lf 1105927) (lf 737291) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8634112156672061128762) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1130512368188047382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962059) (lf 101165808025632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1035944469373567060) (lf 16040583343) (lf 16040583343)) (node (lf 1695947) (lf 1103489671851704356) (lf 1695947) (lf 1695947)) (lf 2023651)) (node (node (lf 14564139157) (lf 819754094268170292) (lf 14564139157) (lf 14564139157)) (node (lf 531454995955236886) (lf 8855464099248444571744) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526426882133) (lf 138000521297968) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 14966841503) (lf 918834385313693750) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327662) (lf 1103472078054785036) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 134706147213416) (lf 15504023779) (lf 15504023779)) (lf 3162443))) (node (node (node (lf 614411) (lf 15704580202) (lf 614411) (lf 614411)) (node (lf 101166882275492) (lf 1026926274868330560) (lf 101166882275492) (lf 101166882275492)) (node (lf 14497136836) (lf 138001058578458) (lf 14497136836) (lf 14497136836)) (node (lf 1957999) (lf 7305766428382346068006) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 8633895976193365557292) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 8855473099850629562452) (lf 11879686289) (lf 11879686289)) (node (lf 1974477) (lf 134702523793446) (lf 1974477) (lf 1974477)) (lf 8121147479)) (node (node (lf 85232590957989897477251082) (lf 954862082821095476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 134706147819630) (lf 52232909905995) (lf 52232909905995)) (lf 3293455)) (node (node (lf 12953329823) (lf 1026920777310191670) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744801) (lf 1103500665357533196) (lf 141300197744801) (lf 141300197744801)) (node (lf 55531914428452) (lf 972881979022753800) (lf 55531914428452) (lf 55531914428452)) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 954863182198259723) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8855491097756464660534) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 738667311682322444) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 100066027552796) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 8265096220299510841420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 137999447048224) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 1071965575314260038) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12147990677) (lf 116559775957036) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 1117015860944044118) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369477) (lf 16845832234) (lf 48933972369477) (lf 48933972369477)) (lf 2056427)) (node (node (lf 86322065875085) (lf 8486511179185817124916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 134701314785288) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 134703328591940) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1026922976333447226) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 1130494776001740822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621357445551800420) (lf 7305766419586253045782) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433759) (lf 1026906483659030556) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8855464088253328293964) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 134700912672800) (lf 14832738445) (lf 14832738445)) (node (lf 974947) (lf 972886378143219782) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 125355869110316) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 16643981398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 138001058758704) (lf 52232775721031) (lf 52232775721031)) (lf 17248952513)) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 138003608223752) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821471) (lf 138002266128458) (lf 17248821471) (lf 17248821471)) (lf 3277119))) (node (node (node (lf 581639) (lf 1035953267681312868) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 128655343566906) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504384708614) (lf 1130525562327777302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126029664987136202) (lf 7969849213937586257956) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1450129) (lf 9150666010240467468316) (lf 1450129) (lf 1450129)) (node (lf 35737416605713) (lf 14227783764) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 1130514568150859812) (lf 13893198023) (lf 13893198023)) (lf 2056403)) (node (node (lf 972878685320429716) (lf 8855256909476329340980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101717107859607) (lf 9150621011627589025888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510676) (lf 138001461477438) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3227913)) (node (node (lf 35736342732817) (lf 8486421108292781178934) (lf 35736342732817) (lf 35736342732817)) (node (lf 860289795624386718) (lf 137998104870924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 747674506507681800) (lf 15772475619) (lf 15772475619)) (lf 3178841))) (node (node (node (lf 81000833945388945089052676) (lf 6715389547731715719196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12349472934) (lf 12885639232) (lf 12349472934) (lf 12349472934)) (node (lf 50032947060803) (lf 1130511268944838682) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 8191246172719034187814) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220629) (lf 7084387488397454164012) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 9150639019429028773972) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915729) (lf 1103489671985922086) (lf 16174915729) (lf 16174915729)) (lf 7986667575)) (node (node (lf 837756402579759250) (lf 8486457135990288580660) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297269) (lf 131956831289446) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083914) (lf 1103490773108179006) (lf 51683154083914) (lf 51683154083914)) (lf 3162391)) (node (node (lf 15100813469) (lf 1116992771199778870) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119024) (lf 137998105378828) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 94564040146951) (lf 286725) (lf 286725)) (node (lf 15101075617) (lf 8634085132875273601078) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 1103472078591655956) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 828743704692031500) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1130522264061280282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 999903577189629994) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 9150449846254446313516) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 123151745499222) (lf 1466419) (lf 1466419)) (node (lf 1080987069697327248) (lf 1103500667102363686) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2039929)) (node (node (lf 1286173) (lf 98962087002164) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 134699569741832) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1103503967247908926) (lf 15101304989) (lf 15101304989)) (lf 3326231))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 7527136375461634375738) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1103503964429336596) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7969849200743446724620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1026932871938097228) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 1103486373048336416) (lf 13758980293) (lf 13758980293)) (node (lf 7584202856) (lf 8191237178713918963774) (lf 7584202856) (lf 7584202856))) (node (node (lf 99516339626117) (lf 11543429164) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1117018059967332438) (lf 1482805) (lf 1482805)) (node (lf 48384216547348) (lf 138001997414442) (lf 48384216547348) (lf 48384216547348)) (lf 2105589)) (node (node (lf 990879889489084556) (lf 8486529193584326639668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293658) (lf 16443179016) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269275294) (lf 1103500669249847366) (lf 123160269275294) (lf 123160269275294)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 126452897726550) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1053944574500356154) (lf 15369281669) (lf 15369281669)) (node (lf 15369674949) (lf 134702523662358) (lf 15369674949) (lf 15369674949)) (node (lf 61030076801099) (lf 972859989864153110) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 10469720092) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 126457528238156) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 137999715483684) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1071978764487688286) (lf 679987) (lf 679987))) (node (node (lf 12416376981) (lf 128654404042796) (lf 12416376981) (lf 12416376981)) (node (lf 30239992635415) (lf 1080990361923141722) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1130512369932877872) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 12819112095) (lf 8855274924974350483510) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 1103463281961631756) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191840) (lf 134704670769240) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342661))) (node (node (node (lf 1188959098322862084) (lf 1053968763756265483) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503646887) (lf 112163071557696) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 1130491477735243802) (lf 15503843527) (lf 15503843527)) (node (lf 15906726061) (lf 882806693175001126) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570256915) (lf 8855247897879028072492) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 8855446078252865290324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 137999715991588) (lf 16040845519) (lf 16040845519)) (lf 9224480056518695862450)) (node (node (lf 32437539397651) (lf 9150449850652492824628) (lf 32437539397651) (lf 32437539397651)) (node (lf 135802505322647) (lf 136354475212896) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 138002266783818) (lf 16711885013) (lf 16711885013)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 8265096208204882935862) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362584096) (lf 1130507969470382092) (lf 4362584096) (lf 4362584096)) (node (lf 1876069) (lf 90162772344840) (lf 1876069) (lf 1876069)) (lf 3178857)))) (node (node (node (node (lf 286731) (lf 98965106901044) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 134700106858516) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523460) (lf 7527091322972686172188) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884478223274941366282) (lf 8855491103254022799424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 137999044902938) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058063) (lf 891817192172601406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312403) (lf 9150503889449974857772) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 131948912263254) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 134701315325990) (lf 6107619411) (lf 6107619411)) (lf 8121139288)) (node (node (lf 18143888187405) (lf 1080962874132316212) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 134700240912392) (lf 1515701) (lf 1515701)) (node (lf 1008927826794610844) (lf 1103512763341062206) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277083))) (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 105565599039546) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868503918561476612) (lf 1130534358286712852) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108012517094375590) (lf 8191210134026410508308) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 954848888681562140) (lf 1187975) (lf 1187975)) (node (lf 129754184654988) (lf 13690912844) (lf 129754184654988) (lf 129754184654988)) (node (lf 121509793849541) (lf 1103490771094913056) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192107185) (lf 8191246185913173721150) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 1116987273641672748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 1117019159478976598) (lf 29140413874196) (lf 29140413874196)) (node (lf 119311307415701) (lf 134705073340458) (lf 119311307415701) (lf 119311307415701)) (lf 2007261)) (node (node (lf 2214846491) (lf 8855473082258443518004) (lf 2214846491) (lf 2214846491)) (node (lf 137451504287898) (lf 134703328296968) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510329944) (lf 138001997692998) (lf 6510329944) (lf 6510329944)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 1106006) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 123157785346106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1103489670912180246) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 7969849208440028119066) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473609) (lf 8486529180390187106332) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 131955086458956) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 138001058660388) (lf 6375989319) (lf 6375989319)) (lf 2007267)) (node (node (lf 14564139159) (lf 7527091336166825705524) (lf 14564139159) (lf 14564139159)) (node (lf 65424633159703) (lf 16107044954) (lf 65424633159703) (lf 65424633159703)) (node (lf 4353827965996922093590) (lf 1103503966308384816) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3260675)) (node (node (lf 14966579355) (lf 9150449851752004452406) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 1130488178260787212) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806339) (lf 138003608305758) (lf 6778806339) (lf 6778806339)) (lf 3260743))) (node (node (node (lf 106507) (lf 15435874315) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 9150539929242110165056) (lf 12416508069) (lf 12416508069)) (node (lf 14564253893) (lf 1103478676064174106) (lf 14564253893) (lf 14564253893)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 819749695953223724) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 8855464092651374805076) (lf 12953460911) (lf 12953460911)) (node (lf 1843407) (lf 137999849701414) (lf 1843407) (lf 1843407)) (lf 2007221)) (node (node (lf 50031738707987) (lf 8855355988668131672116) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 9150639028225121796196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 138003608961118) (lf 1843417) (lf 1843417)) (lf 3211535)) (node (node (lf 10805829789) (lf 8855392018564662329398) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389089) (lf 1130512367516958732) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 104465953177608) (lf 57731139018789) (lf 57731139018789)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 12080701492) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 8855473083357955145782) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 138001058529300) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 8781316788803793485836) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918828892453707908) (lf 8633895967397272535068) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 131954281152576) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228418) (lf 1103473178908606496) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1080995317913796814) (lf 972886383511928902) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108525670547) (lf 8634031084182186917932) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 1035951066443415638) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 134701985955882) (lf 14295916691) (lf 14295916691)) (lf 9445854497302812229816)) (node (node (lf 17594132365324) (lf 1116991671688183860) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 134700912082952) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1103500669115629636) (lf 53332690001951) (lf 53332690001951)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 1026937272333533268) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 9150539925943575281722) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 1103472078725873686) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 891813891356016662) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 9150539909450900865052) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 9150593979034708475980) (lf 3288719403) (lf 3288719403)) (node (lf 14832738501) (lf 1103500666699710496) (lf 14832738501) (lf 14832738501)) (node (lf 16175177905) (lf 999903577860980798) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296319140) (lf 15704342614) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 134706147213354) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249018081)) (node (node (lf 2080595991) (lf 128654940913716) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 138002265882632) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321437) (lf 1130522267282505802) (lf 15101321437) (lf 15101321437)) (lf 3309873))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 8855473085556978401338) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1130514567211335702) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234498250) (lf 8191210140623480274976) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187981) (lf 8855473069064303984668) (lf 1187981) (lf 1187981)) (node (lf 1071961176731410598) (lf 1053958868151484500) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695943) (lf 1103490771363348516) (lf 1695943) (lf 1695943)) (lf 2023635)) (node (node (lf 14564139169) (lf 8264961099116549947444) (lf 14564139169) (lf 14564139169)) (node (lf 101717107957927) (lf 9150612004428334268512) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1103512762401538096) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 918834385582129206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 1130493675819008012) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772459235) (lf 138004682096744) (lf 15772459235) (lf 15772459235)) (lf 3195211))) (node (node (node (lf 1155085) (lf 1117024658043895920) (lf 1155085) (lf 1155085)) (node (lf 101166882275492) (lf 1080969471202082880) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1103486372645683226) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 855775195645329446) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 8855256905078282829868) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 9150621005030519259220) (lf 16174686381) (lf 16174686381)) (node (lf 1679505) (lf 138001058676774) (lf 1679505) (lf 1679505)) (lf 8121147447)) (node (node (lf 85232590957989897410068490) (lf 954862083089530932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719541) (lf 136354743648356) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 138004682702958) (lf 52232909905947) (lf 52232909905947)) (lf 3326223)) (node (node (lf 15100813471) (lf 1035927976699150390) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 1103503963892465676) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383196708) (lf 1071961172301299720) (lf 57181383196708) (lf 57181383196708)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 100064618528822) (lf 1335429) (lf 1335429)) (node (lf 1017911383462019235) (lf 128655075131446) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8338874188302428700867) (lf 1103490770289606676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 828753600296828940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 8855274910680699322396) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 8855392030659290234956) (lf 26391299309604) (lf 26391299309604)) (node (lf 42336231399437) (lf 1103478676466827296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 999917876880851032) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295474325) (lf 94564040491052) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 15033172054) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 134702925594666) (lf 48933972369429) (lf 48933972369429)) (lf 2056379)) (node (node (lf 88521223348365) (lf 8634085131775761973300) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115739) (lf 137999849668616) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212558) (lf 1103512763743715396) (lf 15034212558) (lf 15034212558)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1053944574500323386) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 134700241076246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621361843598311524) (lf 7969849206241004863510) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695903) (lf 1035913683047989276) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 9150611993433217990732) (lf 3154468903) (lf 3154468903)) (node (lf 15906480269) (lf 137999447556128) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 8781623065464292442182) (lf 974931) (lf 974931))) (node (node (lf 12282224791) (lf 9150620983040286703660) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296204436) (lf 15033172058) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232775720983) (lf 1103486374122078256) (lf 52232775720983) (lf 52232775720983)) (lf 17248821441)) (node (node (lf 6375596055) (lf 7084387493895012302902) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935505438) (lf 16442523656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321377) (lf 1103512764146368586) (lf 15101321377) (lf 15101321377)) (lf 3309887))) (node (node (node (lf 1237127) (lf 1080989263955099748) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 9150666026733141884986) (lf 12282290339) (lf 12282290339)) (node (lf 12027736550504854511622) (lf 134700241584150) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1126030764498763978) (lf 8781505953182282924068) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 1008922871206723668) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 1103500666968145956) (lf 14966972619) (lf 14966972619)) (lf 2056371)) (node (node (lf 118759605059732) (lf 9150404814656219037748) (lf 118759605059732) (lf 118759605059732)) (node (lf 135802102669479) (lf 126458870415456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297302) (lf 134703329247300) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3260681)) (node (node (lf 53328528777233) (lf 8855355989767643299894) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 1103478675124649996) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 76968632614920) (lf 15504007363) (lf 15504007363)) (lf 3277145))) (node (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12349472932) (lf 8855446067257749012544) (lf 12349472932) (lf 12349472932)) (node (lf 58829979623499) (lf 1103490770692259866) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666995246) (lf 999890383721447462) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465171) (lf 837764094731173932) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 128657088397396) (lf 12953460881) (lf 12953460881)) (node (lf 1974497) (lf 1130511269750145062) (lf 1974497) (lf 1974497)) (lf 16712130791)) (node (node (lf 86871888846994) (lf 8634031088580233429044) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953526455) (lf 136354877866086) (lf 12953526455) (lf 12953526455)) (node (lf 51683154083866) (lf 1130512370872401982) (lf 51683154083866) (lf 51683154083866)) (lf 3211543)) (node (node (lf 106113677893777) (lf 12214517814) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231119008) (lf 1103512759985618956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074083391570215076) (lf 6051198665889813790732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136348502523915))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 8855446061760190873654) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 1130493676355878932) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479093893) (lf 7527082315773431414812) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747488291) (lf 8634112159970596012096) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385855918090) (lf 1103503964831989786) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090855) (lf 1071961172301299754) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 105564659515436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 125351037190230) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130522264866586662) (lf 1728595) (lf 1728595)) (lf 66528440295513)) (node (node (lf 18143888236565) (lf 1008905279020646452) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 137998104625160) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1130525565012131902) (lf 14832804045) (lf 14832804045)) (lf 3162395))) (node (node (node (lf 1335443) (lf 12214255623) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 864793389076840506) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150469) (lf 1130525562193559572) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720846534) (lf 8191210129628363997196) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 7822338307344378200092) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1035940071327055948) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738507) (lf 1130507970812559392) (lf 14832738507) (lf 14832738507)) (node (lf 62129789796400) (lf 8781532989073698357310) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 117108525670533) (lf 1008900880974168108) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 15301640278) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734747664404) (lf 138002265882666) (lf 46734747664404) (lf 46734747664404)) (lf 2105581)) (node (node (lf 990878240020267148) (lf 8855464075059188760628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 32438948806682) (lf 16845832200) (lf 32438948806682) (lf 32438948806682)) (node (lf 14966964382) (lf 1103503967784779846) (lf 14966964382) (lf 14966964382)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 136347495612423) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 12482986042) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 138001058545686) (lf 14295801989) (lf 14295801989)) (node (lf 61030076801067) (lf 8781623039076013375510) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731789) (lf 8855446047466539712540) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 9150639015030982262860) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103478676735262756) (lf 5302214727) (lf 5302214727)) (lf 64877763379250)) (node (node (lf 14563860629) (lf 9150666019036560490540) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 15435874394) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1103492971191943216) (lf 65427317907527) (lf 65427317907527)) (lf 3219847)) (node (node (lf 14966595743) (lf 9150422830154240180278) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405471) (lf 1130484879725854732) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 1103512765085892696) (lf 1859683) (lf 1859683)) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 1080990363466727526) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 954868679890862144) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 1130493676758532122) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 891813892429758502) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 9150593983432754987092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695949) (lf 1103512761596231716) (lf 1695949) (lf 1695949)) (lf 2040053)) (node (node (lf 50029725442067) (lf 105565196386356) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 8634112179761805312100) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777877) (lf 134704671424600) (lf 1777877) (lf 1777877)) (lf 3244301)) (node (node (lf 87046201075363972919820304) (lf 8412670160794827784246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738289045536) (lf 1103489670241091596) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139264581) (lf 792723697592205320) (lf 57731139264581) (lf 57731139264581)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 1026919680147488820) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 137998641741844) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 7969660049559096819724) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 918820095555379332) (lf 7822239228152575868956) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884532267570048622602) (lf 9150639008433912496192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 1130534358689366042) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058031) (lf 909831590682116158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 112161729380396) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 136347495645270) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 137999850209318) (lf 5839151171) (lf 5839151171)) (lf 8121024600)) (node (node (lf 17594132414484) (lf 1116991671688151092) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622837) (lf 137998775795720) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (lf 3178785))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 918836584605384762) (lf 11611185315) (lf 11611185315)) (node (lf 11953940561512599404548) (lf 1130488178931875862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720617126) (lf 7305631311597431685142) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 8265096193911231774748) (lf 1302673) (lf 1302673)) (node (lf 129753983254668) (lf 13690945612) (lf 129753983254668) (lf 129753983254668)) (node (lf 112713566560397) (lf 1130512368859136032) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952559) (lf 891817186803892286) (lf 17248952559) (lf 17248952559))) (node (node (lf 1237015) (lf 11543461932) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 15435874390) (lf 3557064724) (lf 3557064724)) (node (lf 121510330671253) (lf 138003608223786) (lf 121510330671253) (lf 121510330671253)) (lf 1941725)) (node (node (lf 2214846487) (lf 9150620987438333214772) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998078618) (lf 134703462531080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332622901280) (lf 1103512763877933126) (lf 53332622901280) (lf 53332622901280)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 704523) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 9150611983537613340730) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 1130511268676403222) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320978986) (lf 8191210137324945391642) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 3288604689) (lf 8855464061865049227292) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1103486373316771876) (lf 7449731143) (lf 7449731143)) (lf 2007219)) (node (node (lf 12416458901) (lf 7822239241346715402292) (lf 12416458901) (lf 12416458901)) (node (lf 531458844581576742) (lf 16643981402) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 12819095703) (lf 105565330604086) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 1103469879031496716) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 1103512765488545886) (lf 7181492323) (lf 7181492323)) (lf 3293511))) (node (node (node (lf 221195) (lf 1080992560946429959) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 116561118134336) (lf 12416589991) (lf 12416589991)) (node (lf 1777863) (lf 1130500273828397082) (lf 1777863) (lf 1777863)) (node (lf 15906676909) (lf 101166210678822) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 8264961094718503436332) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 9150611997831264501844) (lf 16174686383) (lf 16174686383)) (node (lf 1974479) (lf 1103478676869480486) (lf 1974479) (lf 1974479)) (lf 2023543)) (node (node (lf 85231410240267290920763402) (lf 9150503893848021368884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 16443179112) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 106113677910173) (lf 9150539923744552026166) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1103492968776024076) (lf 106115691323553) (lf 106115691323553)) (node (lf 57181383442500) (lf 108863999754248) (lf 57181383442500) (lf 57181383442500)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863182198259719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1103486372243030036) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7231817308207136849932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139271) (lf 8855256896282189807644) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 136352327729216) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656686547147) (lf 1130494776672829472) (lf 128656686547147) (lf 128656686547147)) (node (lf 1080995317913796782) (lf 999907981276201030) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 8855392013067104190508) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1053965465221333078) (lf 12148170915) (lf 12148170915)) (node (lf 116562394103954) (lf 138000520839210) (lf 116562394103954) (lf 116562394103954)) (lf 1121531563521802424)) (node (node (lf 88521223397525) (lf 12080332852) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 137999446966280) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 1103503967650562116) (lf 52232909938767) (lf 52232909938767)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 1035944471588290644) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295802051) (lf 1130493676490096662) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 972878684648833046) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 123158993305676) (lf 3288719399) (lf 3288719399)) (node (lf 15906480325) (lf 1103503965234642976) (lf 15906480325) (lf 15906480325)) (node (lf 17248952497) (lf 8781650082664010203198) (lf 17248952497) (lf 17248952497))) (node (node (lf 10256777044239291965446) (lf 8855464070661142249516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098979476296319124) (lf 1117024657037197398) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 138004682096682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249018049)) (node (node (lf 4228112411) (lf 9150666023434607001652) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 134704670638088) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321433) (lf 1130525565817438282) (lf 15101321433) (lf 15101321433)) (lf 3162431))) (node (node (node (lf 188423) (lf 15033171975) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 126456320278586) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027664488512300269574) (lf 1103500666028621846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764565946594) (lf 828753601907441700) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11879587985) (lf 126454307012636) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1080980466318360660) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 1130512369127571492) (lf 1827023) (lf 1827023)) (lf 2023603)) (node (node (lf 101165808402580) (lf 8412535051706494795828) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015777091751) (lf 125359358771296) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130534360165761072) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 1318945) (lf 8265060179407863906358) (lf 1318945) (lf 1318945)) (node (lf 864796144299262110) (lf 1130494775330652172) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 666609712007053320) (lf 15369789635) (lf 15369789635)) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 16643981319) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812520100) (lf 12885606464) (lf 11812520100) (lf 11812520100)) (node (lf 50033081294923) (lf 1130507970409906202) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929871) (lf 8781505954281794551846) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 126458065109076) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079629) (lf 1103486373450989606) (lf 16175079629) (lf 16175079629)) (lf 7986798679)) (node (node (lf 102815008792731) (lf 8265096207105371308084) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 8855491124144743727206) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1103489673596534846) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 10805813393) (lf 1053942375477067830) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 1130525561656688652) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1026920779659116598) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150666024534118629430) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1130512368053829652) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 855785093665898508) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 9150422815860589019164) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 9150539935839179931724) (lf 26391299309580) (lf 26391299309580)) (node (lf 5167988804) (lf 1130500274231050272) (lf 5167988804) (lf 5167988804)) (node (lf 1076488969238724782) (lf 118759604682840) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147925125) (lf 1026915279752052780) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 1035953265466703958) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 138001460477994) (lf 46734814781461) (lf 46734814781461)) (lf 2105595)) (node (node (lf 121506572181645) (lf 8855446060660679245876) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 16844668936) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 1130534361507938372) (lf 123160269275294) (lf 123160269275294)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 9060434006) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 1080966172667199546) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 137998775959574) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361844068098150) (lf 8191210135125922136086) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695919) (lf 1080949679992782876) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 125358016593996) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 1130534359092019232) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 999907975907491910) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1035953265466703962) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1130507971886301232) (lf 48934106488855) (lf 48934106488855)) (lf 1157561459784024256)) (node (node (lf 6375858207) (lf 7822257256844736544822) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 16845176840) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490593) (lf 1130534361910591562) (lf 141302345490593) (lf 141302345490593)) (lf 3350935))) (node (node (node (lf 1368199) (lf 1117018060974129252) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 131953878499386) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 137998776467478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 101166210170918) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 1117009263874228308) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 1103503965503078436) (lf 16040714443) (lf 16040714443)) (lf 1859795)) (node (node (lf 118759605141654) (lf 100067638165556) (lf 118759605141654) (lf 118759605141654)) (node (lf 105015642841239) (lf 128657893703776) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248956297300) (lf 134703463465030) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3293449)) (node (node (lf 53330676293661) (lf 9150503894947532996662) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1130500272888872972) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 792710503452475400) (lf 15504007331) (lf 15504007331)) (lf 3342681))) (node (node (node (lf 95117487743109) (lf 774704903854850076) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438747504683) (lf 9150593972437638709312) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979639883) (lf 1130512368456482842) (lf 58829979639883) (lf 58829979639883)) (node (lf 110620845065368920025317422) (lf 8781650069469870669862) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122323) (lf 9150422824656682041388) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 9150666041026793046100) (lf 16174817457) (lf 16174817457)) (node (lf 1843345) (lf 1103490771497566246) (lf 1843345) (lf 1843345)) (lf 16712130743)) (node (node (lf 102265185861787) (lf 8855392017465150701620) (lf 102265185861787) (lf 102265185861787)) (node (lf 12953526455) (lf 131957099724906) (lf 12953526455) (lf 12953526455)) (node (lf 50033282596890) (lf 1130514569895690302) (lf 50033282596890) (lf 50033282596890)) (lf 3227927)) (node (node (lf 123705863938193) (lf 12214550582) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231053472) (lf 1130534357749841932) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820014244) (lf 6124985642184786214924) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 819740903148535836))))))
set_option maxRecDepth 524288 in
private def p39565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b27b3cbc31f26027c7ca82cf1a260a946ab871d1eba0f4c1ee8f749ebb3e4c04f82a51aae34dc10782b5067e3d747b34f978ff21e627cac1d71f26027c152871f0e3a0f6c1eb837d08013e4e5ff809f1f1e3e1465f80c700da1c8469b82af1f26074c0e781cb1ba23184647818900ae3d347b18f7f01560af41358d129f27027c7c782cb0e3a3ddc1eb4f918ff61e227c7c72105593e3604f87210e3a02bc05883d705ee03541564f8b838a1c742d3859d017e08041eb4f8989ba169a7c3c7f90f8d1d3e3fd876c801705c43c4878d0e8e1d3c3b687d90156002c2414f85838a1c741658f8387de0f5a04fc09f1ae909fe02b80710e3a1c6c7bf80ab04fe0a0452d4f7f81c6015c7bf4f7b8e3a0f5c06083dd098a078c0558f550f1d3d2638e817e91fb1b74368805d00be0dbc7a4409f9a6e1c7447e8f53197e027c6ab83eb07a60cfc1ac835718c2344c02b820f057a09c41288ce917861e6401a80cb0e861d5c0314f538e3a07141f683d6813f34dc04f829519d20a5c5ff8047056a23f438e8cbf1ec62f0c7bd8185011a02bc7a3817f067e0d641ab8c8f18c2344c071820f1ea53dee02a80cf1ec60ad40388f7b03a6073c0e58dd118c2323c7a68f8181c602ac7bfc76b0eda1dbc3a187470e961e3c3c4877f03ca05c42c881349ef71c741ed83d706ae0f747ba8d129ef3072c79f48fd813e34dc38e80b1059e0b2c6898d57052a0a5c6748bff008e02340c288fd07a60f741f68cbf17863dd60678f6300b2078c3c9874b0eb601aa47ec0b11a6e027c1658d57052a33a414b8bff008e02341678d13041e0acc19f835918c22f0c7ae8cbf0332067447e4f5d80b209443cc87430eae03347b18f530006018a7a9c0590266094448ec7810fe21e7a47ecc8f01c606d402c8c2d178600cc066887f8266018c403c77b100b1fe43ab43d58f220a263fd8778813f1c74403809f05120f4c1ea8807013e0a2438e8f78813f027c38d80af03a6073c0e581c51ba2318464780e310fe36fc789891c85130f7469b871d100e23f438d89290512201404f80711ea524766d885491239201e04f8d3700e21c7438d8807120225141448f751ef60f747a9cf5d016202fc1658d571ea632fc7bec3ed1ae93dee38e83d307aa1c747ba8f7987ae0b3c1e986dd0da20e0c1b74f758e36074c0e781cb1ba2318464785771b7e3c4c7ba8db09ebb3d747bbc3eb1ae93d761ee8d370e3a240438d89450512201c04f80711aae3d740e981c51ba232fc7a680cf1eb53d761ee8d370e3a240438d89450512201c038809f1aae1c7c1ed837d08023bac6e88f4d1eba3d6a7bac54912493d767ae8d569ee712ac24b4f719ee23d0e06e80e31e853dc602b871d07a60f5c19f82b3059e04e46898783041e09447b7c7530f413db63d080ab0ea61dca7b0c71d1ec1027e7b18cbf013e323c0da8c611aea3d9638e835907da0f4a04fcf63197e06ac04f80990e3a05fc0cb8185033230b45ff803900f21d943a387af1ec632fc0d580a501321c747b283d707ba0fbc1718d569ec706ac38e81ad035e3d8a7b5c20f04a13d960d580bf1eca3da62d38dd09ecf0f546304f658e3a06f40dc8f6398c2323c7b0c0ef03053d7e7758dd11e9a3d6c7aec0cd17853d6e1718f5981563d5e3d68f558ff21daa7a9c71d019e0b8c3d687b30e861d3c3b5879501563d346e885a30b52079c0c28f5102fe323a43fcc8f197e3d447a6806f0e4615dc43f8171034a068c3c6804501221d3c24d87d90906101c25c8d9e9ea306140c38189185a2ffc7a7c04501193d3638d84cd09923d2e6d88f131b7d3d2638e80b5016e0f6a7a3c71d015e02c41ed4f4588020f5a7a1cf3f191d3d061218f109e7f1c740c14f3d86ae35d21eac3591ae90f4e1ea80bb07a53cee38e871b05a61a7c05e83d69e731c8438f871b07920bfc35c84d90d3d390e37584410b0e14c2720ce431c6618247204f3782d2063a796c6ed1e593cd616b83e29e6715543864f3181b2081a797c5090a493cb618983369e571b9c39987128e231b9c39987109e531b9c1c38716843308640164f2782361b9c18a8391066d3c8e0fb8f229e4b075c791c11d03453c86286857c9e3f077c1f24f1d871a1bac18a8123066d3c6e06c84009e331b9c38843ab8e3a0eaa78bc6e90bee1cbc2984f158a12148a10bc217075916ee20985ba9e27136c20984989e231bb41c48334957b2af4560cac10c6618e45614ac1959618d45604abd957a2aec31b8ab88e331cd438c4f0f8f321fe43d643ad8e3a0eb2786c4e11e1707442cf47b78ff21eda784c7cd1e0f1fc43c04f05862a0cd2781c0b90059086610b82190dc93c0627280c09dff071c2cf4efd8e6e1c6277dc6fd0e2d3be67758eec9def02b405a82069deb1b9c38c4ef38176081a778c71b0e3a296a777c2cd0d3916ee26d84928b6b16ec2da87309ddb2ed42bb8bba9dcf1bb412185fe947b1c6c38e8a3c8b431034773459d8b4202f42ce4eeb838e16f4774c4d70b453b9e2528ee589a6124a771c24b047200b2770c58b0e613b7e23e857a9dbb1b8c36a81c903960db276dc47d0afd3b6627684ff01813b5e07b817c95cb3b5c572855316313b5e2aa855715ad3b5637a870c9da7144c28a802c9da31c34767c6bf065119e633b867901553b3618783b307453b2e2c88ec98a1a15ea763c2dd0539) (ReplayFast.packedGroup 6 0x83c1628059067e09443ce874b0ede2f7c0368d71014602ac0638cc9193d35c638d84cb099e33966a48f131a8933265ef806d1dd6353c26880ab018a2e8a3d7c649081215dc24440a381463d8463781b9035a353c7758c9e814706ac6218fa1035e06f47a48c9f1f16353a005c09f0e3a0b3c0058ce5014606ac1eb83db06fa0d8469d871f08020f740d58099058201c402f8be3052e0b8c3d687af0e861d1c3d287651dd603647d580c11e92065c269818500f2001401c828d0c92308a051c09f19ca002c167805f0e3a028c0e28f5307ae0f6c1b08d3b17c60f7461684c501b20302051c2cf0e3e1c74051840107a60f5c1b081d31a760b040388be3052e03246b68c4709a2015c055876b0e861eb417286a31ae1028e1608071059e1c74136835707a60f6c1ee81d3039e028c6648c2d17a22f245ea8f77170d332664f8cc917463ddc6214c2d80e20a5c064800881471c6c05184cb09a2133c6168fc59e2636a2672c2cf013e1c7468d835719ca0f6a7e1c77f02653f062688eeb1a5d3efe06e80e31ef231aa7decc7f1e2632027ddc063000604ca7dcc07905c61d947bec7fb0f5d2d1626980c08017002c136809f0e3e1c745a281ab03a6073c0e581c508020f4c19f8c471efa34ea7dbcfb301553df67d28f7c9f5f3ebc0554fb58fee1dfa7d9c77f1f631fdc3b74f7d974e015c15d80cd18e63df40718faf8ee23e6e7838132968b0b3c7a2800b00be027c38f871d07ae0f6c06083dd08020d847cc8f9b05262d127d6c7530f692d165a28eeb1f573ea464481bd185d3ea60da81b918b52d165a28d3a977f001c22c4b459f4a131400484d5019a1c8438f826517262ec435c8bbf09a63be435186071689002615d871b05c63d6c3d6800900ae016c3a18c3f18a61e94789828d1f4f192462a4fa580de01c46354f9b842a011c39086dd0db61b6436580911f3a0cdc07c824d1e0610f42fb400b859e017c04f871f0e3a002c1eb83db07ba0d5c1b08f45080203047cc8f9b1a36311c69d8c73058206d403784c500ae3d6c7d1c0cd174d3e8663781b518853e7e63581b5187d3e6e69d8f9b19993e760ce8f4e9f370a5468d4f938faa1212633c7f90ef5002e39082ab013e02bc0d581d3039e072c0e28ce500e20b040058cc9186e319c6498ce1019e13447c08c07830a061c0468045180d002e04f8ce5058201c40e281cf03a606ac0058c9f1886353c2688f7717453e0602b8f809eef015c01a80cb1eab018c13fc0ab012f3d543ab400b813e0b3c0058ce5041a0b0403881c50396073c0e981ab017a1c84155805f0e3a1c6c36c86d1052a025c7bb835707a609a41ee82e30c4e1eb478987430f4a0a343248c5500ae30b204bc71b012e033c13f8f7319653e362a481389efb311c6b6805709a202aa7bbc71b188e015c13f8f731ac933960e281cb039e074c0d58d1718d630fc6978c9b057601bc02b84d1019e02ac3b587430f5a346c15d871d06ae0f4c1ee82e712531a8c699478d8fe21e3213fc2c100e21c6c265864912520a343d387470eda02ac0678c650aee32e2005c0271ef200ac00e8721059e0aac04f871f0e3a1c6c12e83d31e8e0f6c1ee8091011a02f40d581d3039e071424d818509321ae4005827f188630dc6178c5518b60a543248577125109fe38d8057185a19244a2864909961c6c13f829518ce338467285770d462d2213fcc9f18de2e8c6a780cb04fd002e0058c3e9e8b1c7c38e80af01a23d12616c2c100e2352466d8cb31b6e0a5406784d11eb5002e64d8d1718d634bc69380cf057601bc07184d10aee002a04fc721013e30b41558f5f1ec635d26cfc20d00e212e42558d9f1b7e010c20380169ee3180422f4f679f0e1e3a7b1c71d07d60d5c1e94f5f985a027c3908f5f1ec632fc7c282aa9ebf30b46748d13041601647c6871d1ebe355c1658d3700e20af47b88f6707b60f5c19f83eb04a21e743fb88fd0ede030426280aa9ecf34dc15e807100b21c740e98dd11e9a02ac3b7874b0f3a3dac19f8f669ee33d7c6ab8f85197e032c5e14f679eee0f4a7afcc2d013e1c847aec2d70555372615b80590e3a02ac7ad876f07ba1d2c1e9879d067e0942616cf93013e0a4c38e82a51a6e355c03882b5185a06ac0e981cf038a37446308cbf1e9a015c06780ab0ede1d2c3ce8dc91a263d6c7a1cf6b1e7b0f7419f83d29b9330b40d58f93013e34dc03882a51aae0ad40e98dd11e9a073c6308057038a32fc06780ab0ed61d0c3d6829305c61c741ee8f3d07a530b67c9809f054a355c69b82b500e20a4c38f871d185a06147a48c8f1b920b3c1ed83d706ae0d841ee840118c2015c0da8f5e9b9330b40c28f49191e34dc6ba8f43197e3d4c1f68f65017e31840aa81b51ee2372429e8f689e873e4c04f82a51aae2f0c0668d371a26083c02c8c2d030a3d2464780471f1a023c15a807105261c747ae83d307ba0b8c3d68743097212ac3a087a51b3e36fc1458037080e059400b4805900a1e62616cf931ece32fc7cc8c8f1efa0cfc5e18055013e0a946ab8d37056a30b43a1877b0f323dac689836118c23d0c7cac1b5026530b67be8f93013e0a946ab8bc3019a01547b38cbf1a6e0ad4149871d0dba1b443ab87ad00c63e54171803307ba30b41eb814f059e0dba7ccc1991e913df67b38cbf0e3a3df41e94f9580aa050c7bac0630066)) (q (ReplayFast.packedGroup 6 0x33343a380470f1202340c281709ffb1c6c50e4ff780163fdc67a4ffb8066018a7fcc1b5037a31a46858fd39fa63d227fbc09f0016028c1d88ff7192e0fb4390871f0d72343c35183e515293fde04f800b01460e8461d8057099601cc15d871d019e06bc055876b0e861eb468786a305ce0f747f9c38307a5214638e86dd0da207147a9836f07b5184e68186171b450e86428800b0742184c7f98d029feb1fec3b24f599eb20b927f9c00b013e1c6c7898d011fe3181c6874ef9819218567c58bd68c27027c42883a10e3618243098f131b75184e04f86170c1236b2308c33f1ed5183e38d8c691902185c7898c7e8743073c7b088510016027c1d08c690c1232321d0c09f1df2073c428800b0c2219247f88d0b1fd63404309860f0c920e82308c09f1df2192442886150c220e867f985790d8e0e847784ff38e362d2a7f8c71b0aee2d2a77cc1cf1ec23e94428809f01460aec005871d0e3633b463580590c2e34947898feb1686349c69784cb037215dc055876b0eda1dbc3a187470e961eb43c487d50f3a3be47f88251067e0f4c1ee82e70cea2d2a7f8c2930e36185c6928f131a4e132c0088015041605c42418cc5030a01dc5ed8fef81aa3fb6023808c9df3016426582bb01561db43a387d50ed61d0c3d68dc905ca005433a848890a3073c7b0809f01460aec005871b1df23c4c7f5885119da34bc6358d2709a221be0398b4300b2073c7f58d2f0e3a06e443780ab1eb61dbc1ee874b07a61e7419f825690df073c7f58d2f0aee06e4039805910de02ac5a1c0cd173d21be149807300b21db43b787470e961e243ea879d04ae094c19f8011002a3d1c0b88483030a126c03b809317b521460e78ef91fd63d8404f80a30576002c428886f0c923fa46348b431a153fa60388059041e3d14146879b1f631fec3d34b43813e002c0518ef9039e214443786490e361b6436885770c522d0a437c071039e3fac38d8f131ec232046818db70372083c2688dc9019a2ed2428c0711fd61c6c7898f6105760a4c14a829710de1a8c16f88511902340c6db81b900b23d142688f6c9f273ec43ce48518e36132c3248f931fd201647f688509fd3132c3248fe90e961e747a28d0e9fd31fbc3424f9380e22fdc6708d0b008e016406a80911e8a126c25c879b1b321d1c2038f9290df3fac7b082bb1fd2132c324867f0fde1d2c3ce886f1a162d2602c8f4490df1c8438f86b90e3621bc5a48f451fdb15dc6344fe9852e0a5414980711fd61c6c78982bb17e2340c66d8db700b23d1402384d10f361e743a3874b0f121dbc3f7867f050a3fa27f5c4e10b4d3fa638d8f131ec2320415d80d509aa02342d381851b6e13440dc80ab02de033c0708cb31f3a308a7c7c71b1f1e0a145bc4fcb8e3a1c6c7e58b769fcf06b40c480ab00f63f963b587f90ec53f7e06a84b91f9301240484f8f8e3a295a77cc00b1f92027c05182bb1df23e3c5ed8ced1a4a03242678b9f00623f8403382530eae00543a187c708b13e3e77c8f8f00161b4436c8631013e028c15d8fd11fbe0a5c49f4fdf9f922f5c5f68b871e8a133c7f04fd1819a03245c34ef980161b4436c8631039e3d84051809f1f4a3f7c77c8f8b89a63e2a77cc2bb0e363f8c7e880cf019a2e5c5c98bb51df219245a14fe38996133c6d14fd19f921c7438d8fd11a0231fc6d18f450c921e745298b430e9605ac7ed4fd19fc63d143d08fe10ea62ed43e78fd09fc71c7438d8c691a0619242048a53168611640b587558fa202ac3aa87749fc31e643d087430ea61d5c3e78bbe9fbf002c7e4809f01460aec6768d25173e133c06680d51fbe02fc7c58d27081211643e387cf0e861d4c3ab87a100ce00141294fdf839e3d846358fa500ba1c741ed80c1067e135c12b8d2f0f3a06e47eec74b1fb71dbc0554fd981561dac3b787430e961d5c3e58bbf977e019a7ebc0ab08b21dbc7eac7f70f953f2602c805b1a013d9665c8f651ad93d1610782528147002c7a28fc901453f4620484589f9f135c2d34fc99746032c64f8f6504f53e2e38d8f7281473d1404c80a3013e002c67882c500b2310c7e48d17041e2e8c0658c9f1f323e2c6378fcd84a2038c7cdcf9b0f3d3f2e1428a549f933d140e28c9f01962e8a7e3c71f0e3a1b74368836f08020f4a7d0c4090a92117a7a2c09f1ae2002c67882c500b23d140d581cb18de01bc7e34f458146002c678809f1f9e345c7a280bf1f923e847e54fc9841e0b1402c8fc91ec231bc6b882c500b21e743a5876f1f9a02aa7a2c00b19e2027c0518d17041e3f3c6b882c500b21c7438d86dd0db21b441eb83db06fa0cfc47e8f4506de09440608f610f3a31bc3a5876f015606e46a784e109ba18c46a28d490c2e1924529816b16853f3e0388d169f9735c416280591f8f02ac3b7874b0f3a345c1078fc89f171c7419f8f8b07a53e867e88fa119933e6464f40a3813e35c40058cf1058a016438e8bdf00da345c05183d31f8e3f2c66480ab07b602fc7e88c9f1f9e310c7d081bd1e92353c7e9c2010b453f460d681af18de3d846214fcf9ec231bc7e6c1b90b4e353a7e5c20f058a01643b7874b0f3a3f2612986091aa53f1e051871d07a62f7c0638c9f1f170fb469d40a3801633c468b820f17be027c6b882c500b20cfc128879d0e961dbc0518cc980da06ac0e280ab018e327a051ccf11a2e) (q (ReplayFast.packedGroup 6 0x3fb23d5cf8518dd1d463d580170fc61d4204bc09700c9410638f814502860ff281fc6b30d3540f638e83eb07a540ee3b980aaa07331dc7b08c4aa06f311c81acf6118e540ce184832aa05f40bc6c75031893235fa817c6a31b1540b61368d5a9ffb0f747fe8ef0a0571c6c38e8ffd145140a61c1836aa04f01647b58c6aa04b1e74128502387d631ca7fec71b1ffa0ecc5484f3b9e763bc2810cd5b04da09bc66882951a7d407e5a18d7ea03735fc2658d8ea033072c1ed501187260fea79dcf3b2022406480d501d806e019a80dc71b143a0e0c6395019a0221c6c1d98a91072631ca808c3b10e3640441d98a910e3e1c741c99018a0233d841d89010a0330ff40e081f902fd405e0e08f98a0231b2c36e86d90da21c8438d8a1d06da0dcc1c2826d04ca2e042fc8b790de22dbc31a870a9e771b2c36e86d10e360e941878309143a26d41bb8337066a3cec7bc8f6106d93cee36e86d10e3a31dc807901107ae073c1b78f3b04d6002a7b0c1c91ec1404e38e9012a02b1c74018803317ca3064809c0e903360602808c71b18e60df41c48958a01f0b4c806c2cb0145219643284009e73072c7b086dd0da21c6c38e82d701460b4c43283db07ae3ce41b74f9d81a23e72805c4b901211de63bc87fb0eb1402618483a4a00f31ac3248c80a00b142c3634eed9dda2e4a7dfcff31f7e0b5c13d50038db21b4438d8fff8c5a1a7a7fcc4d901813fde15a82b719d93fa627285a29f7f0b5c05182d30e3e1c6c38e8f3b080207141ed8f3984ca3ce434b4f8d80ae34bc6928fbf037a3e3279dc71d07a6099479d4fcb80ae3f4c15a8f591f9601ac5dd4fd380ae01ac5cf4fcb899a13245d88bfb1b450e8626684c907413e8e38e81cf06b20f6a7bcc0e91ef13e7e0578f4e90cb1c744324f8f996606bc62a4f4786120ca277cd003185e06b46194dad8356326c0d681af18d63d8461f4d0f851a32f6055874f0f4d1e963fc87a497f72d0c018806296ef1c6c6938f131a492ca638d84971686126c018807a951b1fdc3ce4a87826630fa3a9c7930e971fdc3ad474780b23fea30ac07119d90fb638d84cb099e0e866818f131a010b7e02b80ab1f6604e2051c00b013e1c7438d86d90da2028c15d83a105be1d4c6818c3b1df23c4c02b86311a02133c30a8ced00e20fb41e9833f0e8e325c0e28f53017e12640148f7918d206d407180ab0ede1d2c3bf813914ab15242d38d0a8e8f01c4267805705761c8438f81af0d72343c35186071f963d621f6c75300160b7c681809f01460e8430a8ced00e21c6c7898d01099e1b4436c86311df230ec3a387210e3e1c741ee83ed192e06bc00486b91a1e0a14351860714a9185638d8f131a02133c61d871d0dba1b441b78fc707a6071442883dd017e3fe46768c2d0c291d4e1d0809f01460aec005871d0e361b7436880591fe60dbc7e383d310a202fc5438f13093200a42018f79151a314c61f84cf0c2e3d143d087530f9e1162546c71b1e260f7468d8d6118e6133c0da8c2d1f162f8a543cff305be3592432c3d706fa0f6a3a3c3a1013e028c00587471fa630ea3a3c00b01460b7c368809f0e361b645438f130c621d1c390871f0d722a323a3c00b0da21b6438d809f01460b7c38e8bfb07a60cfc1d0886500ae2a1c789863100e20aec1078f6b0f361d1c3d3828d0e421c7c38d86b91e863e8c16e8dad0c2e2dda543c7210e3e1c6c36c86d11a061ae43148fa31b75219661f8d2700ae1c741e9833f013e0aec38d86d90da23c4c3188b29017e12646768d250052133c30b8f79150e219412b8f9f0f3a1d2c3b787ef01560b8433f4b298e363c4c38e83d703a62ca46764bfb97f632f26e4c0bd07b532f67f98d1a9653349469786170a922ca25fdc2df17f635940058bfb013e028c67a86d10db21c6c78986310576358430b8f8f1fd12fee03882df0742028c005809f0e421c7c38d86d90da20fb435c8629151a3f4c7d18cbd035e36ec0678dc91e26133c6d64b438e363c4c24b84ab17d92a3638d8d031a1e3c4c3518d010c0e2dda3a1c0cf019a2e5a16fc0a30016027c7fb8f47168619243a180cf05be0fb465e42df8e863fdc5a1820f013e192402c807301460aec390871f0e3a1c6c1e9833f1ed61e6c3a387a7051a0b6c16f86b915191d0e04f8b430c923ffc7a38ff7099601cc05182bb001637240d581af036a1d0c14b8cbd07da1c8438f871b0db21b4435c86291e860b745bb860917f63e646464f438e362a423a1c20f00b21c7414687a50f4e1d0c3a387ad0f363d0c1714ff38e3a0e4c7f94cbd8e421c7c38d86d90da21ae43148fa319793726107805905761c7438d8dc901560a543b7874b0f3a3dac19f834507a60e2419489b496873ffc7fb809f099601cc05182bb1686401464d8b9f00b206bc055876f0e961e743b587430eae018c0028d330c12094a802cf470e3a0fb47f95003835e06d46324fff9fee027c1d080a3001630fc3248fd29efb1e9c7be82e49fa71c8438f871b0db21b4435c862918be3e8e351860916ed3d1e1d08c4700160e847e38851017e071438e86d10dba0dbc1e98f47036a06f46398fd31ad93d1e00583a11f8e1c7436886dd06de0f4c1ee81c51e8e3fdc04f84cb00e6028c15d8d1b185a2f8c7cc8c7301c63bac6b685771f463ffa800c53d16153ffe10780591b9202ac14982950eda) (ReplayFast.packedGroup 6 0x32c03882bf026202ac3b5876f0ff21fdc3c7877f20e20f7c6b6826f1a9d04c60e68d2f00e202f405d871b0e3a428c6db8f13093236a4014840d099e06046cc8dd1030a00dc7c5869b17ee1acc82c82971a9d028683c8679038207340e581ab017a02ec05a80550e360cfc0508d0b1b0e32e40658d2f1ada01c415f826d19c200d41068f7700c61d5c3fc87c70e82428c6db8f13093236a4015840304d2005c300813108b5428e05e80bb0e36131c2658da91ba24286311869ea11f37443248db6814319e4050901799da19e483783a1039633e480b81ab00aa01c415f8f54a0df00c40198bd72026302a7e5c05520390e8638d83a0814302f405d871b0e3a3f2c05084c909a213347a68b770d3e1a6c3118da309322d0c3598029006235140c08297030a41627e5c1c10396015484787c70ff21d5c7e5803520de4284653506f9f9600d484787c70ff21d5c0e0805520de326c850c0cb00c5427e1638d36a0df423c3e587f70ede07040d5805500e20afc85080ab01961d0c1378c9ea09b192481f8cbe9f97423c3e587f70ede07040e581ab00aa3f2c136909919a2324c03882bf213d3f2e84787cb0fee1dbc0e081cb0356346c7e58071214233427e5c1cb20f2346c84787cd0fe21e043e587f70ede1f1c3fc87570ec60cfc0b18f3b038207340d580bd017602d438d821504d209ac8268d6500e619246ba869b0c461a848508ca720de34fc06582811f95428602a82bf1946427e06580aaa13b1c7c39086a10d72188c6928d45195e35f415f80cd212f0f7c173504d8e421b2c82681c1017a1c8c36c871b0e3a125c24c8f8b094a00a415685f70302093408d81a8a11f0cfc83c80bd017602d402a871b211e425c84d821504da09a46b286011e2612646b0840308b1426e05e80550e36336c7898499212a335a84ccd1b04da331284bd07900aa072c19f908f1ee202f438d90971a4e2ddc84a84989ee302f405d80b50e3635fc78984991afa00ac20185491ee209a284bc071211e41e40e081ab017a015438d82bf1eee32cc7898499195e4256201854908ad424e2a48a42a11f41e40b18f3b0382072c0d58073211e192468f8c9b058e346c13690919eee3312847c33f20f2015484790910c023e846ba862319ae09b46b04d7599d209b46ba5091817a02ec05a871b04d21a7c10a8ce8a11f01cc83c81c1039606ac05e80bb0e36424434f807300aa18047d086231afa32bc8478d24a123363c65f8d37211f0afc7bb50798cf2058c79d81c1039a072c7b081ab00aa30ec6198c4b18b6032c83b8c3f00e20afc055876b0ede1fe43fb87570f9641e419f908718aa192483a8c60a10f02f405d80b500aa1c6c789849918a600ac20182690c02116283ccf61039a316c83b81cb189619e461d8c3f057e070461980cb0356015403880ab0ee21fc43dd83bf07be311c1378c42a0eb02f405d80550e361a7c3118601177e314a33cc1c1039a072c7b081ab00aa41d433c8c331896316c06582c320ee41e4055876f0fee1e747b58c3e8cf3070433c9087211b032c3a18c9ea10f41d40d5908721170b0c7cd50899ed6326a7cdc0551f761f8c3d082510022001443f4679a0ea07340d58055210e0b0c7cd86791f761f8c3d08f6b1a5d3eee02a875f0f063eea7cdd087058641d40e081ab00aa032c0628bd12026300c64d80df1f363daa33cd087058641d40d580bd0176015438d86790fe21dc43cf825104ae003430080ab0d3e420e2688f4c8cf3421c16190751ec2072c36e86d1049e0dcc0b18f3b038206ac05e80bb00aa1c6c84490831052422c17a869b144232fc33a86791f273e4c12b508b8e3a272447c82851935422683a8f6103961b74368824f06e627fa843d0751ec2072c36e86d1049e0dcc0e081cd00aa40546538d870196018c3ae87f1210627fa842ccb31e2632ba841c7950f0206ac02a871d026604dc06e8591030206140f2508181560efc83fc77120f71fc43dd50718356015438e813303c603748385075a0ea41ea83ed03f18c141ee7b0907b179200c40e68c5b20ee072c62582c3038230cc06581ab00aa41e47aa507b9ec2073462d90770396312c16181c11866032c0d5805520f202ac3b587f90eae404c7fd8c00a0f301c461f50778e3613242668c551e26314a83ac1c1039601541a39015194e032c03187570eb21fe43fd876b0ef61d948379073857a347a838c185030141be0e581c1194e032c0e68d870356015438d906f1832037c09a85491afa3c4c6bf8073099202aa837c1cb0382329c06581cd1b0e06ac05e80550e3a404c0748be5030201b40c280ab099213345948d7ea0db34fc1a38c42a0331c741659018a0d73ed43c550699ffa28a23a7c01701561d3c3a25067991e0e7c69b5065893235223bac77508ba1f463df87d09fcb3f9405550638eda02aa083c03300aa032c0c380650ef2041a80bc0cb018a325c80b8bd6a0c3345c1cf8d3ea0bf06140c4904317c541763a981e2a0b70e7c0b7505980aa031403c806520af1d2c3b3505581c604ca829c50d0b2215f2828c59116ad413e38e81cb167f0b2c1eb4ab9967e11f455c504b80e20a2a346c68d0db21b44825504d8e461c7400d804b008e06040c181c10351412e26a8626a093153c0ac50479ec21b7436881571ef20db2822c055019606bc0f181331f6a1e4a821c0d3054a)))) (q (q (ReplayFast.packedGroup 6 0x30b46c7890320da033482f4903817a1c6c05d869b0d3e1b64368871d0c5a3c4c6bf8577144e29e417a8903050a347a616c0a118ee42c402a871b058a422412987a10fc61f3c85a8d7f0aee29e43248d1e87eb028463b806f216206ac057805503de0fd483680cd056e417c6c784d11eb60a4c68f8c2d052a2f947f68cd0a0bf0adc05e80bb0e361a7c34d86010d42094c666cf0f05cd1dee05d812f00ca0f8409880a110a23194666905f017a02ec02a871b19460fac64f80cd0ef632fc34f869b0c021a8417387b10fee1e747a28c9a8ef719cc05143e180ca04bc05080bb0ef642cc1f08c7710a23192859c1c703a6329a1f0c0bb025e01943bd903d07ba04c466690732162015485982530f421f8c3e790b51afe13241f050b5817a1c6c78984991afa100c2a484cd08bd42ce05e80bb0e36180434f8d8f211318246c543e180de06ac02a8773015603341f04fcda16206ac02a90731f9933360988065025e02ec38e885107a60cfc666905f857a326a666c0550356333281ecd8710a232e23bdc13100ca04bc05086dd0da20ec41b9877b190a3dfc1a390258e3a27247e3c39f1a5d3dfe1a382c3035601540e38ccd999a41526b4c293051533363c087f10f3e4222642cc89038e31923bdc3470ef602844fe853d0a9232142378c7e98171fdc812477b876204bc050858f03aa27fc30a8169113607c4505859113f9185638e89c88263019409780a101761b74368871b0e3a31a464b8851038e0dcc67c8d0b0262116c2bb8d031e2634042a48ced073e290a22dc71d13fe0ecc523413180ca325c05d812f10a233e40508c690e3a33b41cf81f314590196098806508b61dec30a833f207a33d230ac77b0262019422d81d31a160e8430a80a118d2032c0d580bd0176015438d90550f021fc43b880ab19da0b0481f8d128ef701940eb812f1fe63f1a22dc71f0e3a116c19f83d303ae1dec7f984008ef7116c19f81d3019602840d58055207a31cc6b680e3181633341f687570ff21dec09a85490a7a35842378d6898170284639806f019606ac05e805520be346c0f18f7f057a1e5405587f1099213343b48b291ac90fb602a90a480cb04c406580a1035601541f68c0b202e42cc63b8d3f01c64154822877b030a06243fc8be50eae0194821803519a142ce0d583ed1816032c8454c0b87da028409881ab00aa31a467c90550efe1fdc3dc8ced057e25861cf83ba87db075c09780a103aa04c4065805507da31a467c806f068642d45eb90b3030a061c6058f9f052633b415f839f12c2410c66090bb806a083485cc28b0f521fdc3ad806492c302846348cf919da0e7c6058cf50e3e1c8438e83ff05560ccc1958960a16f1d2c3d850b3814231a406581ab216542d60508c69019606ac0c490b39a0e42be1cf8cec9a0f038c03790a702dd0fb60eb80cb0356015438f83471ab60fb40c28d0703c60ffc3c987f70eb6019401a827119a10fb61a390ae82631c741ee8131067e0f4c1f683471a0e42be85880a118ee038c03781d7025e075406580bd00aa1c6c85980650eae1fe43a08017080612642ce8d7f0b5242ba859c0af005e00c401b8be5215a35e2857c0a118ee01bc06581ab00aa01943ab875b0ff21fdc3a08793002e079420390af1af142c61078d1ea15f02bc0c3818918322f9402290ad8972023a683c0cb0356061468381e50f261fdc3ad90aa9a0f075c050871d067e0f4c0978d0703a942ae06590a980aa01aa853c7890ff61e44846c1e51a0f16a42ce43ed87ba1c74098833f07a6032c0eb80a1035601543918c6919f201bc07183b319ea0fb40c281a302de04740a9878b0f1228dc68387f70ff61dfc3c881350aa207921f6c0a118d202bc38e88a1030e06240ef8c0b17ae293402284f1011d04c6065812f014206ac02a813108b631a403790550ef61e043fc87f10eae1dc41f680ab211a3304852c03500c54236065805500c600c45eb90431fee33c21f6c0bd01761b7436c86d10e360fb41d08d131a161a7c0e9837319f227fc7fe847f1a063c4c316501781960adc7cd46798d3e355a098c13108b701540d5845b20aa1dec3fc87570f021fc43cf80cb035602f405d80550e363e6c03182bd058a001412a86010d3e34da22dc0cb014206ac7cd82bd18d504c639181d7014206940c280cb025e06ac02a8c6900de038c82a87810efe1fc43fb87710f1605bc0b881311f16340a098c06f03561b7436885771a16074c1b98cf91ffa0ed423f80aa8143073433c80a1202e342a050c0bd01761c6c098845b0142132426884cd1e9a1a7c34d90798c463f0e6d18fb789e6125a22dc07100da01cc5ed82819f16349a050c0a120f207040e581ab00aa0a0468f8c9b01963edc055876f08b61fdc0018fc29f6f02f405d871b058e0ae469b887fa07e345a22dc1c11936032c04b428188b6028483c81cb035601541408003202a04cc15f8fb68503116c05090790356015438e82810302037443f445b8382032c3a180c508b6327a140c1c1050242340e582810f8e41c60d5904d80aa3d523e3c2bf056a34fa140c1cb035602f405d80550e360a0422d809701560afc160903f1b1d025e02a809688b7058c79d81c1017a02ec38d80cb17a23e2c8268cb2850306140b18f3b03560154062905905023d52098c0a120f207040e681cb035601546c38cb91a5e) (q (ReplayFast.packedGroup 6 0xf7c7df8c7700ea06240d282ad11013efe05e83df1b1e3efc26584cf203d3efe0508fa5035601547ac406b8e3e1c8403586b88eb73f8c6d884c71b7d04c66c381d1189501ae09880a100ca3e940d5805500d63efc15a82970eb6074c5fb90a91f161d5c6db87f9214640b63b580aa8eb742a40358fbf052e0ad403280bd01761c6c34f86a103ae02847d281ab00aa1d5c3ad87f90fee1dac3d880ab213a425c2638be51fa73e2c6bf4fbf82621a8469781d303a23d5c68f8c3f212e42dc7e94b29800a019a035c6a11f7e3d5c02a82e50f6a01ac3f1875e91f70f7c1cf88fa8263019405e80bb0e3604c426884c9099a3d3483c869e82631a8438f87210d7202840328fa5035601540988f5701562ca43b587f90f5a425c8164f578f8e0ae468f4b2981563d643b587f90f5a425c68f829519a104c67f9813087c33d5c0554131839e075c38f871d08020f4c19f8131056a346a098c0a100ca3e940d5805501561dac3b787f90fee1d5c3e5877f20ea41546394065814206ac05e80bb00aa1c6c09883e1039e070c594869b0d4241cc0328c69192e33e468583a100de032c055876b0ff21eb4842909719e1421605e871b017640fc594406596520f840e1813100aa01948428cb9019642c46a783df20be083c69750b1817a1c6c05d903ea10b41cc05e80bb0e362ca434f860107c2070c05081ab00aa421463280cb1f7a3e94635820f07e93ef638d84c9099a3ef2842d073017a02ec38d8b290d3e180434d83e1038606ac02a806f216242f485f83f50992133484250bf819a1acc64f50bd841e326a858c06f00ca41cc05e80bb0e362ca434f86010d3606ac02a86d90da2032c31684551e2642c4002820f16ee13247aa50b18d420fd412984c90f321fe435987ad212e35227abcf5705cd019683980bd01761c6c594869f0c020f840e181cf026201940d580552072329c8588d8700de032c1fa90b58e3613242668d7f21173c4c6be507387c2073c84582c320e5422e1f081cf19f20afc6764b2987c2073c5948ccd999a0b141638cf8999b344c1618d8e965333341f081c3039e04c45948d13197e363c6e88d370142323c03781ab00aa3d34055876d0ff61e9c3c480bd015e1c6c1cf820f05160a4c7a8816f02e6000c2bb8dbf092e126c7f390899f162ffa594cccd07c2073c09880a10e362ca46858d87191234bc1cf90890996133c7e2cfc51b6d4226697820f0142322403781ab017a015438d80ab0eda1dbc3fd87f70f4e1f2c14886491b6e3c4c24c8da90806409a840c3df14f541f62bb8d489653134466680a1035602f402a871b16523cec7d28c6b200e02ac3248f1309321dbc3078c7f08061fdc67ec7cb08b12ca61f081c31652326c2688ccd0356015403780ab0ede1fdc3e58b2919fa1dc43f887e120fa42042bb8d26a10306ac2cc85ab1a4a41fe2378d2aa0fb134466681ab00aa01bc055876f0fee1f2c5948cfd0ee21fc43f0876d0ff61f541f081cf0db21b4438e84550c6240f467c8d030aee10242448a470b362d1c2e79077873a151c2a086c6a07b185c812cd270aee2d1a67ec0bd00aa1c6c23a8499080633b48138b769653134466681ab00aa01bc05587710fe21eec3b787f70f3a1f2c3b587f90ec60f840e181cf017a1c6c8128f13092e126424d8403081a3e2c81e8cfd20ee2fb40c48b2899fb01bc67e8bd7006e062403d507780aa41b630b8f44a07b015464b8caf204f185c22c502583561c6c812877b1afd409638d871d073e291c1e08a5b0aee15d43238d0306930d247bfc3410d8d317e38d871d18be329a7b6c649148933361f081c3039e04c4050871b0e3a032c0628c65194e32e465f8bd11f16326c62fccb3073e19242bb8a4487c301941f08c3e87eb3db412943e180ca04c462d907718760f840508c2f00de06ac05e80bb00aa1c6c15e83f518c21a7c34d860104a61e843f1877301562fee06686b318850fd60328c3b057a04c462d9077014230bc38d83f518aa1dee2bb86158c922d2a1fac3e1014230bc03781ab017a015438d8f130932314c201840d0c2e313c01b84590f921f2c3fd87f70e8a1dbc00b80ab01c2032c6008c33029e311a098c06503a230ec0e98c4b038e30cc36e86d106e602f405d871b02620f7c7fe845b188641f41f080a1185e01bc16180cb035602f402a83f50f421f8c3b9875f015611fc2678bfb18a90fd616182530c12317a098c06503a230ec1f080a1185e01bc0e98c4b0586071c61980cb035602f405d80550e3604c412986010d3e318430b8c531e26315426580ab0eda1fec3d38c3f073e192414843e1841e30fa098c1d100ca02846178c3b03a6312c16181ab0f3a1fdc3dc8c3f073e0ef2032c6dd0da204bc032813107c20fd41d8834706e61dec6669025018a3dfc1d8812f014207541a382c300aa18541cf83bf04a2082c68b8cc517b6410c0f789ce877f06ac1df502583563fb61a3908a9f9b1c6c26584cf21093336032813107c20fd41a3812f0dba1b441d883730ef633348128f7f868e3dfc3bd4d5b873e2722666c05505860d1c0668a790ef601bc05081ab0c2a419c2689080985b41fc0554a79817a02ec38d869f0d3618043508903999a095a3bdc2c3014206ac81383bf8f3a1fdc3dc83be87eb02843bd8c7700ca329c09890b1025e02ec859903d07c201547e68d5b07ea) (ReplayFast.packedGroup 6 0x1b6c00f8403083a3f8c1cf900b20ce2f8c0e3907497c70e7c38d871d17c6074483ac6791b6d2f8e1cf80a107621c6c38e81d517c619e462a4be3873e02847d281ab00aa02ac3b687fb0faa1e9c3c480e302de061480f8be317a232cc839c649051e01dc2424be3801201940d58be2a0cf0e7c0048065035637440e381d1197e31845f18d07030a407a805c39f2016070c832c71d148e290c2bb854918a940c6050902f9e76401c647500b876206ac057900b030a407c817818918be32fa817cbf117fe15dc810c6490911407e05790aca0170e7c391871d02de004414582931142402c0d24fe38db211545f486db083a007c0508fa51e9a06ac02a8f431f6e02ac3b887f10fc21dbc3fb877f0ed61fe43c780af0e361c7469b8c6b1a4e3f0c64d8fcd0972023c0c28fd91a5e15dc5a5859b148e191483b4fd9814231ac0d580551fb13f3664d80a118d606ac02a872317b606940c48fcd1a5e3f660e88c3f20aa341c1d981e29f9b15dc4624fc38356070c0e38c3f1a5e15242bb859a9f6f0afc84f4be99e9a3d0c0508fa5035602f402a871b092e12947c5849b17d234dc69182c71f8202aa5f4cf4d01423e940d58055057e02ac7db8fc118f62fa41cf80311f863f9c0e18caa9f871c748498c4e9f831dac3fc87571f953ede0508fa51e9a06ac02a82bf01561dac3fc87571f6e071c7dfd01d1b313ede0508fa51e9a06ac02a82bf01561dac3fc87571f6e40746554fb7857e3d340508fa500aa3edc0e88c891b323efc5fb4fb7857e0ec47a680a11f4a01540ea8fb7189e2f246178fbf806e3f9a7dbc0a100ca3e947a681ab00aa0afc055876b0ff21d5c0048be31ee3407463d4be3873e341c0c4826f17c53d367a18455014206ac26784cd0eb6323c69b809f1ba23e2c6c781c703a22ffc1cf8cbf18c206246834f43a16200226a9c71b207d1dee24c8d268eeb42cc6c381c519711d567b18d6c80d73d8c623400980ca02840d580bd0176015438d800918de01ac69f81cf03a6002c6218d4f0d3e120407186011a8a13342a481351e121172035c065001202f405d871b00d635c46ab869b090235142638fb71a9101ae03280091a2e0284637839f017a02ec38d871d00d635147898d490902355c33cc64914b5120638d90a086970afc1cf8013002a05d4240829080d702847d280091a2e0afc0d5805501561dbc3fb87cb017a1c6c6a9806b08b2100c204906480d702f405d871b0c02181c33c4009814201947d281ab017a02ec38d80090d3e1a6c30086230d420d2c15c806b0386071c3aa854b01423e9415c81ab00aa02ac3b687fb0f1202f463f8da91a4a314c1cf80e302ea3d642bb82971686368a3aac0bd0e361d546d484c91f851d5605e871b099a131c7db8db680d70d2c15c80bd0e3602ec004869b00ca1a7c311860100d602847d281ab195e152c2638fb71965152e02a8fd88697002403280bd01761c6c34f86230c0201ac0508fa503560154859834b1936329c6578cb9056a073c2668c33015615243ba434b80d642cc0048065017a02ec38d869f0c4618040508fa5035601540e181c518963d5c6be8d870a9213343aa845c801301ac05080651f4a015438d800b1eae1dec1a5806500163d5c03580a10e3e1c742a58c850012319464d83ff1aeb0e7c5164c8589963dc2004c0a100ca3e940058f570356015405587710fe21eec1a583bd0ed61fe43ab81c300d6152c00490a5213100260508fa503560e7c79d82850011152e05080651f4a06ac02a8cbf1a6e071c6e88f4d01561dac3fc87ad1aea0a54171434b80ca002c7ab806b01423e940d580bd00aa1c6c7a1834b191e32fc83381c3038e31846e880e31e9a02ac3b6876f0ff61fdc3c487cb02ea15dc6df8f13093242546d8434b80aa0284032806b00163d5c7a18fa5035602f438d8fbf0a9619243238f7101561dbc3fb87cb069631946428c8103863c4c24c8c2f212a31fa7b8c71b1f9a13447b8434b873e1c74523806b014201947d281ab00aa02ac3b787710fee1fc43e587bb07820cfc7e081c306960d0c2868a429f831c8438e8ca304da324c155829512010d2e032908718a90d0e1a583430d8d152e7d281ab0e3a326c6358fc10386071c0558c3f1a5e1db43b7877101c61fec3fb87f10f121dfc3f0854316ee152409c83b31485150e07185770c8a05d42cd839d0a96150c3634fbf9f4a06ac38d8f3b1ffa0cfc7df8c9b1f82070c0e38c3f1a5e038c16f8549169615dc5bb4fbf873e3bc27b8c4cf038e3f127adcf131b6d3d0e7d2871b0ef742cc6538c771b1e347c6c381c31896038c3bd8929835642d4055876f0fee1f2c38d8d7f1ee23c4c19f8d7d0a920b7a33bcd1f01423e9405e80550e3600d41068017051a100c324903080d7019405e80bb0e3601ac34d800b1f7e19dc1ef902e8cef01ac03280bd0e3602ec34d800b0e3e075c1ff8fbf12523d5c0508fa503560154390871d1e8619dc6478d3720ce23ec5138a29055a3d6c23f8f8b1b7d19de0508fa50356015433b4f4381423e940d580551b1e19de7ad871b0cee2a42494c0bd0e3602ec34d902f05ba3d0c16e871d145a02f438d80bb0d360284833828512513efe38f81d700ca02f438d80bb00d61a6c00583ff1f7e2a541ef90211a3d3efe03280bd0e3602ec035869b00163d5c38f81d707fe02843918721152a))) (q (ReplayFast.packedGroup 6 0x132c69b47af8eea07440e987af1652301e7db907296531dd40e981d10f5e05a40c2806b001202847d281ab015e015438d80ab0ed61db43b787f90ff61fdc3ab878f0f121e9c3ea877f184e2fa47898b29197e42cc659834b0c921214147849b00ee0a4c0498bd09653059c0b4818503a2074c035800901423e940d58055030e06246038bd520aa14342ce85a903d2307c59486470c920d0c6bf4b2981423e9402a8b290521307e19f8d8f0cee3ff43258342980f30045e49043180d2fa60c28caf030e062460f8bed20863e7c5f48cd6984f02847d281ab00aa02ac3b787f70efe1dac3fc878f00d6002468f8b77193630fc7e6904321211ebe0c2806b001202840328fa5035602f405d8481195e314c6928d7d03120afc5f690431eee335a3bac06b001202840328fa50356015438e813112521dd40ea8c27013e0b04055876b0ede1fe43fb878f0efe1ebc6a98c5b189e32e26a9c7af00ca01ac09880a10eea0754613809f058200244948fa503561c6c2bb8d531e2632cc7c08c549aa701ac0508fa5035632bc7c08c528f5f02840328fa5001201ac49481ab00aa04c43ba81d5184e027c16080ab0eda1fec3d3871b030a05a46a987af1b51354e0b48185014201947d2800900d624a40d5805502621dd40ea8c27013e0b04055876f0fee1f2c3b687fb0f4e1c6c2bb8d531e2632cc62a81870312308c5f890431f3e0a4c7f14d538aee02f46578da3188f06245a14c278012019405081d51ec601ac05e80bb090235823bac065001201ac494813101423e940d58055039e05941cf82bf01561dd43b687fb0f1205bc00180a11f4a41c2494c0bd01761c6c6a990831b52428c7ad4775830a01ac09881cf02ca0afc1cf80a11f4a06ac02a871b01561db43b887fb0fe21e9c3dd8f430eea36a46e887af99723c4c0c381891b6e309c5fb86491f3e0a4c147477582ca0afc1cf871b0aee19dc1de8775195e3c4c62f47758e461c7c38e818703be29342e2814d028e305233bc71b1e95059638d8d7d1b0e3c4c2bb8d7e82632ddc2bb8d2e80d702847d281ab00aa3d0c7a6806b191e31ac7e182c1015503963248d7e80d70594035871d148e0594035813101ca06ac33b877503a642cc6838c4a8eeb05940988f4d1e8602847d281ab00aa075404f877501560b0483380e3187d1dd633b81650f5d19de0b281311e9a3d0c0b3867703a6419c6234165826203947a1871b03ae07143ba8d1f1b1e24a462585491afe19242bb8b0a80d7059409880e51e9a3d0c0508fa50356015479e806b015641d40ea901f013d01ae09880e5001202840328fa503561db43fd878902e2038c0358c4a9e7b059409880e51e9a3d0c0508fa5035601540b68f3d0156419c83ac1d320e7347c1608d8ea0cf02840d580bd00aa1c6c0ea809f058230fc69785490aee2f54693878109321fc420187cd08ad3cf607281ab0ed61fe43c787af211a42ca3d7c76f0fee1dfc3b587f90f1e04c40048065014206ac02a871d03aa3d8c65187af189f078c79e90548f5f04c405e871b18b615dc62a84991f821034627413181ca3d347a180a11f4a06ac02a812f039e04c468f8d8f058202ac3b687fb0faa24a43d78d7e925302847d28f4d035601540728f431b1e347c16080ab017a1c6c24c8fc1081a35e20b2c0e51e8602840328fa500aa1c6c0b4816520ce075c0e181c50eea312c68f8d8f0a920b0458586491251419e33b81d31e8619dc04f81cf188e407e160900b987e34bc668c5491621311e33b81cf001201947b18f4d01423e940d5805501561dbc3fb877f188e2f542a48d6c8cef06140728f4d1e8600240508fa50356015468f8d8f194e0b040c38189015630645f2876d20863e7c3fd8cd105261d143d386769fc702847d2828b051e08346748ce10c92426a7e1cf43014202f438d903109323f042068c7a9ad3126c24b4cc59936061c6074c378c8e0d0a603cc3f179230dc7cf8be9841a35a25eac055026903960508fa51e9a06ac02a8f431f6e02ac3b887f10fc21dbc3fb877f0eda1fec3ea87890ed61fe43c7871d17d240c45ea8d371a4e10247e18c9b1f9a301c7ec8d2f0aee122452381710b3619141ce80e50a8e1b1a603c76b0ff21d5c0048055030a410c8528cc497ab3d0c5f4903101423e947a681ab00aa3edc055876d0ff61e9c1cf8c0705160a4c5ea4c079e8602847d28f4d035601547db8be381561dac3fc875716512f565f18f4317d240c41cf80a100ca3e947a681ab00aa3d0c7db80ab0eda1fec3c4876b0ff21d5c00480af04d6019c0018031006a05bc6498c0717a92f8e7a18be920620e7c0508fa51e9a06ac02a8fb701561db43fd87d50f4e1e2405781c3038e2f8c8328d9918b637446db840701c619240b7828f090a0614149849b00ee024c5fb4be3838e070c7a18be920620e7c0508fa51e9a06ac02a8fb701561db43fd878917c60134024906518b6309c5fb80e3031605ba5f1c1c703863d0c5f49031073e02847d28f4d035601547db80ab0eda1fec3d38be304120a44847839f20c92f8e0e381c31e862fa4818839f20ca3d0c5f49031073e06ac0508fa51e9a01547db80ab0eda1fec3c480b517c600b406e816f030a407c3ea87a720ce36dc5fb840920e52f8e7a18be9206202847d28f4d035601547db80ab0eda1fec3ea87a70f12115436c871b0e3a) (q (ReplayFast.packedGroup 6 0x1a7c78986a10d6618046818d49019a0adc48140e580ba01942bb816d02d205ac037800900aa1c6c22a84cd01ca13640b387511afe031401884970932126c201807b0ece1d943fb87fb0e921db400b82870155059e26c86d90da21c6c38e82d307b61a7c1b0862c81cb0174004871b09b2349c68f849705a61a6c050c4fb018101961cf8065026101ae30083f480cb0e7c2bb816902d601bc00480550e36133403280d909b2349c1408497018a00c4060849b00f60acc7f24065899a15dc03780550e3613646938c9b0502125c065803109363f9c15982b910fd002638d80bb017a028400480cd018a01946378bcd1f1640fc8184065801203140668065017a02ec38d871d00d607140e380e51686059c147834b0a86361c6db8dd1073e3db22a1c1670e3a291c1a580bb017a019400480cd01ca0a3c0b380c5168601ac0e281c30e360e7c6258d8f1afe19242a190011b05150e03581c501ca0d2c1cf846f1af90d2e072816700d6071c0e18d25187e34bc588853d20fd0a3e38d869b09021acc6a241678012031405e80e5168601ac0e381c503861c740b281310a860e7c0b38db7051e36d429e8a42851f039405e8009018a2d0c0b3846f1b45059e072806b038e02ec05e8009019a03140b38677026207140b2839f03861b74368871b0e3a15dc3248da908de370c51e81f303ea28a45248ffd0aaa0db41c38a5882cf1c6c147869a81cb01ac0e381c503860024062871d0696059c8058c4f01c91ebe6e8854918c1039638d8d871896363c5f285491f160394585416780d6071c0e181c50012031406682810a861d441cf89290f5e15dc0b38d4e925324a4518cf8b17ed24a638e90928f5f41946db416780ca0024062806b038e0a040e28751073e070c2a180e30696026c0508fa5081215dc6e8864902ce09ac67047519b0e2f942bb8fd28a871dd47c58bc8850334bc5ed857705010d2e03581c70386071400480cd017a02ec38d871d0d362fec1a586b320c2353c2a48a388697002406680bd0e3602ec34d806b038e0314147c6b317be353c7c5907c80d7002406680cb00ca327c0358f63194501ae00480cb018a2f447c58cb3193601ac65f86490e361c74653828f073e101c5228cab08f612e4518428f8012032c0628bd11f1632cc0328c9b00d632fc32480cd193e026c0508fa5194e317c1cf8cb903a230cc071816704d6324a0b3c055006a08343a8829080d7002406580bd01761c6c85f869a8013019405080bd01761c6c035800918fe3c4c2409030801301ac00480a100ca3e940d580bd017601540b3828f038607140e38c85125202ac3b687710ff61fc43c487a70faa1f8459484810e362ca478985430f5e0d2c0718175073e2fa630a8d7e8f5f31843d78d8e8a871c6c68f8b77187e34bc69b854316952ca66298d251afa1ebe071839f02e90a3e0b3806b014201947d281ab017a02ec02a871b0e3a0a3c0e981d1190a3d0c5f487af1e262ca460f87890ff61db462380aa983f05c40b980e3073e312a594c0bb017a019403581d3190a02847d281ab00aa2ca460f80aa97d33d0c14781d302ce01ac05e871b0e3a06146138be9186e3c4c623cc4f203530de6578c470eb52fa60c28c271e8602ec05e806500d60a3c0e98c8503a2059c00480a11f4a06ac05780550e3602ac3b5876d0ff21fec3ab87890f4e1f5461b8be91e260d2c0718175073e35fc66d90208697312c62a834b20412fa66be839f17d1309e7a180bb017a0194035828f03a632140e88b29184d0a3e032828f1e8602ec05e806b190a027c16080091ec6346a147cf4300ca0024035892902ce02847d281ab00aa02ac1478f63013e335c68d871b1e2602847d281ab00aa02ac3b687fb0faa1dac3fc875702ce33a48108d6499d3015466dc00700cd335e0358d60851f1dc43f887e10eda1fec3ea87a70f123e940d5871b03aa0a3c0b981710026335c1cf8d7d1b1e3c4c8108d7e99af1dc43f887e11a4a326c69785990b5641fa147c1ab015e1c6c0c2828f186e33146be8ca71e26061c0c48d7f18322f943248045090e126c0474cc58e3a313e1cf8a46986f32fc6c78f51073e0a4c0ba801105150a3e64d8cc51a5e16640ef904114f5059e0358009014201947d281ab017a02ec02a871b02ce070c0e281c702ca3214098892901561dc43f887bb1e860a3c78986770eea0e7c33c8db70aea3bc461b83c08cf30e7c38d871d0cf11dd662d857718a919de6e885770ced0a3e1378d6082cf01ac03281ab017a02ec38d877503a607440b38c85189e335c3d78f130902406c1cf8cdb1a0e0a3a66dcc61099631523d7c1d103a601ac0508fa5035632bc85387ae99af34942408b28990b321415f82c11afa12046c74c859a3e34942408fb6989f059c3ba81d103a601ac05080651f4a06ac05e80bb00aa1c6c055876d0ff61e243d387af1e26120460f8c4f02de004407182911f4e3182627c77502ce307c3b587f90f1e074c0d5839f211a329a60fc76f0fee1dfc3b587f90f1e074c68f8fd919351ebe6298d251afa038c82d41678f5e3d0c0b3828f990a32fa0b3c06b165202a40b48185001202847d280bd015e01540c3818902ce132c5a18c2317e2410c7cf8cdb052642ea0b3c1890152059c0b4871b0e3a19dc7a88bff08fe11dc14982a514620a3c6748d9f0f521fdc3a44b2996ee) (ReplayFast.packedGroup 6 0xd2e0728db70696150c6c346459a161d54005454380ca039405180090e3a0b2c3a483d6869701940728dd10cf234ba0b2c6450d8d04c637d86c681cb019400480e5026205942a1834b018a1d44167828700150d2e098806501ca05942a186470582420c0dc806f00aa1c6c055876b0ff21d8c3b9800b1a7e0d2c3a84281852e0a023b9c0e502ca182e00482c9050d150e0dc806f073e1dd416485430e361dd405f849908060b2415f8f1321060154390871d0156182c3b787710ee61fdc3f887e30f961eec3f983bd1f160ab4480882d0d061ed416e8d44905b1c74390871b14b61c7c33a86b914bd1ed602a84588eeb017c38d800909a6125c346c4f50181182e84182bf00aa02ac3b587f90ec6355c38d908906970a5c26982819ad20d0a0b2c13101ca01941a5828102ca03143a882cb0a85059603280e502620d2c140871b017e126420182b3210606e4037805501561dbc3fb87cb201a0194323805502ca409c67c42818e363c4c1d8839f05aa1b4436c86310e361c741408a5714b619d41778a5e85031b4436c86310502344a1a5c0e500120d2c1438542869704c4032834b0e360394789860b0d1a420c03781b90c8e0b0402a80ab0ede1fdc3ce906d014633e2346c0a31af9182e0728009050f1c6c143434b80ca0394098839f0c161c7438d8a5b0da23c4c36c863114ae19d452f800909a60d2a305cd130da21c6c78986d90c621c6c7898281850236c2143c4d301b60a1c24c42818e3a295c3068dd482630194004871d0502182c0988d1f059e0f6c1eb800b067e0d841ee8f85187e326c0718549208a05a45214647813e363a305c0651a6e33b416287b48aeb03347aa45439f1623ea140c0e500ca420c0dc806f00aa0a047db80ab0b423f046914281818a0a021a4c4d309310d0e018807c81cb15dc0728a3d0aee349c07282b300ca36fc2ba9083037201bc02a871b0e3a0e7c52d864706920b246a480cd01561dc43f887bb07820ef41ef8cb31aca0d0c0a48774869301942bb8dbf1a4e0e7c07282b3210606e403780551a06083c1a480ab019632cc2a1834716161dd22a1c0550782302c3dc43498aee340c38d871d073e296c323857503721dc43f887bb06920f02072c0650aee36fc2ba9083037201bc00480550e3a349c160854301ca35fc1ed833f0cee02ac3b6876f0ee21fec3fb87f10f4e1dfc3ce87bb0c1624a233bc0cb019a19dc65940e59a4e1c741cf882d0182036c072454380ca15dc6df8d270582420c0dc806f00aa13542a180ab019603346598d491f0a35fc1cf8a4909aa368c38e868d1b76181c52b454380ca15dc6df8d27058206e400480550e3a1dbc3fb877f0f3a29646bf83db067e150c3058d0294b31dcc3f187f31b7e0b04841839f14b12c2e0a48d6494b313546d18dbf14921a8434186071b75292638d871d14b61b643688a5f0cea189c52b4a3da01e35fa494c2c100121c7468189291afe0f6c19f85429253340c10782c1037201bc1cf82910782191c1a4454380aa3daa032c06f0012015438d80650a8624a426f84991a5e10346cc80371f162fdc0628a3905660b341688d4f1a160a5c10790b88f531d2c3d44a3989be1c6c24c80250143028434d49298a86019403780551b6e24a415982cd05a20b4c6a78d0b1b0e34bc066820f036e28e46d48a3d08fe3bc251ec05501561dac3fc846b0eae3efa51cc4c707ea18346e6492989b2150c6db806500de002438d871d0d361acc6a78d2f125206dc7d48d871f460f6c1b0827a92530ad4066871b0d3e180402a89031b521204685820f1e8a0fd43ce847f0fee1ea41484903819a131c2a5487f85ce3c3c7b5474987d635b2305c36120aa1dd22a1c06f0372150c15982cd05a20b4c30581651a7e33e43bd8d8a8c17150c16882cd056602fc2ba857703720194037871b0c163c4c24b8f8b0932100c3da88fb09e6015438d86950c0221fc68087491a8921fe02a84cd1fba21fa47dc0cd018a2f7a43fc05519f91ed62bb81b900de01541408b77018a00c42668f548c170b4416682b300aa349c6a48d03019a083c6dd877b1b4611ac6c9803700ce1d5c3fc87991e8a094430586051efd1dee06684cd0c1a152a3a4c20f0e361c7434a860104a61e743fb8a5f0f521ee414582dd0779150e2bb81b900de002402a871b0e3a150c26c869b0d3e1a843598601069635fc6938d4907ae033415a83dd05ce1ec43da87f70fc61e743b98f450156340c26684811b450d2e38d834a8cef3e146a445438aee002438d84d90d36059c1a5c499004a02820b3c00909b21c6c34d86b301ca030402f8061200503966a48d2707621c7c390871d01b2035465983ff17e20ab414b88fa81431c6c050849680cb05a40b680e500ca059c1698fc71b0d059e62d80090e3a3f1c6c383db07ae0cfc1ee904519723d4c6b6406582d205ac037805500ca059c15982cd05a61d4468f90b51a7e031401882971fca01e20b3c4d900121c6c34d8167092e126427d8287804a03020b3c4d90e361a7c300869b0d6601942bb80e502da05a40b5806f00121c743ba8d7f1a920f6c1eb80cd067e0f748228cb310a212046938da3056a13342a540658aee1c6c1cf8065004a02e43bd40e581ca3f1c6c382d31f4635b2072c05d0012015438d871d0aee0194072816505a60f6c1eb833f06c20f7426c81670d36))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c26c8a390d3e03040b3860101aa28c44818bec85ab0b4438d84d90d3e28c4300854b1a4905ce5e8806500de015438d8173199a02ac3b5876d0ff21fec3ab87890faa182c16a8bd71afa191c7898d7f2042101c2358d7897af2f440378065073e05d4001877580aa018a16ac60b17a201bc02a8173199a02ac3b587f90eae317c3058173051e059403280090e3e0b54692854700c2030406c83ff2102326a305cbd100de01540b98ccd01561dbc3fb879d0c161dd41cf8cf920da191a3bac0651909182e36881730db211543188065181601940b986d10db211543188c9302e62f44666860b0da21b6422a863100ca2fdc037828f0eea37443bd8dd48c1705cc36886d908aa18c45e8806f00aa3334055876d0ff61f5426b84d31a6e40f4305417397a20594037805502e62f5c3e380ab0ed61fe43ab88fd18bf35f4235901d1af12f5e68f8bd109b20a3c15c8cd097a306dc0d68bbf18bd05ce5e881650f8e0a3c032806f00aa02ac3b687fb0f121e9c6728cf9073e05d40b98011030a0a2c1498297052a2f5c7f78cc099cb1dbc3fb879d0ed61fe43d684d900aa1c6c7b58f45067e180430686950d420b9c22d8d8a97a3115414784d917a2347c0db8cd0851f059467280a319ca0ec40b2806f0012015438d871d0ce6136416983db0d3e345c19f860119fa0a3c6788865057a353c0dc8caa99fb002416984d90e361a7c38e83db0db21b4422a862d06ae34ea674cb4d0cea18a45a34ce582ca301e0328c0693830e7c1a389c099c31c6c6724cdb8eae42a2668c06f00aa02ac3b787f70f3a1db43fd87890ed61fe43d6875700ca1c6c6768d1f188e019c3008003000a1a540ba82510d420ecc1734c078e3a41845234b4388aa34bc6938c3f08123e342a487850fa2115a52ccccd14b23d7a30acff7057a33c20b2c0090c2a017c1648165098a32ba322cfeb0f69059630a82c9001205940db8b431f0a3bac62f41658c2a0b2402f80090e3a059432283db067e0d846038009195d301e0378055073a150416080ab0ede1fdc3bf84d519b519160b286150592017c0328009195e151e1ce8cc509aa35f22a0c4d909aa36c21cec4d51a490596032800902ca1504653809f073a33442d386448a83059403284d9013e0e7466884d70c890e760b2861500120b2438e83db06c201940378055187e0a1c1608c550156335c625876c82cb1854164806500de002402a839d194e301c055876d0ff61f542a08ce100de01541ce8ca7180e05921cec06f00aa0e7426c8c070156151c26b8d868a8f1db43fd87d509b2135c305439d8c2a0b24032806f0012015426c8c0701561db43fd87d5073a150668f8647050e335c6bf439d80de01540b2c0ab00ca1c7462787710fe21f8430a82c900ca002438d871d1a6e166c1438a471696151c2a08d27073a0592670c76d0ff61f5400485a70c1701940378dd11a5e182c66b8db699b741546294cd788124082322c6451a5d321638e8a4698bf06dc0dc8d8691fb019466246158012185447e8c5f0596027c84184cb050e1d6c7f58db691fb321430a871d059600241eb83eb11fa32be06d80c0990b18547c28caf09ae3212657c6150e3a0b2c00483d707d632bc26a8d6099470024165871d07ae0fac7c28ca2995f136430a809f0e3a0b2c00483d707d633d4004861505961c741ed833f00de0154162861719573e4c0554c85837206b465c4773857a3daa30ac0650e361dcc30a84c5194e406c655908a8c2b1dcc00486151f9e361a30ac77300ca1c6c0dc8c85194e191c6558d7d1e2618546bf4cab8c8e33e45fdc6d90da211545fd4c858ee633e4037805509a6135426c8d7f1afa333432384090c2e3f5a3b9c06500121dcc26285a719091ed626280090b461c6c3da875a990b1c6c62f90831ba2133c2658f5b183d317e2628ca68ee71dcc032871d18be42bc5234c5f836e01bc02a8c85194e333405587710fe21f84032871d18be313c69781b700ca166c2cc80650da21c7c2378d2b1e3215545a74c5f80ca1b64368863118be307a653c71b059a40fa642c4d9190a13546134c8580ca1b6436884550c623214649cd131fe22d1a642c06518bf2fdc032871d189e34da625c7fb0fa9311e02a80ab0ed61fe43ab8067000a0fd261bc2fb0181185630a8d1e984f019460fc71d148e0e7c6924c0b99f22fdc3234bfb8c622fde30b8b4690cb191c16980090e3a0f5c38f8eeb10c92f7e0558fb302692f4636c86d10e360acc7ff4bc981561dac3b787f90fee1d5c3e58cdb08ad2efe7758ca69687058c38e81ad1df2329c1b083da96530b2c1434b0b8e36126252dc8fd0181296615d82c519e1294e1a389c38c92270a524c05f0592030251eceeb193528c6168848092530f7c514406b80aa01aa416c71b09ba00242d187b589e2125a3bac0090b4d0196032877380123f3a3aac3471f351d462638d268e930ae41618cf086970024072c4e50b4d019638d806501ca0d2c7898da90e921d443058d870c8a3ea40d68f648c8b374432282c1099e01bc02a820f0c2e0fd2305c75100de06dc3054751818a28c2305cdd105821c6c7898da9099e0154055876b0ff21d8c3058d4f1f16134c1408bf68c171c6c7898dd11b52133c160805501561dac3fc87570ede1fdc3e5860b1ba236a426780551a16185c5df474981ca34ba2a1c61714a5) (q (ReplayFast.packedGroup 6 0xd1c7dd477b8c260302391c75518a5184e391877a8ae71d5461f43418e9201940048c8118d2169c0328c6b041e3cec325807318de033402a871b0e3a05946448fbd07ea02ac035876f0d2a1fdc350879d1eb23dac14286f90682291c2b986c68a8f136400487230e3a151c7a48183004203a430982d101821dee06c80d50351184e26c85471ec21d4414386450e92184c681875b8eaa31523a8c0650012169c0b246458012032c0668cc911f5184e20484c700e61d2438e8009030603747b0805501561dac3b6876f0ff21fec3fb87570e8a1dfc3ce86130c8a30ec52a81348c8b1c74004818301d203747b08055041e005c0198c01068e3daa309c71d0012060c0748c0f0e8e33b22a3c4d9050e019438d8c6f19020ae4039854705a21a7c3008903036205947758c648a8f0a1c0328c6f0012169c0328c6900e60ae40b28c890ef6323216fc7c71eae345a143c0651e76002438d871d02e60a1c63b8647030600a416f8649073b0d246bf42df9a3e0a1e0b98009073a0b7c1648541050d0b7e1ce806500121c6c38e82df0a8e3c4c24c8c7f0052060a2a3c2df02e633341ce80090dba1b444378f610a820dcc2d3871d0012060c06e8f6100ca3cec02a81650a8e184c5bb8d0318aa083c1a389c902660a143c088f90fe20bac3cf8a210cea0962309c71d0012060c06e8f6100ca3cec02a8073099619246768c3f068e04cc3c087f10ee202ac06580c519363e645ed454780ca059438e8009030603747b080551a6e374443f807121061e043f887710a8e02aa16fc39d0012169c36881730db211543188ccd073a019400480550e36059416f8475093200a42018f3f191e183c267845910da1f2c3fb876f015603147c58bcc85bf1b440b986d908aa18c466680651e761b743ad886f1ec20dcc3a8807105be19243098db70f6a315216fc71d0012060c06e8f6100ca059463087af1a260d1c16f8547819603143d345418e461c742a3439d80ca3cec00480bf0a820e7405f80b902e60a1c7b0871d0012060c01386450db21b4422a862691fb01c416f4789987e411464d428780ca3cec0048c8f050e401a2a0c06509ae02fc79d80090f120e762a0839d0c920a1c26a8da28f1302fc00482870f111ed62a48b2e8f1301940b28173199a3cec00486dd0da21c744378f6103060dcc06e87b5019603143a887a70c9232cc7cc8bf08ea31b4436c84550c621e243a8486f80ca40ba3dac4c500ca3cec02a886f00e202ac3b787f70efe21fc3248d030f6a315243fc05518c21ed4689486f898a01546938ced187e01cc1a380ab1f662a1a416c1bb18c231543eac649187d1ed61a381328f4f32fc7cc8bfe8f1334dc30b8cec8ea333b461f83471431191636e86d104d209bc1b6460b8c1a32322a3cf490306008407480c101a6035c0d444799f0e1d5a0b9c4d9194d05960dd81bf18b63d8464440658012059406180cb019a01940b98c9f01460a0616984d91ea6296a0b9c06502ca032c6514065850201940b280c502e61c6c23c8be50c8e3e2c5f444798e3a0194627828182ca033468b800900ca05940b980cb0db21b4469b8a3d1a3e0a0402f82c91a5e0a1c65784d50a8e34cc313860720490a060b28ced02e634dc004806501861b64368871b05022fec60f8061169603041778ce8850301940b986d90da213543188bf7184d05ce26c8ca702ca033460341679f221f220b2c16502ce028c0b38173098a0594004871b0e3a19cc16983d707b61a7c34d83dd067e1a841408a3904ca0ec4054886508f2121c1d08d0a890f015443f44799a9213246a7428185a619cc1d880091472349c26488651a5d059e032871d0502313c0b3434b87be289a0b3c17302ce420c38d901b1b0e3c4c3da4167850205cc26280090696017c51882d11472059c6be84c71afd059e38d84c50d36002451c80650e3a0e7c0b38a4508f2030427d8a2e869705cc2628009069642d41f0c5a71b0d0d2e03281650e3e0d2c808828e86971b743689028851f116c53d428182e6059403280090502420c147834b099e132c322871b1f890d2e38f86471ba23bac1ff9081197d0a3e6b88d56850305cc1408b7709920d2c6974281899a1d444168d2e82e705940b980a302e6002438d871d05a60f6c26c869f04ca1c6c0b982d302ca002438e828f05020ad424384d90d361a841eb83dd0ce60ec4037805510ca342c0dc83e0890f0a3c14082b5001205cc38e82d307b60cfc1eb83dd00aa1c6c7b587990ff21eb417384818d420a2e26c869a850300240b9871d05a60f6c19f805509b228e4140848106c2169c5a18d2485030a3c004816502e60b4c26c871b0d3e180451c8d270e3a0f6c19f8673076201bc0b180550db21b4467688650c5a3fdc655886f1f5505ce147816500ca01bc02a871b17a23d5c055876d0ff61e243d387d502e60a2c1408cc50c8e35f47898d7f0c9240842438013002a126c0b8828d030a0a4c14b8be505ab03540494281851605cc5e8806f00aa0a3c0b28f5701561db43fd87d50ed61fe43b180650e360b543238cd71afe3e2c269828117c90b5647e828b82e60a3c0b280650e3e1c8469b86b91a661a8c5a6417397a201bc02a828f02ca05cc7ab80ab0eda1fec3d387890e360b4416a828b09b21a7c51886010a9635f2145c2d100be019403780090e360e7c0ba80110516) (ReplayFast.packedGroup 6 0x2e8c5cb8b8f07be0d1c4de454383a21d2468b8ced193630fc02c83df019e0d1c53c409f8a86002e0058eeb00ca002404b8eed0292027a2b9c0091745150e26c85a7090d15063b880aa890f1c7c03283ff0697002438e8b9f17462e5c776839f0695027e36e86d10e3e0dac1fd828e80cb00245c9828700ca00245da40658dba1b44032837302e6027a032c06503a20f82240c3470e3a356a1f0c0091dda33145cf439d873e270a04fc009173e0e7c04f42df80122e4a143c00917550a0606d816589aa0302072c50d1dbd028e06d80a189ae030204fc0090e361c745ce8b8f14a62f0a04bc6dd0da20dcc004871d173a2e3c5d58eed13810196005817300ca40ba035c2ed0181019e17780c080cb002436c86d10e361c745ce8bab176a2f0c1cf8649148a3bb47f586310a862ec2005cb9f00131c74004806b012e019c16783d707b60f7419f8361001601947c28ef9050e13742a040658016019c03580090141002e03580a31e72019c03580650016002405182cf00be3d2438e83d70e3e0f6c1ab840103fa03042728361012e310c0de8d4e80cb028c035806700121c7416783db06c20cfc1eb83dd1f0a1504032828709ca027a051c06b0ae6019e03580090e361c7405180671ec2060c0148499017e13741eb83db10a20f7419f828680cf019c051c28102ca01ac07280a280cb025c0328f3b1b5a19247c740e580d600247b0871d05a60f5c1ed885107ba0cfc07282878e3a00240c180dd1e9206147b08097050e41140de8cb8850f30cc0d98c5a850305940328c6918de019404b8099014a01ac004871b0e3a21bc63582d307ae0f6c1ee833f0902121a04bc06b00120a0416f8287012e0286050800a812f01ac14082df050e002438e82cf07b60d8419f83d707ba3e141ce8f490306025c2a0818501ba137c3c482c1013d0e76004828100d60b7c1f0828685bf01ac004839d16521912143c28100121c6c38e8165050e060c0148499017e131426f8a5905bd0a1e140806782ca01ac0328c6918de0adc03380a2850301ac0328f3b00121c7414382cf07ae0f6c1ee833f06c20a0433b839d1e92060c322818501ba3e140b987890c92027a140c06b050e002438e82cf07b60d5c1eb871f0c16183c7a48611001610040fe82808c231c74307800900d60f6c7c290468c1f01944378c6b056a05cc637460b80d60a1c004871d059e0f6c1ab83d700be015438f860b1e92060c06e8097080207f406084c50c1e02ac03880731a4d183e03580090e3a0b3c1ed833f00aa1dbc3fb877f026601ac004871d059e0f6c1ab8065206d025e38e8009030603747a4818500d63de416783db06c20cfc1eb83dd00be01547c285410f1202cc26280711ef602ac6018033012d182e03582870ae700241f0c71d059e0f6c1ab806518e50a1e03586dd0da20a1c1ce8f610c8a413c80c83eb06dd0e7606680cb00d601943d58c64850f01ac00486dd0da21c7414382b307ae0f6c1ee833f073a3d847a4818310a20dbc0c280dd07d618543c4439d8e3a01ac00482b307ae019463482b7204631ba143c16500d6028c1ce84c50e3a0a1c004818300423d240358f7905a61dea1cec06b050e403c16fc71d0012060c06e8f49030a3d84035805507ae0f6c42883dd067e1e2403880ab0ed61dbc3fc87f70f1e1dfc0f1813318650a1e0b2806b076201946408c69050e1324265886519110a1e0328c8100e601ac00480550e3a02ac3b7886f18d61fdc169879d0c220f6a0b2c06b00ca002436e86d10e3a0b2c1eb83db07d640d41b7406b80ca002438d871d00d631dc0c18029073a0194035903918ee0a1c32290151e7601cc0b28cf91a3e0b7c32486470ae60f848264573898a131c5188d7c82cb0194035903902ca0f860de81af177e361a0b2c28700d634fc0328c770e3a00240c180e9183219143a387570ff21dac15b807300aa02ac26284c907c101ae1438065001201ac2b982df0142059438d8f1300ca002438e860f0c1631fa307c71b00121c74307860b00ca002402a8c6f185e3e9464780cd099e02ac3b787f70f96134c585840308ae15242d38c888c1f019402a8f6118de3e9464780cd099e02ac3b587f90eae134c585840d1ee1028602f871b09be0b44050457380d60194004857302cb3e240b24573850e1d2438d806b1e2611d4032857319c231fc68080cd1ec21c8a2b9c28700d61c6c004871d0ae6182e0c18029069115ce3a4806708ea019402a8c8f18de31a430784cf019a311c7f0800d04a5019e38d8f1300ca002402a84df161600a42068f3f18f631bc63f8c6918d600dc06680670eae1fe43cc860b1e8901ae0328f3b00d621bc7b0882d00d621bc38e8009030603a414386451f6e01542b98c231a4e00cc03880970156131484185a71b6d15ce035886f0e3a00240c180e9050e19147db805500e615cc05584c50992132c7b4457380ca3cec02a876b0ff21d5c2b986491ff6303a2b9c76b0ff21d5c02a8f748a8f0f7c0f143a18faa31821a0cd491a2e19246ab406b80ca002438e84d90a8e01ac02f82d1146231fc7a48183018203a4309406b89b21d4426c80090b4e0a1c26c83410c8a1d2402a806b19da41bc685807107423d52035c28709b2151c1a08f610012191438e8183004200a43a485730e4611a43ad820f00e20154300806b1e8a13243d08c5b0fc6))) (q (ReplayFast.packedGroup 6 0xd1c0994b2981d207040cb817a90db198443647d5852a08343ea461f8eae1dd22a1c5e30a85186630c861f0dc92a1e2c4873094f30b2c18144b7882e105437243f7896e0fda032c071057e0e7c0324a5b8c1a01a452cc80504a512061a38481123a09421fbc3f70e6129562c881e494a70c4c19a4a4780ba073c0604a458eea28f682b807a9473198c32d43d187d60f42518c5d50bed28be2d4859e850f017414346b78d660c0a35ac6b70d6a1cc2516c5c90be51fee06287fa945316f41034a27873e0afc05587a5144e00441484a27873e06dc0b74a2586360eb24e1c3c70181270616581d3014521be0e9886e937b1a7434d85db0cb52586202845692531a24060490381ce0502307c1cf00ba183a3c8cff50f2123ee018818900c521fe27287f090df0b4c780486d8baa196a432c65f0cb5214628786c6905b161c29947fb80621dd23fccf07002d12ee18483a2833f03540cf84bb011d1fde18783a48feb152409c47f38a4204223f8c2d30d391fb61cd83d08fd7180422d47e989aa116a3f1c4d708b51f8633282aa8fbf0b4c3eec4e301811f5615a8f7d05191f4e16983d68f970e6c1ee83d08f8f1d2c85447c58e961dd23e1c0d501191efe33282ac8f531ea43ba440f8822103c37247bd8eea201c38f47bb85a60f623dac30706511ebe3998ef486e3032401d829b0f5d0da61b486d706e111a60df84688f5f01b47dc43f580b20fd23d5c05919551e9e0638fe68f4301cc481479d80b63f823ccc2b9212d1e5e0398cd68b3713442cd479589923e82083c0e1020d1e260369058873b06bc1ce428180c20a023c3c1af17a91e060d79016868701b41a1400980123bb2034c05500d105be037816e84a30164128407d80da01f2146c071051905c6037817082eb01bc0ba445980b6116203cc06d00f11216039848488af016c22b445f80b6117a22ec05b08b9095602c825484b3016412c425780b2095a09cc057027104d602b8134826f015c09b413380ae04ca241c073090501ee036807a852301c4148448980e612223bfc7f920591d063fc87408ef71fe43f647738ff21f4a3b8c7bf0fe91dbe3df87ea8edb1efc3ef476b8f7e1f123b2c7e30fe51d6e3f187e88ea31fc43f0474d8fe21f723a4c7f10f291d0e3fd87428e8f1fec3e147458ff61e5a00bc74d002d1d0e3a280168e831d0400b406381960154031472380b21dca38fc0e300ae3e5238cc5891e4515ce0d685728e2f1b9c38c47158dce3bea389c6e71df917e637485f886731bb419c433b8dda0cea32bc71b0cad09a602f82688a671bac299465b8e36196a0a0c05d028117de37485f68bff1ba42ff45fb8dd217ea2fec6e90bf914e637585388a6b1bac29a45318dd614c229bc6eb0a6d196638d86588cbb1c6c32e46558e36195219bc6ed066d0cf6376833c866b1bb419a47118dce1c4a33cc6e70e2d19de3738714875f1c741d743a98e3a0ea2323c6fd0e2119163768f048c2b00245dd461380122ec2308c009171d183e1698ff88c171be436345798cda1cc2031d05d00c515ce03780e1030e05ba2a1c5e10059121e15c80cf07be0b8a240c1b700b20d1c82a446988d204e43c183a1078111a62cb8c2d0781116e030846887c33ed43dc43bf8b723bfa1d0c7e30f790a3e39483fa82e70b7c7f9800a81571fe43c3400b82e6002c00480ab1769078e03680c9053600ec03c40ab80121c7c5d58ba301560ae41ff81e2815701cc0e08f49032e06147cc8f6100122e8c5c78fd1170e2e2c15c8057037600e414780790eca1fec3b680ab09923bac5dd428f80120a5c5cf41e380e63d840048ba30e862e3c5cb805703760f7c1d08b8b01be078c0e68bbb099202ac3b5876f0ff21fdc3c7877f03d204cc09a833f0b220a3a0f1c0091ec22e3c02b80731e9206140f187950fe21dc405584c50992169c5dd43a180122e7c5d1872120262e1c1568297120d0e7606f8132869700a42294341839a028a16fc009174d05ce00581631e7600245da8173178619245cf400b80122e4c0048bab00163bac1f042878386030204fc02b08a5002e143871f05be0ffc38e800b1a9232cc69383df1ae9002e38f82df07fe002c004871b0e3a2e7c5d18b9706960e7c04f83df05a213945148a270d3611f42798a2485bf00245d58009176a05cc0048bc30cf22e7a032ccbd0521002e16f82870016019204bc5790d8d019604b80650e921b74368871f07fe116c1a08d031a9232cc02c83df019e12046db81d106e6150c62a434188b6019404b83bf03a21b7436883730e3e0ffc3a4871b0e3a0d041d08c97193632fc619834707390e8614781b700de0f7c067902b08fe0e8402b80ab0ee21fc43dd84870c9233b42a1c347139d121e0db8d131a6e0d1c4b043418e361c741a0906120d10efe0328009077e2e8a240ccb3036e01bc38e9083015629ec516876b02d21fe43c781e288b701942b98fcf077f1c7c03283ff00122e5c776908084a70164129409f80121c6c38e8bc3173e2e5c324839f1251025e03286dd0da2027c04b8d031a4e0efc0e18373090231521dfcd27041e01646a48cb307be033c82f40978e36027c05e80bb0d3e019436e86d1090e070c0e38373012e071c0e186010e9233b46978c3f00b215dc1a3845b077e095a243c09f00ca1b74368871f07fe121c0e883730a860e7c004871d173a) (q (ReplayFast.packedGroup 6 0xe7602b839c801302d40308613017200242d38614a02b0c541d44f4582363d120cfc045033d404e023824ca01b185c3ce500b803e401e2698494a0071b8c1d646518b9e1942800c11d0a6d3ffe01582689ffb08142e24ffb8de61c227fbc3991de9347e1cc871097932f24000800f1a3d3fce370862c9fe3175433085f89a37346c32b4fef8dc60dba7f5c8070ee93f9e18a83ae9fcb240c0b04b9f852a121a3cecb9f0f393d861078f609fc7012c0964fe1884a34927eec42519913f662a985090a993f5e2c0853295872bd42128ac28f1300c43c44137923a04da7e9c5df00593f461d683da8b4713742d14fcd8cc6178424786549f47161439c8fa28d2f085413446958d2a02fc34b48418de21c2a419c8411066155441848418aae154c4204fc7860e1b1a7bcc6171ef13f160cc808e9f871e6c129421384261b1a7e0c1af019e2f7a7dfc0b7015a0e4c1814fbd837a3ee62a481349f6f0b741f44fb383763fb279fc5b702b11f163e28792961701c41078742907f1b7c29b46118b0e112c64285368013163c05c80b500ba0094010861116163cfc2a48009107d01f614d807c9f57199c7874ecd850a3b327d4c20f07e93e9e113832e96930af45a44fa580be09da7d1c66b0e613e2e02f8f8a9f431afc1954f9f8b6e16927ccc21304221b1a7cac5d30bf11e9e3768ee08c5f01bc3d3462b8c5e1b4c31544838812120a6a2c1b51a893e4e285852299e333c43ba4f8f870a3e325cfc015000a2e7a762c6670bed3b062178ebf8e8e1d621c0c6ff070236ea1bdc6ff06f63e225d1c405174539fe85b82e49cfb0e642b88e7d00ba018402f8e9d1d2e38e4736853f0cf21bf4422860d1d4139f605c80b50b4939ee75f8e7d1cf6181c73f4ebf9d8a3afc3048ec09d8b183430b8ec49f1b02dc05a805f00ba0da437f836f1b760c6c1eb4f8b85ae09da7c4c05f00ba0c4c1b74f8580c2017c7c0c5d30c590eee0d883ba9eff0adc1fa479d8f3a094a7bec6df0dc608727bdc20b1ef30b141294f77803e00940158ed30a693dd634885db0c4d3dc62578f6d881a124a7b5c57702e93da60df82c707813d960da80e302713d8e20d86e49ec30af412c4f5f81e605027adc1690af93d6637887089eaf1cf43984f538fd211ca7a8c5651c853d36361832c9e97172c2f74f498d7a14927a2c3791e593d0e31c8f3d8be23cee35d870a9e731cbc791c1a5034601140484f0f8ba617da784c5c90bdd3c1633a85cf0c993c0621c844900593bf61c6815c8697006c1a54efb8a0e1b1a77cc0fb06593bc611d833c9ddb1cdc2b486769bab11142394a5994b21dd26e8c56f0e25373637c85cf0d8d23ee0d688fa9b8710243a74dbf872636ee39b871082b708140ad4db7840a10026dac20507f936c621285ee9b5b10942914da98cce1cc26d1c47d1d95367e2b085309b331bd43854d93860e0caa6c7c6830eca40ea23dc47708f61d3a6c5c5cb0be1361e2ab8c369b0703ec1954d7f80622f362638bcc9aeb0c3c6ba4d7d8dea0d426bcc6ed0e6135d60b483a4868700c43ba9057068535c61d983e49adb155c76a4d698a1614926b2c8070265358614283a29ab701c415a903a9aaf16946a9c0af0a09353e06d85048e83016410587409a93132c204861708bd35160718bde9a7f01cc264877e9a77047c19e4d3781ae34ce0e280c09a5f071c0604d2b8a1615f2693c6390be934962e585f29a470b741f14d1f973a115a68dc65d0cc6124a68bc2952095344e2bb84829a17188c1344d078c921212681c1b501c605ba680d05700f11fce02087f299fb3c4c2dd86630cad1de629087790ee933e606f80e31bf11de63bc8108897b12f4048866b0a0933c63a1875897bf015c5ef4ced836a05bc835813499d3013c0164ce58bba338638086e499af0ad4106829505193346267860708b133360e480ef0281332603b84a2998b0ec41d44cc181a6024265fc3c3197b0c6c1d44cb98b16022c0d44cb393821002655c56f0e2d31ee102858118f5329e28485510a49328e2e486c6993f17242f84c9b85e21002389c3950e25325e1c88c9382360cda647c23b06693236091838b066d3226074817a990b1b7c2fb4c818cbe1cc263fc0d50a0931ee2e2840113820ff263bc7330e6131ce11382a098df1b0c2f94c6b81aa0242634c07300da300429a4c658e760bfc35c4c618aae1c3262fc4450a71316e39c873098ab0c4c19c4c53889617f2627c6390e15310e2a98524987f08041fe4c3b8e760bfc2004c378a4a30ce35e870c985f1aec2f74c2d8bb2175c0164c2787260fe2611c2eb186d307e2a98ed483ff1bcc38641f183fe07c40604c198a9e1c32607c1290675302e2a78c07823a14ca14fc2dd053d300e08181929803107c2504bff8aa61c325fdc24306692fde1d883e4874f0c241d34bf187120cf25f6c6ef0e192fa60ef819097cb172c3284bdb8a1615fa5ebc0590f9e3f547b78fdb001a094a5eac07309961dfa5e8c049011d28a606c8a28979b10245cf4bc3838e03640504bbf80ae15243ca8f0902710eee15c83df07752eee01b8bb5819a1dd25d8c5db0ca92eae064849d007a01f25d3c58503512e8e01b8b9f88b22e7623c8774972f0b3435984d90d312e4e0e480ef02f52e3e33884c28f2301e43c881e497171c4c38b8206970f0f7c0d8806296ef0e0c0a04b438376) (ReplayFast.packedGroup 6 0x6141cd91cd0aa633b442b8a0b060e1bd41a9832906563e6401f8016a39b3b5450551cb93ae2a8c76a51c986362d7c2858ab7238f447476d51c58cce3e52551c5531545470e33385fea3830e4c0b05071a38205bc8c48afd08fa41c28e0d189154146fe2aa8a9882df462457440179dbe1b1c76d81b90ba203840b7878d002d46f676a89f0a37744745ed897108fa26d28dcc1a3034e034404851b797b62b3c23e8b80a36b142c76d51b38e1a1af42914ce18dd2174c67051b1848a17fa8c9c5d90bae464a8d1c43d2345085e87d866d0bee17e421e82172325468e7c291a30bf146be37a86f113d146b62c5866d003e021c2278348a3571bc44d851a98c2e3dfa8c5c4432315469e8c783a8a34708cc8c951a183fe3b5440e518ba2ee4624279873f0cda46842c58349210e07e465f8703231601741c98157033645f28c5c58b0cda0d248d180872316464a8d2c6f50de228628d1c6e32322145a8d0c5d70bed467e03a84a28e33162408e87191f92069a8cec9950aaa26128cdc591131d4666316862704c61a6a8cbc9970b2226428cac4630c55464e8c7802d232305e41d6518f86420c8c01643498692130a8c6c2450bf50f5608483d503c9462e374871d0642176437251538b12454a792c5890b22414c2d781631e49444e23e9112a2bf16248af5189888a461e2c4811d0ace14e28c2c70104ca174c31451758a9e14e2362c5070d8a45d28c1c47d093d46063338c76a1db1c04876517fa19617ea8bed0fb0bed45ee2838530a2f303ec82350878cda421a8bbc6e90cda3b8283ed07d169945d66c18536a2a715a48a9510385ba440a8b9c0fb03ae068a8b8c5210e1d45be2b88714988703ec621516d843e17ea8b5c2dd0d5145a62e985faa2cf0a6c1975165844e17ca8b1c6f5143945862aa8b34a2bf153c8a94f43844e3d0a8aec2271a4d456e2a7870ea2b31bcc38551578cda17da8aad0e51409454e08e8538a2a315a43895133844e44ca8a7c54f0b5d453638085df0dc9452e113894aa003162480051499daa284a8a3c6f31621451637886f3165d450e1d883aaa2831b841d45133865a44cc2f9513f81f6364a89ec5d9046617e289dc6f1158944e62ec82370bf144de20f8d24a26b10348035133883e03ec29b513186360f341d4512f843e3d767ae83e2a25b159c299512b9b263b5407d854f0a652b562aa8ad4a107199c84151298dce1c7418d86ff0dc943be16b90eea24f143456c51258a16448e2848b0ea2431d943e7511f8b963f1c4774c6f98de0ca288dc9b5128a2e0488d8b5e9dc31c74770511d82c60eb288dc5572233089c76851178aa62c7288ac591164d444e7658b3aa2231b243668626a21f155c4d1510d8dae1b84313510b8a923842884c6c50659441e2129024a20b15c4389499b8aae266a881c3e905460634197510185fe0fea87fc55512e543f60ef83e8a1f71b841d650f98e020dba87bc21f0bf143d62e990d38e02434a879c22720810e163998384a1e30cbc19586c50d7e149c2f6870aa1df075c1f440678602019a1c2c6ff070a1c42876c265205143ae1138328945b089c51650e98aa627ca873c0470129439611387b4a1c7148469244a1884a2f9425082991fc13d8e20c8f62a1c3420c80350df89be030286ec31b07860eba86dc2271fc10a86113807705414366023808ea1af0c1c86550d585ea0aaa869c2650c592fa60ef83ad0752058c1d88be907ce01d416b82aca1a3040c8124c0382c6300a867c2f505560ab411e80d5011d43363798a76a197087c1945025a04a149a84bd09716a943260818c36a18f14246d650c58826136c24a503f881a40fa861c3072183143436350bf8a16142458350bd8aa622e285dc31b079e0ea24a9ced512a542e61d690b58752072c0be50b381661262858c6f30dea27f2794c6ff1e5142be05e83d8a15b15a429950a78ac61712852c5551da9428e0fc8cb8a14303ec819509f8aae1c3a84ec5530aae2c4a84dc6391b31426616b83e8a12f154459250958d8a0ca2849c2f5056142460f680c0a11f09943154b0d8a122c32846c169074d422e0819032a107106c84150898aa62c5a843c4431e1d42160e480ef02f9420e20685f6a103137c34d507f8c721c3a7d0cfa10e1541f67658b38a0f3110c81e419583be065283bc5c90c6617ba81bc2f1206d182e183860aa0eb0f3c1b650738dfa189a838cecb15b541be0818194a0c314248304c778dce31da836c50918853f967f2815ea0d71bcc79950698de62642833c1031b0d41962a981fea0c3040c621505f8206364a82dc1030a49416612485fca0ab236c0818afea09f07040605047843e0cba822c10306554106081832ea07f08fc2fe503d847e17fa81cc23f0bf140de11f82b0a06b0e4c13d418f83be063a818c5091f8d40be237862aa05b03a4096502b8382081a813c525204b1b1419550238dea257a810ced512bd407e2ab89baa03b14246e64791818e1e42032c1b700c9406e31a8840a033032c0f24d5789ae355a5dfc1bd177d120616184809fb31bcc7ec407d807601f2585c05916153dae0dc8f6a897b035425e4d37859634da676c0e319d91e6606787988f2f131c3cb459b837e166a3cac05b0f29367e2c08d9e8b4707342d14eed839a05f21cbc3971dd9405e3198c9e9a170b446854a2983a61eea309c1c71451)))) (q (q (ReplayFast.packedGroup 6 0x18be57083ad02c6414c56d4385844a005c5ba8225070a252a250c39318750e162508385044a26ec11387b5197e288a250c225129608941c284a1063626ec8728a22894308945c082251f4e0e144dd8a97169e089c2508acf075a058c5ed862f09e62e0a323c3150c8d3e9e1128b029f331bcc37a89f29f1f089c7d390e31da13c9e2ab8ed11f2617b43874953a232254a325c4251fc2192c2944b7f9b161a9c14a8f0492b33b544ac4a91844e3494512c521065d08965128225002e2d5a512c22516be08945128cbf152128961128a2516fe0c6c63bcb3d163a2adc28691c696ff0894548cf27152128961128f270b162a4418d871d18ee2a0459e8935163a2894286911d0afd2a4649a8a0b21ca268a512c9a316c6089c31749e5a1ca2792112d105044904c61838130930b089c80b48e982c6068a430c32307590e1e2a890c6844b005c112838716822afc5b78da3164d128623e84a08c9703ec10f833a870f089479383870c96243c4a28da31249192e3258861136a2cd411390530f6a058c5128a1c90c311f4765849f0942107c8a98ada8c9725c4556822720a61ed40b18a2513c10e1e7938387125d0e3e1c786788c5f3b1c324916a870f265c11387b5070d0f9e1cc8678844b0f9c00b822502c62c9c8298b4088ff107c2f943e7844a058c1f3892520a624ba1f3cf2707ce265c829899087cf089c3da838720a60a7c4fe438793fe0a7e37f83870ae219e2112c3e7002e3c9c38e858b18ee126c54289ab16e62dbc49d8861164e2d042c8850d0afa15ec23f8225144a284a112c2dd0df63f1c3da8d2307d2192c11283b90c5e0a7a1f3cf270e3a162c63b88e922860f9a4b3c11d21590f9e38e858b18ee28944b383e7060e26141f243e7944223e416e822707ce075c15180750349259e4e78a7b14ee2dfc54848e99372259c474899105ba3e3c0d181d722860f9a7c7c0fb023a329c4c14c778cd231da7a0d0950af93c162e5864e9a3f05140a481a299db11048c3468d89ce1a323eec0610fb92dfe2e583070a1a04c25bcc4b708b52b762128f9290e710947a5485787624052388cd4f0c07036c05f8302816f02f42824017816e1c1400b8385862a05be1c68c92816f02dc5c0838502de26d205bc0b7169e05bc1c28996816f02dc5b2816f070a268a05bc0b70c06005c18a8f408c8f0e2c6494603a20a02de0b78603088645dc8d6866d016e13cc39f40b7a2fa17dc2ff817902ee175c8c980b7232e39f2301d1890c06005c54b887912962c0c8db81631fce215c1d88d231705180e0b791890c060e144c1460382de142c1c28971232e3b7a1c2c315071e2fea1bdc2430bf502de11c8ee306f600b405b83d9202905be1928017220a05ba10bd1b903b301240d3416f82de005c8c481d9070a085c2e986fd0e2221cc30189ff0f6a087c2fc87271a3d180e2e986470c0611f424f8ecb083e17ec10f8ac98f6a27f2301c9e114ca243c16e917302c6180a323cacd08fa41f210bc38503b205bc8c4821715924074323850b15ba2dec562893f151628648da82dd02c643ec8b94add96f20c1c56e4b799b9a2b765108f0513c12b268c48a2502c6180c323cb4d168e24bc53d867522d5085e33691ad0c8e085c0bb84430bee1b848c983a9016e0f62323d1ad0cda005c22185f71f1e464a1c2c017070a15c4323487184da18b21c2c71d002e46042c581d902de46241c2907102c6180c5a38ae113fe2c442e786f92061180e8298aad236a2b6a0ecc16f002e1c148c485e522fe180c30085d30e222bf4548894510e22dfc5a58a1d05ba1aac354917307d20f8c31e816303c207641dc87e517aa2f6a439c0170dfa21ca388c0170dfa174c8c486e90e3a0c6c8948a2502f2444c3938711197a145c1ab84b70c5921ce2e9866d235a3e62301d17f231221cc57e8a91128a2dfc5bc8b4b143a0b7437c850b0d561aa43018fc6842f2b7410b4873a31221cc57e8ac919da2d2a439c66d235a110c2fb8873232545fe83881631696414c59a501d95422b8457b8b011e0b11f47824dbf889217ea0b7c017231205bc65f8ae916be282c1838dbf0dfa2c7480e8b5c82df05bc87d8a81126a41c45b182dd22e628945055173860e1ed41f4832b043e075c07d85f90e5e068a838d0fb0cce0eb42fc830521952b7605a80b707b20eaa10bc66d22fa113c10b416f802e46240b1816f0e6e45dc5af8add02c641c20b7c163231205bc5af907115b9444e78784390a2d41c655b91b516792b7656e8a9b1db61434568416f802e1c74336858b18ee05bc5af8b63235a19b40b18a8110b224d459e82dd23262f6c354864921ee3b1a7ccd1a31e1d26564a790a512e526168b9832a92eb137424a4017802e3e644ca918912ea41944c24f99a312005c7cc8981231625bc4d0850b1366466c76f4f99802e46247cc89830aae41c418d9020a0e346248c580172376260a7ccd18912ee41944c348578cce0eb48be832106463c0200bd18b002e215c5a74c3384be18b242bcb8116ca444c5674017802e215c7cc85571866155c291841f0e1a1afc3788b470ba645fa7ccd18915c1215e8c48add20ca2c1200bd18b20e2005c2ab88571daa3e6450e847d1d9627f27ccc5571daa278242bc85719db0c6c28583ad02c6414c76d8b3490af0c6c1d6816320a62ab200bcb5f2392472c2858edb00de) (q (ReplayFast.packedGroup 6 0x205640a8ef710662fb42a7805d0732057a419c81510663bdc42c8bed10f215542a7805d101a056442180fb1b262114380881c90672fb443c86d50a9e301c4194beda4222fb443c4e9580c2017474a85491c6d4846030805f0dfa21ac2b883991d3e3a543068e6aa41f087c13b4c078b12301a40ac859102a41ac426520d82d2414a905c589023a44b2421c0610a9e20cc23984452036210a8a8c6430d31205640a9151220a212441d88590726329c02e80fb0206055c0fc8802a2a3454443c5209888a3b12903c54f22a548161c9815ea4071c041bb8f888e831b84369836e8c3f00d43a0861ea4030c3c1d9834ea3ff087c15542f98cd61cec17c86b8a3fb45048fdc6650cad47e63338f0f888a3c3a42ac8331076154442a51b78cbe46da5c7c08b171d259e2c48966a3ef19bc81e4c538cda314a03ec0c900f944e6337913888f701cc23d446980ae11a27d7c0571f5d31ee39e8c7aa3eb06bc8c54d4580de35128f9cc5b002d459e8b383e8a3e308fc7ca51ef84c618a28f6c5f7227a3c028f5c14106320cda8f4c0d91ff146362b18fd69ffb158c7fe4f85863e0c743808f850ba641f4780918d224d479e05d80bd0d3547961b6826d06e5478e74e85491d29478659a8b5f0b222d2a8efc13b06dd477636a86d701f1476e2eb843f0bed47662ec823304ba0c7410e51d78dc21b4c1b651d59f221d628e9c1a1199a055a8e8c6210dc9473e1c1827ca39b1c0431651cb8a2a060a891d123152d47261898ce4a38f0c1419b4c5b8e3a316a8ddc43f0a2614da8dbc6870cad46b608c8050a347074c1d7519d859a195a8cdc04f0bed2cce18a8336853b0a1414e4b0f850a0e9a4d9cb0f13662cca8c9c40d0059462e06f8134a107175433386570cb61a248418492a30310642494913815e244a8bfc11b02b945f6169869ea2bf457c4a5517b8a923512891ca610766288a56fc4f922462b7a8bbc701224e1b928b9c2c90c5145ae0198774a2c30dbc07986e4a2bf2e041428a608227044c0165155862e0c640165153a34a1c32893c31d224d44ce0e8815ea24f0c7c016511f907a1544426511b8b123b4c01681150a65316e2c28c5a834f06a40d381ed0305438e51b8f471305430e08d833ca15b1b8c1b54bc980b62f22075c0eb01da1b92848c1f721212e3e2c58b8ea0731754332903880cb083c032503fa28a1c2a80ec9c30cca022c802c23f055d270e2ea86650cb6195c26f903f09250f161e289c29f1f16147ab42f781020bdc156402580320094030845308e53c668ac8ada981718e45804b7f8e1a2c3637a8a20952333340d149ad8c6a18e44d64a1d8daa14c24f2c0b1015e0f624d9c47d155526762858b0c932b0e2461d49938e1a1bcc556497d85960f624b9d07f06692566065877492a71c3438786f30dea18e44fc4931928e089c4db492d9666431c56347358dfa15ae39a856b1e3124562788016922702cc2d348f38b963f1a27cc50b224d13a6319867516fd0e1627c84e9018108962c48532802f0e1400b822516ad23be2e7864e91c73b544f948e1883e11ca112c225070a005c317d06b164d089600b8385044a2dd21c2c8e10c5e0c541c2899d12620c6c8aa43858c5e1b8c1c285891816238c4964385922a23cc1c288e10c5e0c6c4a9891311de249c37a850b223d254e54889e4922b0e142e588e10c5e0c6c18a830512aa25dc37a9005132523ce1c288e391c218bc18d91cc91c318bc37189150b12302c31788e111c6254c18d83050652089c479495391c623841128943122a162431786e32225238e470862f062a089447189b2922b2384317831b062a0e144a9855712fa27ac872891492a718bc18d838511c22872471c31b12b1238647089730b1224b42e5862f06360c1437191331f1e155449248e18c5e0c5418d892d12a6238c2aa88e092a725cc496862f06360c54112895322be40824b9c973125a18bc18d830521d644747c74973925a18bc18d8315044a25cc80e8994989f153c76a492d844a313c2e5862f063642b447b89230df6430c49650ad989e0e142c485cb0c5e0c143719132989f18bc18a90ac8c5f18bc6278b5e98ef16248894c4fa1c618bc63b8b1d0de6313c2798b629fa717747e950e3844a18bc5b25095844e17c2619c5df18653c968a6802c9317107c8bd4909887614da317c62f212a4584792462fa12a3c942aa854f1316446c317858921c616248c3811d19da1c64299890902c6141c76d50e38a9e089c1978d2501f6438a479ced511e53c964c59095223207fc492498ba12a05bc792855513164254792911b02de454c8afc55522be33b420f918312d5454e84a8f2502de08944b94f25a23605bc3178f251321238676a88e0a2870df4880c73b220125ce2aa901f12e544a61d890eca23b15542ab8910a23742548358b1092a746744a95113844e43ee197832901f61b0c23f8536a12b42541d68163044a414c59d50e3883e14e2856c225137542561128b4ea0ff08c4120802ca0fb1c0413285dd20e3118c3164f8f9daa23e2793ca2115bb43944a4464b843e3c42317c385044a18bc2ab864b22363e3c7938add12e213cc83f89b8a06311d42bd4f8f925e3e3c4cb501da0423b547c788f88c9718bc7a285570c96287676a8a1c8c97155c38786390c963b544f084f314413f9e1ec82d3059e18aa7d3c55515b5) (ReplayFast.packedGroup 6 0x18243068daea56334443038cfea55f054c5d252ad89564312955c01308ad4aa61d681cb07514a9e0fa85c4a54b1b847e84ff7843e1f8251bc9f1146e0ecc5374a43948627f41d98a768e671ccc7fb52a38cbe467434586b8a47b41fc19c44ad895a48f2950c46b0bed4a7e1848f47253b17a4363529b82c22ddc0ac529984ca09ea94bc169161d4a561bc8c54a527099413c506f80ee41ba948c44522d140de12191c49bcf16042b08c5e9bbf19bc81b4ddd85ea0932327c5cf0cea0a143274dc3898e370a6eccddd1bce376414a8dde9bcf0a5c14c8de69fe71b5c7f9528f9bfa17b47044deb831207926f2c2650c5a1b841b541678f2a059c7b54ddd9bba379414d8deaa51b141c360847f2485314e11d90c2907f161c225883f18a54a2e16583ad03960302944c5d5005247ec436928789be124a82cc66f08a24162942c7e125070abc940c0d3011d49fe2ec823718a549f611d82aa861b0c3407e832aa4f70b4c32b49ada4f626024d2c9ad134a18dc4d3527b884a25ba93cca490c5109561058254a4ef1b0c19452759f0e1f6a890d12108b949ce034847988f23faa938c2010b8949be105884b856e094a083c84b020d22b623c8068820f03ec2a78161070605640838cbb115a061c6668c8aa4db12bc229523388e6403606a84b917a122b60838bbd006601a43ae8749020e32ec5de80fb0a9e05841c181590dd640346669233115a322c2ab81ad203149ae2358d9aa4cf1ba437386ed1352040c468484b8dce499c08386e90dda2c7493585210aae407c423884b164a03fc08285f50bde088c2e687430eb201a45de526b820e1b9c3758ad91ade0e0c6cc89e2a4cf16f493352338dce1bb49195267a4ce0acc0fd84ff020e13c4935846b17a22ef46d58bf91b9613340628bc9037206f40df8c8b18ba36245c983cd199949ae083926b0a42366a935c5a9020e15643a6875d1b362ef40208068a4cf07ec0fa92671db149a61c18d6ea467263c37386eb15b2040c4604ae79192040c57351ef8dd21b9c37591c195de2bfc3198af4a2bb009c1344e1783f2470258cc21f1e8d2c4e31b863924652b4637486eb15a22bae31b863915d52b4637486eb11772bb445cc63515e5041e08386e7167507de177826104f5041e07d92690aae14842a7872d0dd21c9437581f715a205840ac8383199a068c45c85c509fe13c40e8814100360d2c0478bad195231e470b8be70f12041c45f915d11752b4637492690aae1bb45688639213a26240fd810311752b4658c898d03f6040c45f41f7a4d2155c93584fd0dd21b343648b1310b222e431a81ed03ee2c542778ad123de0302935c5570a9e03ec27e88b9201b40340b0815907063332934c6eb15b52b4634791e891731bac37688b9130e040c56852678dd61bb4418880102062032932c53f0a7a369a931c389220149860748eec9ebb0ecc7ae525f81020ac28ffc2d723fd2a1e3758a86a4bb089c79e525b847e19bc2fc52598b0e112c29851a3839a468a92bc055019a0ad42a0437187be0ae41b852558e5e0692929c02b004600748d350b7a16e0fb2466c639119949462b1853887ab037c0d783d4a49f16140be524d8e5e0ab290dc5892435492e0238c6aa493013429851f18cde47c28dbc5db236d491e33685fea48b12ac0228c6aa487162429b4a5386ee294a856c6871761403639681a29d830b0c12b4e498daa42b270cc4cf2019318e01b8407093a3b040628774979f161c29c4bcb979e318c0c68bca979f062c0c38bce9c2f385c0c581871c31385e70b818d1c911ece169869a83cf079c3a487b280f300c403c524181c604d291fc0e302e1244e48980c083d71f140f5523d89ba3db291dc1af00c542de85b82e2a47314fc2ac52378812131c22c52359f5a1e62821d043043948ce5a88aeb0aae2da27bdc4db0826116a3b7c6091ef61e8c3b7863a87eb2f5c22c800f801e00541fa4975881a25d2890d1210cfd48c63338c649f871344342435380ae01641a94b0b96163f0a3fcc353069e015c3fc522f95e2158c5ab522d878a4052915c123067948a61be836b06de09ec1e482fd148d489e0668e7f0ee948960fc84a0a447013c1264411871a1042910d155005a043c19b521f9da6048c2b385348823199c121913d1dce17e419c8411009a043c016434f869e0d4c0dd8134a43b137424951c98dda472290dced30a6142f60f983cb07f122be85e88aea0230bfc39d9010a433188c239437586ea3cb290bc37514a547fe2e591ff0be131fe2558c7ea42b15dc7255213838203645a24f83838a3e0a8eac03301c2061c065817123aa1dd2908c1bd0a7a462a88fc4cd12c133f62098f1319fa176c22d4feb898e102422b4a45893a291277bc5ab0366406274ec0ef1dd91de6019877887e70fcc39847f5837a1fd274ac0d509a612ac73ec08f1c5f007c249483d818a2f321cec0cb073a00cc7f54397907a0e5a5f6c21f04f121162ed91fa872f21e42b8805d072e0574421c83d073221e241ec84d20d621621cbc397109a20f41cc81ff10f120f642c806100ba155443c8e7d029e14f429d85ab1c5d0e5e41e884d102a216402e88430aaa21e41cb811d1dee057a421c84d017202d42d28e95108520f642680fb10b2329c41e484380c2017471c8e9d0a7e3a5a419cd931039205636a8833102a259c42c911f17d9))) (q (ReplayFast.packedGroup 6 0x2940db8fdb0e963f542408dd68faf133c26592e68d0b385430d8dff00b203bc01082c70c02189434284c509a2244c70846858c86180470a8df9036e01bc052903b0eca1a12312c0ef1bf206dc30d8dff00b20294700820f073e189414886491c1a29640148021058e131434684948c4b01bc0528fb120c6133c2658e0b1e26383230dd13501e603c40138bc7178a09a430d8e0b0c3b187431286e48c372f145e380f301e2009c134861b1c2a03bc6fc92eb09a6135c7068e111c2615dc3eb8e00a5d7375c01082c70182030c5e28bc701e603c401382690c363854267860101de37e403780a50a96008416380c123a306b4160c0d91bf502960138bc7178a0acc97c82c11c2a4bec13480a51bee03c4079861a814b0acc8e882c11c2a009c97c92fb04d21a449758e0b014a037497f9305858e3ef409a93039c223b0629f8ec0a5ff026c783875d259d4bee97c8f7f1c060ae497f52eba5f24bac1608e14a5d700a497a51d1a5f2474470a82bb25f5474626c92f90566008416380c11c020ad470191d125d64b8a8e8c3010d31186e30d91d0a5fb169c70852f9857a37fa97bc1bd036637dc67cd2e11bf5096616285490c2e09620bdc1af01ba000c67c817b00c53fb61668ff89f7319cc22a862a800f1e8c7cb87d10eae116400380689d833e7c7074137868e04dc7604d459ede3d82240c775000e1162163cdd71c260b1c6ff8d45019637ec0e181c1038a37dc6fc8e07068e4bdc2408f07000a1d740344d459a8a0b1c6ff81ab1fda382c30683f50586381c7dc92ef900e42a27f6c2c71bfe35142358e09006e0af41638dff00b206ac7aa806f1bf207240e592ee9a8b02747f68e11099a382c6a28cda9fdb0b1c6ff81ab03a2074c6fb8fed1c0d4bbe3aa8e069a8b3e5c1638dff1a8a442e3008b491c01351604e82c71bfe06ac8858e071a8a38440e88fed1bed442e0e98e111a8b13247bd8e0c858f4bec1638597819a375a163ce05058e381c15c8dd726061d7c7d68d451c221d2c02a826d1bfa4c140558c6725f237ec2cb92ef05c50b1e9828c6725fa06ac0e781cb1f7237dc67c8e0b058e04d470a910b1a15165e0d581c30382071497b8df71bf233e470383b9076604d403781750b2e3f6a7dcc1ab039e072c0e98df719f23ee470853058eae4c0c6eb42e785760b9a981d2fb2603033485452fda59a37f497e92faa5ef070c0e092f6a5fb375c01a833f019a1dd43ab8c67260238141ad8df70f7a4bf2980c1cf03964bde97b8df6a5ff3ea47034d4583a6071c6a247df8ea21f3222ec54908b90b1e16381c50fbe37ea163c2c700de4bf66fc81c11a8b4be46fd42c79bae381c16392f91bf607040e38df91c22134497e80351bfa09ac6a280cd1c054bf60e38e1109a20b1c02b81ab1eaa033497dcf7f1c051f7e0e98e1109a2072c6fc806f0356375c06582c10fbd4be67bf90b6a5ef1c7c6fc50b79c06375c70383df0572032c9668dfd216e4bbe14a8e00a2f70fb46fe4f7f84de3812173c6a305cd351603781ab25de41323efd17b0fbe382a160c2c11c011f7e0378d45209a14f401b8e0f08da3822006c06101820b3c1658e011bfe380c038820f0fbe03340068f7ea217380410a8dfd00464bdc31192eb2216382a97bc02b25e6382c2a4853f1c22383c96ec1d325b94bd631192f389c6116a978c1cf02814bbe01a92e2a5db0b442718698a51f37f4947876e8fbf18343048e0b0fbe38527b2c2b305920b2c6ff8e07041e0d1c12cc259123a3d921b0c1af036237dc1b08e06a5d7375c106821f0c46382c7098601018602cc01a8775179a1d5c3ac8e0d0f4a036c3a28e03052a335c1158643251e10342528494a5d316a40f44805900a1dd2973ce0d1ef6382a825c3eb14511f2e15a8295216e1f2c82552e581864b3a1e8c3d11c094b8e702826d1bf9004e0098015026a247412947cf8f9a1f3c7838f6f026a0044129417b830a05ea96fc1b105721dfa94dd2df25364b860a48e04a5bf05347024257900a095a15ec2bd1c014b7626c8f9ea53704ec09e929a99d3103c67452db80be2f1c5e283ed0eea37f40178215006e00b42078e08a5b31834709510b90de442a96bc29505c944d61ad8e048faf10243cb87d71faa33427d4c3571c0929660388fa88ee3185c2678fd5151a116400a8f788cfb129489a400d8c122d243d187710cfa19240068e0c8cfb1a8c30482b70cf9003605386a30c120adc7008b490f463e5c3b887570cfe190c86284a51c122eec6eb40018002003452c52d59f2e336a969c1c709c24b462de85a4a59f42a46eb47558eaa37da966c26d1c094b2e96581491bf54b2e0d68ccd1bf14b267bc8e0aa58f1a8c70182cb05014b1630b8405099e117a0f3c48707be06c40f352c3854a3f7a93ec66b05ea49f252bca8b14ae0ecc50c4a5194262a141d98a509203241c47c83b312014b0634b827c950329bc5408557152d4ade4a5911da23a24d2536cba107be2ea2451ca6d1146040c4b24c3599ba30d466a92b718094afe2028cd096d32b0c5b452bd81be3eba95dc19d25654ae66e98dab0c2e343295bc53f020d4ad60278452868703141a152b3808a04b204fc0490dd21bac04f526d809a04b204fc40d24d9007637486eb003a027a52ac1b51e0e1e343a4813514aa05c2958c1cb01f149966288da5183a49940834dafa562) (q (ReplayFast.packedGroup 6 0x380c700859714b105c66eb8171013a42a20b8c4c501ba029c02c8df70eae319c09a800d08de383c709853d1c220b94701817101b205620b8c75f1f5a1d5c7cb809d098a0d940068021058e03041e08dff0c460b3c70a8e071c020b9c1d981708783442c1b242e580b237dc01082c705c90d9601487e885cb270406d8e0714920d1c6ff4291a5de04d20bac0a51c0201c4826400d89aa0034783875d1bae05d470185972151003602c8df700520b1c5e38bc50522381c17280a7035e06d46fd8df901ea03dc6eb845b0c3203640068e1485cb01646fb80dd02650a4602c8df701ba06ec099417580b237dc06e8175059a0b241658e151bfe381c7008e130c123d847b787831685094648e8f6082eb0b1c140417182e2380c0ba81b99efe37fa0bac0591bee06ec0388057014a0d1c0dc84c509c2138c2a08e111c2a41ec7b4417180b237dc0dd807100ae029401482511c1a05c46ff8347052205d43dc8fdb077613246fd8eeb1c210a4626284e109c6356c70882e51c2905c60b88df901ee03d402c8df70376015c0138bc7178a187414880bf098a138427182691ab6384470a833f05cb0e847b44291978a2f1c0b88df901ea03dc30e849484a305c46fc80f701ea00a45e38bc509b609446ff861d08b5094626d81b980b237dc0dd80a500520d1c0ba87b9078105d654687eb1ec105c606e80591bee06ec0b88175014a01c412881b91bfe0d1c2348e110052116c3008f610f3e4b4c83d83bb1bf5094627084db1c2215dc70641b980e206e402c8df70376015c0528fdb0e963814136917b1bad06e601484c50372188c22d41b9898a38542658cfd1c1905c60b8878a80cb0d1c128405980520b9470a83f50b3201941728e1505a237fc700820f014a016496c825280b301941728e1505a237fc02c80ef1bf20b4c7038e01073e083c1668e030b2e06e405f806f014a00a43cd8a8d1f623f6c14884c70c860d921fac06505ca38541688dff1c020b34701859705a6381c05f80ef1bf203cc0788bc7178a180430c86851c150b9603282e51c060b247008dff07ea1e6c24c8601169112661fa879b00ca0b9470182c91bfe380410792c900ca02fc24ac02908b50fd60778df900ca0b9470182cb1c0e38041cf82c91bfe083c05f80a500523ec414886430c920d9624c8e0c85cb0d9470582e51bfe019405f802904c6116a1b2c2e51bfe375c02a80ef1bf201941678e070b2e06e403780a5099e40ec7d6836507be33e21b2c59705ce384a172c597014a006c0138365099e1f5c705860108d638246eb8e130d462eec947875f1f5a1d6c172863b05261794702838d04990d962cb8dd7037201640778df900de02947ed8065017e00a41b287711c150d9622d8601188d06e603280bf016203bc6fc80a50042026405381b9036e3844703886f059e38546eb8dff06ca38647054365858e00360068e1280cb0084163862501820b041b28e1500420b1c31280c100ca13447088ed90d1a14046ab406581de37e40d683f51c16125470680650c023dea032c61b1bfe01640778df900de029401082c70c4a0304061903b0eca0fd470584951c1a0d9470a80651c0e00a424c86430cfe4b1c70943f586ca385401082c70c4a0304061861b1bfe03bc6fc80a50c2e133c1fa4495892a382c1b28e150996008416386250182030c0328e070c3637fc0778df9014a0374014845b0c021d4497e449586ca385430d8dff0c2e1e321b2c021058e189406080c300ca381c30d8dff00b203bc6fc806f01e603c40528029178e2f1424a86430ca638343cb83650a061b949528e01067e083c391879b151a3ec46258fdb052205ac2cd4365858e03bc078806506ca381a3cbcbc5178e0b1c07780f101e6019470384950ca6383430086190f1a382a329c65306ca1b9224ac021058e189406080651c0e03cc0788029178e2f148be869b0c021864705878d1c1a13ec24a478d80420b1c31280c10186186c6ff80ef1bf2029426383f5a3a20fd23a8c05900de06e43d58541067e1e341ed839b1ed5166e32185db0b350d961b28fd08c4b189430d8dff01de37e40ee8e1509aa135c2698e0b1c22383430b85771bae032c6fd814b1c1e14ec7dc8b088c4b019470386251c0a0d64965462581de37e430d8dff098a01bc240c0a500b23f6c0b8c74b259d01960778df901ba05c4240878d00ca139426f86251c2101960b881dd01de37e430d8dff01e603c45e38bc500ca180430c8e0b1c021a160db80a50052083c1cf8a591692131c3cd8e0d1f621264321829080cb019416385a680cb05c40ee80ef1bf2186c6ff802900420b1c060850309021e3406e8e1100ca18967068f6b073e38022cdc48908121662032cdf90932016432180651c01140e2818e11099a16669798e0a8a070b1c34e85030b4912060b8875d01de37e40db806f014a186c6ff805903ba150401082c7098a4b9406041dd80420b1c0618ff882e303bc6fc81b70c3637fc06e8021058e385424080c30182135426b84d31c16384470685770b3614ec70781710fb21e5c700417189ae38442698e0d0aee02743c6875102e216640ee814b1bf5166e6a487df0b35120670a868501de37e403780a5036e186c6ff80590fae40ec3b284811c2218943048e128c4b02947e186430c4912063eb80290fc6382c30d8dff0c2e01640778df900de) (ReplayFast.packedGroup 6 0x4e2cb8e03058e04cc1408e0b019637ec6fb80130a7e383c0aa8e04802737dc2cb8e03058e04cc1408e0b013a026404d80f71c22028c02f8dff0c1a004c3e7845881ef37dc2cb8e03058e04cc1408e0b013a000c07b845d00be18346ff40038f9a1f44783876100063ef2099cdd7019637ec9708df70b2e380c1648dff0596381c1a382cd1c2a18247008b491f2e1d5c3cf8f07013204cc001c00300d103de16380c30b2e380c7f68e150502030470584d319a2102470640a588d638246eb805500c20b1c6ff82bd014a383407b8e1500b2380c13d8bbb0eae3e5c0b38e0702e237ec7008723068e05246fb41718b2e000416381b116ee1d520b3c2c700c20164701859709aa0b4c8f480c10d1a3b646fd85010272355c7084139836634fa07bc46b1c12384c6ff86091bae00dc07b40a59bfe375c2358e09006e384c0528e150c1203de7008b491f2e1d5c03440a58826375c2358e09058e018402c8e0317761d5c7cb8e0116921804979405981b63fb2007c4c5058e16940978f3e800300a40008e0b01ee37e400784c5099a131c7088e0d092613c42d1400f81ee37e402c8df7014a037401082c702ce38440ee8139001e385417384e5018203641a08dfb1f82380a007c0011c1605c46ff861702ce384409c817503ba01646fb80a50042003c0d78bc31bf504e60ee81711bfe00047058139041e385430b8e0116921e8c3e88d49258a38342d08e08827302fc0ee81711bfe059c70880011c1601646fb80dd0132165c70182e5059a04e470a8e010f06185c6a2420f83ba05c46ff80591bee029406e82d31c0e38040dd834711f907760b38e110002382c02c8df7058e14fc70781dd02ea02fc7cf41dd8002382c02c8df70a7e383c0b38e11004207740d78dfb178602fc1df41dd82e237fc0008e0b06ca381c0ee82cb05a6380c7008e1500e2083c8d441dd83ba05c42408dfe86cb000470580591bee05c46ff834705ce4b6405281710f5637fa0eec1671c22008416380731c1a1374489417182ce38440ee8e0100e202941648e030b2e01646fb8057059e381c0dd877f0f1e02fc16381711bf60f7c0dd92e90b3d05c60ee80591bee02fc0b38e110002382c0b8853f077e383a0b8c1dd0592380c2cb80591bee0b3c70381bb1c0201c40b8425989ba3bfa0eec1671c2205d40008e0b00b237dc01082c71786135c6fd81af1bae3b040ee42518eae4b3a0eec0011c1602945e4417580420b1c06180a082e3029406e8bde82cf059c6ff80591bee06f47bf8e031c0a165c1368dd71bfa00d40ba416782ce37ec0008e0b03ba385430b80591bee02940b880cb1bad05c60de8549001d059e12c8e030002382c0ee8e150c2e094402c8df7058e0d940b38171067e0d1c1e88e0684a3000470580591bee03741658e011c0e0d1c12887f486cb077470a82591c06000470580591bee03741cd83650596381c1a38f6907c21fd21b2c0011c16077470a861700b237dc0de854901ee37e40528021242638343e7879483bb096470180591bee06f40008e0b0a92029406e82cd03ba2f7c173c0711c0109662cb816780b237dc0de80011c16152405292d9001f2f5c007845e81ef03dc0b38e1500420b1c1668caf02ce136470a40f79c0601646fb80f71bfe0b9c1a38e07067e09640b180290036008416383db231e3f42173ce0304b203dc6ff80591bee008416382e7098a030406c8dd70f0237ea173ce030b2e0d9212cc59702ce385407b8dff00b237dc0008e0b058e02fc1698e07068e0d9426692fc82cf03dc6ff80591bee06d40008e0b014a185c267816704b2380c2cb83f5068e0b9c703425982ce02fc0008e0b01ee37fc30b80591bee0b1c1658e011c0e083c7b2834704b24c0a0b3c0011c1603dc6ff861700b237dc06e8021058e0f0423480c30b2e05c40608e03068e135c2698e071c0a384470683eb0fda059a234c0011c16133c07b8dff00b237dc0da806f00ae029481d8f6f1ef22f8c6eb43f58002382c26780591bee06d4052806f01ee37fc30b87aa8783000470584cf01ee37fc30b80591bee06d403780a5067e1eac0b8c0011c1601646fb80dd00420b1c06180c109ae134c7088bbf1c1903de0008e0b00b237dc06e8021004e0b1c07b81710186165c70182c914923fb4051826909a63854708833f1c1a384c3038bbe82e305c402c8df7036a01bc0008e0b014a0f0470a8e131bae181c2a543c180de01646fb81b5014a015c07b81710a823c1c06e802705a209a419f813282e300047058021058e131426784cd1c2a3844168891281ef058c02c800101ee058c0b882cf078201646fb81b50002382c06e84d9259e1d5c63393048783000402c81dd01ed0d9602c8df700de06d406e80a51f5d05c60b1800100b2008416380f705a205c426280c101b2036c85b8dfa82e30164000816301ee0b440ee860100b237dc0da806f0002382c052854b1bad03de8ee910d0c4e1b7c07c400180b237dc02b80a5178e2f141b2860102e200046ff86231c2a384c07b8df900de06d41e0903b0eca3dfc70186a30d050f061b280011bfe098c01082c70186059207bc0f501ee1872000cdd706ca18040008099001b380496a8b48800301646fb800d068e381c05283650c0205c4173833f058e38140008e0307d60f62000cdd702e20d9430080a50b2e000462342e78596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232e4658557116d1d9615a80cf0ec9314e11f82f5238640341584c478052007c0964be3803200845f14c3fa28e1c2a3fbc7f70f252f8e096815c923b08bc11e802c8fef3ed440242c3858622920ddc3b30fed04de0dd813685870ecc44d42bf85860afc72f43a38fee0e8c402891d169103c607892f081eb03d40c04bdf8df6288a410c111024200b23eec1ad10411e7e06c879e8e731ce43ee4bd7835a4752312c0370c4901961618064979f01c492b4483898e120a3eac5670fa91e6e39e879a8f471cf43d14bc78ce241e25e2c62325d9029606d80a49213161c4844bbf871a314a568cad123dd2e761658f829717134c63f4b778a76447a548c37f217912060ce8480892b065c24a4a318cc228c2546c65f21591b4638d86d10db21a5431684e31e261ecc0054a87863e4582533c66b055d29662b18c7a925303345e64913863a453247ed2c104f523a60688fc48433012c10c4821818e37aa402c1b5248101e614b80788feb01740e48ed88fdf1b547f747ed837e363a3f5cb8b1fc91fa62a98f148fbf159c62f47dd802e19c4770478d8aaa3fea17cc78d05f11f663748da88faf15c439947d58242111c29a47b18ba63e0431382d10f611f3e133821c8f973d7c481853285cf1cf465982e68f8f10dc29847b98ac6301a3d8c4e50d351eae07d88e88f471614938456f8ade0e6438b47a1839605fa3cfc4d902cd1e76168827a8f3716047fe4797969a05a446e479596fa2e0c33a8b8086f30de4910811f1e591e3e03b82a28f1b13648808c3b01b2059a3c1c5d508863b123b8c5870a611d960388d0e8eab0c2419647539cbe0e7c7314751859e09a21ecc1cb07b11ce63318ee08e47046c0b0420384061a1207bc66101ed1ade28d86c68d6349dc2f846ad82ea18a2342c2fd08011a0e0d781e48cff1ac435687308997110c923400f8996003a329c4cd0b5614ec22b92750ab110c62f680691d7e10c2312cef70ea6256230dc0e10ef1167e2648d128b37069402281a28b332e747f5459780e6370a2a5c055056e3d52281c38d0b02048c29986e30a26145491e44e1a512407485c44c586264724792449981d205f224ac0e9038205f2240c0d108d30114047445f8e720f4222ec65b055e137c7b843f5871a430a1f5c665055d0f86335823d21250f4638d8c80878347b489e8c2d1e0246c21dfc13d063641d21ddc68710890e86345892886e3174c6df433986260de408f833886cf012c0ae43658476294a1b0c05f05a2437a1aec4d31ee50d5626e8d2e86831c9c1fd433b8b222ce2173c73d187d0b9638e900f07ad0b1e2208bce858319bc2fe42bd860e432c7f842598aa6431a12ac5890a6611c492142519522055a123c1d30b49083e332865a83bb091c095833a8373198c338801682f71c7454341758dc21b4c1b5416785a634ca0b2c0cf03b9030e0c68370814b0b3435b40a18956402c635400f880e341a001c6950d3a137c32d40018002028470182b51c01000600180d902ca37ec0078e0b014a4b8c6eb80a11c06000400180c301620b1c1f687570ebe1e947d68e01173e059c703400182ca029c0008df70006030c6eb833f02ea3e6c6ff41758006375c06c80db02f637ea007c0011bee000c26680d9001e38420b8c3150675059e10687ca82cb00046fb800305ce05940d782c082cb000c0618dd700aa1dfc66d40a98b720962050c0db000500362aa855714cd000e054800d1c16000c0508dff056e375c2cb80551c0201c40b28fdb0e962eec2358e0882cb05940068e0b00c2135416380c105a6381c26a82c7037e06c470892d11bf5059670a80a9000602846ff82b71bae05c470987ef0d46182434140a9801a382c00180a11bfe375c2cb8e01015238542358e09006e1dd43ab8e131f2e18245a440a98152384400180a11bfe0adc2cb8dd70002059c703800d1c16018443740a9800602846ff82b70b2e375c00081671c0e00347058061058e13442648e151c1a0b4c5a2400180020b1c94d8140801b000c0508dff1bae165c709860d001902860508e0105a2385400185971bae384c35192cd1bfa1f5404e86430c921ec4706874b0cfa2eec70440a180be0b1c5a28e0d0152028470540a980be0b1c0b240a180be0b1c05480a11c2104ce24d84848153017c70980031bae0b1c06084d91c2a181c15d92f70f41027615a92d68007000c701401384d60aba001ce130372000c16386090c1a385470582cd0fb9000e6eb809d00ba017c0308df7002637fc7058003026620841a38e071c0a09c46fe820b006a1dd43ab8f871f2e05d41298e150152412c22e8e10826702746eb805f1bfe0174009833f026637f41388e048007375c04e806100be37fc02e80131fe6000c19f870106de09c46fe813384aa00d440240039c0a0274099806100be18ac6eb8e0b00ba37dc8258e11099a000c22e41339bae017c6ff805d0026381c1618166813b06e41078e15058e02740608e0102662d247cb8250813b0b146eb82c7017e131404e879d0502382a04ecdd7013a004a107c2c700b1077615d8fda82f70d8419f8e030b2e00041638fa91c0e0f7c0ee8e0506b60d741aa8df725b605ec6b241dd86c20cfc2cb800107360c6c1dd87b907421d2c7dd92db06ce37da0bacf971f0e3de400a8cd082e3165c3e341679bee06ec3aa40f78baa17f204ec0cb19f1) (q (ReplayFast.packedGroup 6 0x2488d481f801245521c2c0090709207600491268d1b00243464819801241fa40ac009231d204e0048f009023002469b480d80122962404c009184507c600481f0900f00245e14801801221ba3fec0091381028e00480a28fab002477140c1801203023aac0091db100b6004802c8d63002476946a7862a0e3464745758ce235e22a1c80321de32e2295c06123f512d611386b087ef148419543a38ce2022c1574397a3fe1a9a1cacc2f0e150d4618783b30dea480483283a306a1044e79d8db0816b450410740618012150a02fc10f00bb00244b9405381021efa012c6650e61008e21d87708043002409281128013014c00483951c1e002200cc4050859002601080530726017c13c80090486204c10f801901f60cb43aa8307105632fc412401980a60e4c02f82790012090c61b839680130084400805305fe21d4178839300be09e410f80610032008c42f824d0012153c2ba87fd1076142429280fb202e0cdc7f9886880130064029839300be09e440082f100460934376805d00110086400805300ba201c01080b50dda00261c587d502be014c004806108e6009425a83f6816b0084400805300be006401182f10726093413c4021900e02d4029805d004200641c99205191a07e4295812c816b014c02f838b0169201e400880700a60e2c2a7805f04f220249018e05183120264048f5910d52026121805305fe2044404880d102318d431c8866901f0e2c405c73d1b69202602982ff04862172403c56d072d2006029805f20691ffe0948c0f0dc614ca309c6e31fad164e1218ff087233ae473b860d1d6102b60948e0080a7014c1c180ac8173375c71f40ad815a087c309859300a60e341c880b90b26184c05687ff00a60e641c6821f00c2159c239841f10021ed440948018f6a2044693880e8fff014c1c6821f072214ae03087fe87231ed440540ad8c26164c029805f00ba008400c80ad0172201c295838d04ee3efc337903d088a0e4409690491da91ffe2b38dd48a57201c05c86130b26014c1cc852b107220d441d8639100114ae029838d073201742b3815901f614ac6cc87fe8a5703ec03084730a5e14ac4048811225621d2404cd931011203631b885a9013204c31c880e872301740108019107615c41c8812d02b1201e0eb882f00be426413b48019b3220ea056c0ad017313f440040ad815a3e2c309805301720e6441d40b980ba159c08e815903ae0fa441740ad8c26164c05c80ad00ba202440386f510721c2c31c8637106a47c441b480980a63efc7d248078ace0474676815903f61412401c08b0ce20ac2400c84300a5184e029838d109a164c309839700a60e6402e856d03f6056407d90650fff364c40947fd8ae22122309c5930c262004029838d20be2032309c613183e164a04cc0990ee9184e2c986131006014c1c6905f1025165640388048b2716542b6805300c2164c3ff881d0c26209427e882308e6456431c881f071a111440490611031184e1cc80528b27207402985930b2a15b402e81fb02b2047440c85091885165640e885900a60e6483588248b270e6441245758ace048c646410582362cca05ac24304f1014e02981050aea216405a906b106102d605a80ad00ba159c646815f023a081a2bac82f00be01742b6815f03ae2fdc2ba85930b2a15b464680fb106516562b68c8d024620322c9c57500a620c22bac05d0ada057c0fd80610c26164c2ba91e28b27018402e8e351c6e14ec71c457580c214fc29e86131d2d0416707887880a7383c43c805310b215b464680fb20da2132029cde30aae014c0828f890dde3182082c1ff1019014e02e832510aa03ec6c3881502ba153c02991a100be01741b783050ae9014e417885500ba03ec0ab81d700be2fdc4178e0f10aa361c02e80fb10b2055c0ae854f03ae16bc4248be30b2a164c0828053104915d65f6832880a71ff402983e507d20ee42ba4de39c0a31826c3c0fb186f15b46464be380c201746f185491bdd215619285191c1e30dc42a8d8710b201747084855905e383c61b83250a320174010884902be05745f181d7257606140fd88551be238848b387889c2338440af4c378a9e30dc424856d194e21625fbcbf706d1385609492431c271b8c19b4e1183f62f8a707cf8d1c1e02d4056805d0ae245fc3f54e0f99560e5a706c4451461382e32b80169c1315247234e079bae38f20ecc04d03b1381637986f51039380e2b387d484070e4c10147d582460e2c3ea8c8d80ba05723eacc8d0dc60e2c70187d48943075c25047d58faa488421b921e9c070c5c64646118cda1842221c44322ad38062c485389bff465c4d14dfd8cda3e526fdcedd093137e62b08df78b0214e26f5ced30a6d128e21284a29baf375c2a4853d1d55375e756853f1d65370e231910c9b7f208429a417f82fe03e21bcc379083247226d4c1c5040d363e1c583f8897f12fc5e84d65841e137c8fd4d5b95ca2d8459b855115fd35263ba87fb006600026a2c53d100934fe0668e7f17750b0e16188a09a6717842f188209a5f26442a989829a272df45c1863316e924f649e89470c6624e2687c1c30281341e019895899fb133467c407180e20ad47ed4cf992c200dc4564cdb8a7614f471d4cb38dae1b843144caf8ac642847eb4c818ace0b1a63fc5e3043931ee1d88f1e832703ec15480750325) (ReplayFast.packedGroup 6 0x3c5e06a90d89e0344545a04ef383f63f7c5d34ec19da2087c7604ee3883e45a276cc1032212416a760cec122d13b4e1d681cb1fcd3b0620f91b29d7f0f1c80a4eab82ea2f0a73fc0d910cd37ae76a8a0e9bc705440a983fc97ff02cc1814b09859a09ea21ec43d22ad0d5e13e835704ed2a8e2228bfe917b2a8c5848530846b087c5514175917a08d40ba844514623b042fd4bff8ac2367c5518b098a26145411945fb888a159c7a985d70a263c5a29bc5fb0bfe1b7c2eb85d90e5e208429b48bd96123afc73f863702ea2c247f88243117a26c2584c8bd046a05d47698ed9161218dc723897a9613391c4bf498d8fd2263245ec8bd1cfe18dc0ba8b091bc62bda584c8bd1cfe18dc7698af6917b39fc76c8ebf228a05d4518841f1fe2087c330863707822c242a78eab0aa6410458a8383027637ac45e4b0997fe3e4c5844ed99cfe18dc769914517fe2cba769c23502ea3b068c2870104ca3e0427187b31f0a40a275fc1751bc728c47f882450cc244f438d86e90e0209947c0846d081620746f14e7f846a2c0411a90651671391e1218a52990b419c46a4233848a08cc0164c2f87920da23d8d16908e23e54397872722d23fc42e2846b0f612a8e2fd85ff0dbe30ba532c0b1017e1412457cd4f1e36141211ac4fd04691b66410918c8b67006c2288c8523b61ba42fb86df0db21b4c5324411822a490a11ac23502ea199c1e0802923f211147238f52846b08d40ba8ebf0cce0f041c1813b021a391c0ae43018aae2a8a11ac1750cce0f0475f8411046a0e0c10f813b00520c047a9815d02be107c07d81d70b6622bc4c345b38b6614a457443019d7e391a11ac175046a0e0c33383c102763afc2fc91d70602391e2a78e7e846b48c411a8e469d7f05d433387010ba609949508f8094e311142b38ebe94d30dfc1e5813d06d1261e7d38ae8915f155c2a988af2082261a006c00d14e2154c53440eb81d60572208c31308210ce686c82ac8497092c19c4ebfa3b617dc36f85d910bd32162ff85f908a220ea308c44b190a4962180c27d02be0c046d444fba3b6112c30885f70bb22082275c4fb09d603025b3c0b3017a081a1dfc79f02b105d60ba84fd077d2ae655c8b669d5715542ab8ad2877f3aac5ab8eab077e1bc47998b269d630bd43f04823886e208a755c635077f0efc597906b16b93a5e59785551cff45143864e778786450a723c2ff15220dfc0fb883507f138fe39d83410d7138f6469893b00ee2afa71dc049035108d61e583c91c2107760ee82349c6f159c314862b0dbe177c2ee846b10bd38d60b48eda9c43159c22384729c2f11547ec4e1189de14040604e0f879a0f3c060412b86d60dbc1e68a46822f04ac08b4e058b0e10ee22685330a6210ec410444d8b0e144c3588821089a14e26f8c5df0dbe17744108532996749242994b9d8e5e1ca435c4a65843214da1dfc17514ca13f41df4a6586fa0bfc94c43bf973a05d4659838304ca41f40fb929904f20b5c17a8301043e0efc45289070f1e13cc5324b9d82ea32cc1d88383173937964c8906b134532ce1c182650e0240a46f283691966138c09e806725312e7679a9298877f1c045ce83bf002e030432f84da973b2e741eb813d06de055c08c881c9bab074c06041759baa18e40ba8b7b8c6a2dea6f7c63916f51ab6074818082eb1c04132907d070636fc94c82790d5a216c0ba8ce981b60c0a0bac7010706099494c8ce90dc205d491483cb08ca0164847499f933e41ac4c64a7d94fa41ac53a4deb83f6057a6f1c3831b7e09e4426802d1baf12dc2394117822e00b26eacb730c6e37545b54c0f86fa08142b6815f027a1d541e482ed181d37566ea8db70e0209941be8dbf040a41f4674856d0dbe1b64366827904320582262c70104ca0e0c6df86ed191a13126eacdb720fa099438083831b7e4a6413c885b0d5a13fc18146ad8e020b2c16686ac9b7f0c7c8ef4db78c5e2d5a6dac2672399361e08e85671c2d33a61bf929905da09946748d269a6f15545914d3386260dd463280e706dd349e3808629239a119434d4ce98e02099494c862905da0bf43488ce907960302674c27b06d20bf409e80c0991b090419c4c659032485a621d06b163d30de4678aed20ce269a617c72f0a6130b620f8cc8984f0e4c1734bed87262fb2611c3150712323a406c3931019307e3438c64981f08146134bf78116162c0d24bed8e7a36da3d1c5830ae90b9e10082e70f452f8e348869301812f0e858870c89b71a447ba84db176105fe09d817e8a07158c2814b45883e03ec8ba4a5982464a524e0c2e905e603024b9c0b11de524762c485330a2a069a43cc41f1c0121d62c885b0846b08d4358486f84be3df2435c16102ba07b40a04869859a1e72035c2fd00d5024e0698092801300246f548678012413a1bcc00906f1217e0048dbe90bb002469942198012086242dc0091239208600488208f3f00243cf42e780120b9a17cc00905f1019e00480668a070024281435580120d5242cc0091fa5131600484c4874300241d0485580122d12426c00919d10166004805882cf00240b3484980124a2a421c00922ed20ee0048c2c80d7002403548398012486a41bc009234d20d600491e890670024909441180121042418c009245920be0049220878300241e0482b80124242412c00923250f1600483c49047))) (q (ReplayFast.packedGroup 6 0x444289885e8f8f1b5461986b08027004c45287c708c611ac6cf8df90a2a217e42d885e91630cac81983071389217e43788208f8f004c755854f114a00342398447086e1f1c31591e700b209dc117885b0d6204448c647c7914a3aac2a78473088e004c2c0805184be0952009c00d14ca0a2c755854f114a05d4009846508c611ac6a78505015e036406a8fe500a238dc13b86d5045e217a009d2330c56388412f86b10f8e1cbc009924c80a3097c136885f1042014435848a5a3e2223e0068eab111e2c0431c8af0914305d44f6863913cd223e0ba85531a5e27f482f88c290fb2b9431c88288fcf072c3dd46518c5640bc314846b14390f86223804b0a710036279800c84ab1ac43e3400d801a0bd4328866b02ea1f9c1f082ab216208bc3588255022a216c21b8c1910711f1e89685670f8e208243dc2f50cd60ce2431c66b0555206e12f832104391f9e006866b219d1dbe31a8a568d7b05e40164697903618d44cc855712f1194675584fd0b65173e2ab8ad48b67261c2ab911687c302141f041a18052006c41b41719486154c51b40978e1a1af437a86f1235e276c6d68a0c801b13f404b8171082213cc374866723e600340ba87050a020f04912801b021a02448a9854f0fda2a043f283e503ae056407781a08823199c2c49209088a16cc36f8411107505c627e800d0a0221ac04b85cf0b12005c34b854f09e619440b8863516de32144d5417182e224fa328c1290edd173e006869709fa218a1dcc38d0236474a0c8d0c50cfa11ca0b8cb6b21ca26c204bc4fd02e21fe40b885010fce1934006886b0fce13cc0ba91a5077218d471e8b6f12762a145ab88d31356173c0ef830707d206443da8b41052a025c32843b9801a21ac3f3817109e62dac56288d7077226c2435c175142618d450c47f98cce29c20b8c00d02ea1fe434b88cb0fda218c33383c102e2261c2ab905f134505c6191817090c7209c31a8829a13a2bc2413caf70aae2d720b8c243075a03a40b8481b933625ea40bca030aae27a23fcc1750e0a1f9c34b88cb0fda4adc54087e51e3e2d7c7668a4c8fcf00340ba879f8726088234bc175001a454a110c2ff04fa09ec34b82d1059e38fa006c00d0442461c90584470daa1ac42358c328edf38047e4891c8e0f04a470a83370d1f111c21b881e85b704742b3920b0a2a21aa092cfc903510086092824104620082006c4fd04421a3c00691c5043e090c3838175002e1f9c87187b5221d0036110868f05b61fe40eb876f002e05d4006879f07c91fe62a78723871a1c8a3f6ca0b0aae27c23f3ca0b18c227c2347c1750d1e3eac20f91b323791a3e27981750d1d049619a833d024a207a347c70d1daa1af43478a128043008440f83368f3f1f943f3476fa44a0882347c9e11b5a27c21a9c2ff0e76440420081c507b6098c13d42db8442005c0ba82db0e0a3b5495b8d2f130e439484e42db92be27247b08f468443088481b835305b608840ba88a5110a226c46c8ecd0d1e228216dc4fd06a608840ba82db0d1f0e3434742db85b60d4c3b7822085b71e7c1a986010d4205d416d8ed50c021f9478f8ae906a229323f2c3b3146e155c52642db82ea1f9416d87e71e3e282a3f3ca370aae282a16dc70d0d7e458c4148a13104e23e44e48a0b05b20b6c1428d6103be16bc78284d10fd91f960ba90fd14151e7e1a9822102ea00343b7c38d0edd19361c6864c801b273c37a800d0e191a3e18a8645166617441d680e90d1e098c8ca88188edf1404326c1230ace05840ae81c3040d174618a901507b30f641d64353844226541c49263038a0bfc13d82631c2108860ba822123f20d4c288c95f0dea1086697870c86a708848e2821f02ea0d4c3da889a86a708848e2821f23f21ed410f8175208227c2110c22109fa37921a7c95520d62542141cb9d051e1e7c20042218442108446990e511090886210828309e6205c18386010d42144431d87e70fca0cac63380fd02020ca427e834f044224ea1a7c30706521bd41a98b5716de218c55f8b4120d61d0c23e834f0ba21dbc3264511a1ca243c1dcd0e5060e1bd476a832b0a9e03ec07e81010652088c2f486c70a0e3f5c6348907126a2514497906b1e3e11f428887f907722c2c5f2481785fe1084213c307129a0ca2210c175142605d447c81750506089c197832901f61b0c2f9841f1bf20c36505906b13f90a8e500906b13e50a0e43d898310f605d4141888f1162439443e428390f62bc443d84f30c0205d44ab828321ca246a141c30d11d627444e589eb1036205c113807718e60a8c16c82db1a4a0a0c16b842708420b546788b0b1bb637841368dd892af21ec17f894d0f6a3d624a6c21f111b0e4c13e487b90f613cc0ba888d129a3b542a98988929b2534279887b136a3f844b8494d90f634bc4a64895872622524a6c9ab0bda46ca44ac2ff04f922364a6895704b2254243dcf6509e605d443d87b51eca221411388d290f72234448889521b621ea7b2d05f020605d4864855321e227ca7b0c8f9044e284a7acc17513e13d5638686f30dea27d227dc66d09f532161838dcd0a0e44aa29bc41f043e14da629c66b18a50ce619c82aa95e72bcc6428b5881a303441564f3f87263c9279dc3931fc93bce2b1811d1de638021fac24307e93cd683589f89e6705d45bf4f258b12047478dc1f904a1) (q (ReplayFast.packedGroup 6 0x7fe178827c812f22242c588268027308c00b400d82ea003431b8097002607fc4f4906513e907fe0ff888f0026093c0ba858503f6421c2b691f1112604341e087270b8a13fc2768f39039a169a0ffc013001a18dc04b817503fe205c7aa41ff82ea004c04b888f05521fb40ff42a98d4e223a009c88f231229c4154801283ff05d438681ff20463b044f1488f812e00340ba86391425140e2aa89f2812f1bd4386888f1162004c8c3844724161ac420f809719da140c00686370c7222e45a8825f116522e62aa8b21154a460c58348b393321ed410f8f7c9163223c0918e030ace140c1c68efd08421c1c0e18f308a07223c0ba85610b02140c009811d03f61a5a447c097001a18e45788ed5012e00342a98639164d22261c98f1a8c9b20ac1dc4421871a058204bc09708423c3c39784450c99025e04b8888904f07e48e98157012233341018729237110863538013084211142c4864d989e22f2210c00d0c6e025c4138ed48553159c091872f18bd025e3538013154605d444980fb0dea364c210400d801a05d404b880f111e193415486f5012e0034458920b0a0e267c1838ed5121e1b1c2f48328911f19341548097001a0e34383888e8c9b0aa48c488b08553025c00982a90ace048c701838d0c9a03640b0421d905e009c02e4097801a05d4459809713da41944fc409782ea003404b8013116622e411a895b023a37e48c6841f088e10dc10e87c69173025c0098175001a22cc4fc8175117241944f648b9823a379a459c56d02ea025c00981fb0b0a22c408e869691630034580800d1daa154c59c48938b0a07ec2b6869782b205846668d1e812f15b40ba8097023607ec2c281a3199a3bf204bc6a70a0613c4127800d0d2e05d404b906511722292353c2430d4e0e3419a486f96f62dca407cf35140d1a9e37083170632204c1bd42a5854a330234bcb230c6a2caa127c0130d8a093a1a8c15f10be4bc2127c0130d2e093c2b6863902ea1b643008af10c720e340ba880f11d6154c539835114760c5435383ad123e33347db81d702bd203e43788e2849f003434b856d02ea2c3400986d9049d017e1c6805f16651b661c68205101e3f940e79204849f0e3400686d9114a22c44508af914d6093c48b8ecd112628ca127c38d04761a9c13c8a33049e4802458c38d0c0200340ba855313f22cc453a8351147e224e5998645021e087c40c8d2508c6238236cc00d02ea1b64449886fa0da3c5407d841f02ba11cc0978e168db33b544fc469780261a5c362c5d3071a22cc1bd8bfb0872207a154c00d15ca0aa230ec241023e2fc2193c6c50c6e233210ec5610b0237c458686eb1436283c2e58d25043e0c9c19588b1060a1c7443786d90c3a0872437c86f0d610c9e07d83271df6463245bc41f21a122ce122837091273b54450488f90fa3b52362c8d50c6a233a308c2dd0f1d1446288910f12ed14462ab90fe884f25542ab894e846b05d450786351429004e2138013210e19b40ba8235240e184211ac4270026132c10f800d09e2421c0ba82350c6e26c43da889313d2205c76c4235843e26e411a88b3118e35b444b42358f6a281c4f685571db1004e2138013088a144411a89b50d8a2a8c6ff46c592e2264407289968a232a8c0ba8511140a41ac4fb451182ea27f450589e11b4627fa11aced5060e153c11a83288027004c0ba851080271b1431b8013084e223c45f88c320ca22da45fc307208a1ed410f891b15422bdc7718cc8911f05d444d817513fa41844f848898b663b52362c175001a22244dc8ed50d8a22cc2a988be9113256c4f68897020641b44fc46c5a0be2c02213c175084e18e444786c5142626ac76a854f12f11b1621386391356223c362858109da109c31c800d02ea284c8958d9301f637e420f846b11ae2362362c4270c7205d45098ed512ae2d5a213c889084e00342788587088205d45868a21137205d447283070f6a1b1494e48e5921e37aa444c00d13720034009842702ea288476a8d930f6a03ec444841f0bda37e44874889911243944a0890b230624aa444cabb126e233a213c00d0026109c278891c884f25ec21388e512da269c444897e884f0c1c3da8427044e17b444090d1122d25ee0ba8a0f02ea23d445088971fba277249bccc9126d25e689f82c692a303ec6fc48899fba2222213caed208a233a009c427002625161788bec884f004c21391f7201a377a213c9510c722514009817512ae0bc44cc84270545255e2aa8b2692a325140068b630aaa2ce24a6ca070aaa27e24a2c2a90c7205d476a82a2923b003443e82a8921f34dc5a94907933a148a475d0e913cd2296576855316451a5e006817510fa0aa431c914885530034799401380260aa427886970882159c72185131ea51a5e5e38175234a1c14006870d0d2e2c4c579863511490aa615488eb088a47da475c013055223ac483841f11b300343828abd11b2127a483c5611ea6144c6cf48d9801a23646f78ab891d73aac00688d911d618e46218b5091d72cac2aa8b5891b318d431b8b728553004c447823f23ee107c80688eb05520b5c00688d902ea295c31b8b390fd228da475c88f23ee004c89c88130cde08fc0d082ab07620b5c46cc00d07c62a2c31b8a6b20ca29d2452cc3716a5217e0b080e702bd004e452885f0025235e36a86df2331217e2b38c811c86) (ReplayFast.packedGroup 6 0x3c4009805f1d7e00a418a835283ab0e240ea8f2d021e0e041898a530b3a08844e7861507f20bfc61d836322010fe60ea83810442273c2ce80f107120fe434a87951d450fe61c4870104ca41f4699422183aa03c470182e502ea08821b1c27b02a20d8c5024221a28a11820eac22103aa1c4c70186a70c3a087407883f9043e10643108b8317022dd44f38d8a8c4300342d7d0b108c316cc384441988c60b942398b81226e2dd21fcc0f10442187410e81d51e220c9c3898e030d4e0fe40068d1287f30fe46ad85b30f2a1a921fcc59d0d2a22f450343278dc21b5c23188271b8507562b8854f03aa08ec1938bc314350c9e30e83890c61080e8af8e8883ab1674110861d043a00ac07883891e22075448787b31b861d4413c41d58712430c19e86ad1e22187410e81d5017e11844e284d9221903c61c486ed01e2080c65f832687e32acc2ab8a9c864f0c9c1c480f116660c5480a8351092a0eb21e3c86f0c6e18e45b54327871203c4599805f0c8e0c540a883271b1e0f1c014835287b70cec31c83c9964e41445a0432781e20e24599805f0052191c18a82ed05fa0c9c3938de3078e0d4e0be83ac8683274419d43278bc20c541d489870cae1a441e240f187121bb407882038e760bfc14183d081e30e240788f2d021e294c118861d005a03c45298353152241f41c483db0e4e0d0410183c90182124419343db8bc227f4532898686a7178483e82ed05fa09ac4e48a6913960304193c4d90cb903c630e8389044203c45df863084430e241a9822081e30e241f8894107e20e2419b861d043a00ac07883270e4e0d041ed8936864f03c41f88389066e0cf430e821d13e6104c2f08657064e000e3ce8002864f1b5c2f083db07f103c62a783f11c061a9c1c483370dae36ec371833d043e3bc430e821d0bc20b5c17682fd04d610644fe872701e2075c0f9814b07de03042ce846109223dd432e841d0ce6107c19389cf12f216bc5044327a1621c241938abd0f1e1aa4483891687e3187410e85e107120fc431083fb121e27f445746218406178417689fd143a255c0f980c1092220d432e43f187e20cc430e821d0bc21c6c1c486ed0e4e1cdc20c89f31ec61c0c13d86210cad10662f082ed05fa09ac50a865b08c6103420c8954942b00a401582ed12f50fc61c483f1040628541768a3b12ae07cc060861d043a0e24248865d0d22271251dc3890c3a08741f885e113fa28766f1890f115d286e5a78b3b16ca237c9068a6087e3187410e85e100520e24393865b0826103424881810b3a0fc423981d582a2051c0ea43f187e209f20eacd8f03aa01aa50cca5f11ba2d346ba8a20942b0e2413e43db921e1b8436b8463221a466434989fd1aa60f6a1fcc62d1eea09ac1fc89fd1215282e5c08acf16063f845ba4a07939e1e547614a0584621bb4632884d1bad27f62478a3893ef137432c465d8bc219724f9c5e10cb5103e231840f08e527b62a78bc293d7109457f49e988ca176c68d49e78c6618e45be49d193a2278c3198f0093c72d1c2c88b2e93a32d743198b5682e7118c7bd84170e0605cc3724955805221643158955098a13642478504939f2d945a785911675272e24885049393198c4c349c5866a09e418b82689163060c92a481f9eda196a141c73b0505045e458840d103e045a4d3ce130a6926762c384c2933715dc5824999891e08724cac9950c12183474d49959cce181c738498b8cca123c94149878006195a4bdc38b1dde000c2f08f028717018432b40f1871603c41fe49779e5a25da4bcce911c720d1c7364977a3d605724abc35107f925562ee862b210210724a7c7012051250619b816102ba0c640f9814081e30cdc0788156800300cc0188000926f09ec3a883fa9257032c0f446859f3a1a14046433b86762d8a48ec6e10839045e08b833686770cec5a6490f817e3722485c0d90a0920fe41f844b0b0e19b48dd8349008e002493f87c292133d2438448cd919a023c53346b78d6e1c22475c21f1e7923968d2870a91c720fc225927f04920022404c80924be030246ccaf10aa62c9a46bd1bf1535113693f844d24b123562e585ef13161b1a467c32109330eb4954849890c700ac17a885b10c50aa637982a8822b049c08a883a919b19ac17d82aa918f0b2413448bf8cce3b9a45ed1a50e11223e062888e80bf0c5402f47ff8de62f7a03cc0c500f110f62c487fe86bf175c21e40f186be03c245cc5131211117622e8656886300d4218459780b6165a2a5c0cd0a9522ce0718a5483d7032c0f5488f807a29123e9c0370b311b1601a8b868c97033c96f41e7819e079a322c66525090b161628e188c63046c04b44c5883a1b543164375809a114a1b7c1f103450b9636284c5102e1c04189826506ee0dbc172837502862652172c2e5102d0d4e1c68352898b0034447838d098a1c04189826506d60dbc31883751c060f240a38e9f114a0994006864b1a4d18c617284c5911e2c3415442e586261c041bb826506d60dbc0e782e5082b191459f827285cb0ddc79683130e0209941b5836f039e0b946df8c8d1e8a131440c88591bf610541d687d30c6122c6120804d0679224e08b88190679223e006881706ee4a6416b86aa904f13648cc464b8b8e1b8432585f0843b0e3440f821c8917122c8cc4817801a169e858870a85530034385424f847e)))) (q (q (ReplayFast.packedGroup 6 0x46c18c81a6861f00ec1c78c92814300ec0108117061e49f424780290b16046c05081a6861f00ec010848f0052137c34d869505a20c5c19386fd061d0c9e009873f0da21e9a18bc58b0966046c0d342298dae325a08bc117007608a464942ef81f60c5a164c0b101661a7208bc01300762efc08b872303da02943ce8834822f004c01d8c930dc22efc193811710ca205c1fa86e32186087c2a7856705de0e2420f82c8822f00ec5df8013064e0f4c08b803b19261b8408d8bbf0702004c32d83630e5e33348dc438f8dc21b8c1c4c41d00410d8e19e81571fe6098c348882a86c317742624353859a0c0a19ec8690d3a2ffc47e43278076324c5df8021003e137c0098327067a31ac0528501077209ec0f68360867b137c532869c864f2efc7f9826318d6193218bca371e5e290a11dd1a30b4902de4f18b5c807700ec02f8029062a004c2e880bb06a5025605780b68077025464786e124b600ea114c6d7043b15c41c7403b812a00ec8b78c8f062e05ce11d8180807708a4278809504760e2404a823b0526004c1e983250076205c8918363191e0e04193403b812a08ec6478317007606020b8c4130cb500ee0098095191e08ec9158ef101f608a42b68381043a05c41e9860104fa118c940898b1c3e37b472c8e8d1d1e00ec41e4171860a29440b883f907b505c6891846308e6107c0b8817286634a0c1554229812a49f41c08095066219c410e8c8f0dc21b74371823b0526004c1e983250e7e15d421a83a5102e0cf48918dc30f2a39747538df5008608a21d2c6e11332196a19ec6710d2a0aac15782e9096226f4233841c8663025411d829300260f4c1c083250662205c4669123067a0d8e3ca86951cba37d401a822980d21d643a28229041a3a1a19ec09504760cc46478381119a0c9e193821c8663025411d8389012a199411d922b191e1b74009873f0b1a35e20b9c529146d02560b984fd01290bbe40b9123058508861108e808593349419e4221902e457a0b9c17309e202520b9c6a7012a32ac177817316ea0f1c6cc8a1282e70254655801305de29440b98817058505ce04a822100260bbc376856d09fe0b24198833701f6043c2ed871b15e20e940b9841f217e149a19ac81717022c0c1e38873159d0bbe1778095044232ac19a821f078e0d8a1f8c8bb15fd0d8e2fa85f1193e1aec3618ac30e120fc41c3433585de0d8c19a43f18a3610941f88ca3158636644ed43f1a2762b0c37c89de87b7448c52b8a37234a172435b8f0885df0bbc1c0809500260f6c38a881709fe0b2410f821d08c611cc20f8d25170108862b1822087b702541778221002613fc1648331066e043c07d821f0e2a176c38d86ed074a05cc20f85f50be61b042938a37160618e450c41738daa1c5438d847302e618644f443a58dca103c28b4331866210840fa8976859309f41648278870f36644f8422182460882177c56d012b004c17780948703090469d4363862e0602187c5dd1e26122a177d16f0ae21ccc1c08fe501b21faa0c0c27d118e09e204ac01307a6025408bc81701eb448c1774095822e03d404a41178026025412181170302205c891830f05850cf64968afa861f2d9459d8acf070e2c0a177c9cf0b3a457c74242c3949e28445b6830f0c25060604a90e7022e090c1208231043e004c1e982c32246060441780290bc20cf489183d305de118c23985a10cba273c2ce80a51c4e3a147598e8b052e4ada177cb751706279c2fa90171585060641780290302273c2ce84611c9e389c0a88614858702541208231105e0e9404a8241046200a42f0833d0dda045c04a824300260f4c87382c306c620a41774363812a090c1d2801307a6439c161821f07b6118c239841f06c617d21edc3c711c90e9600983d3012a439c16181170482090c11886ed0a9e20bc177d0b10bc21c242c6836307a2197c17743638b3a28641ed86391c7a389a177c6af0cad0b0e08b809504860904118821f00260b0c4f6882f120200a42f082ef067b2194412841308e50bbe52882ef14ae0fe464f42ef88c611cc20f8cc90bea17cc31c86c107e2148c54e40f5848208c44cc8a390bc220ba04ac095066a0c5c13c827d05de09a419e811f0d66370c417409580260f4c07a809522460cd418b833d023e0d8c193882e86c71e5434a80f1a2be3a1a04ac0f50026448c08b80f1066a1b8419e811f07a6106404a859d139e3acc71392b7159e01dc46f40f5822e004c35380f1066a1b84182833d023e03ec40b8419012a03d41b183a50fda21f46cc43a587a6396c7268e251be600ec034875718ce38f48de906d0a5235a440284251afa27521b1c01317861fb43f28a8081e30cd419e811f01f6045c2a781510dc20c140098bc322460e9420c80f106c50e96009912307a602541d289cf0b3a389c30ace550312237a309ca4f1ac224e21b1c36312310e961d28a4b113e063c5154419933228e208bc01307a6048c915833704621b8c36b8319022e106489188931172439c07a8461939e16747278e2d1c4e062c46f44198ad214cc3948676822f048c9158231102e159c19b86e10dc614cc4d3872f022e196a1e3c3c71a250fe6528876f22450e2617a827c85930b2418143818176075447e436395f6358451a42218c260cda0eac0bb015e0c0a078d1250a49004e0098c0f002615b436c401383aa) (q (ReplayFast.packedGroup 6 0x5d411440938126003431a8639072e07fc0ba8319071e0cec793438f8c6a21ac872893e81270ee410283d903fe0f4444a800b0726223413c82d7012609941ed8d9911f20e3c44d43db8d5626e21eccab70aaa2ab21e8c3b907a215544208b2e87af002c4c843d1840a21045ae42f987260be21dcc70f02ea18e444a8b7e872f002c4dc89b10677197c60f42e58f1a26420ffc39303fd08161d29217040a0c641be83970676158c0af813d05c90e5e1d28945040a0df490b856d02be04f41728175072e34bc387425184a21c2a1d2c20507261cf42b68956872f49747d0891b020622121c7c22700ee386a1c6c581214d0e262ef881a8627177c189410587320412011c5130045025e1c9809686df16141b740d381a621221c0c54f10f10de6322801b003e0ddc37090b886ef083c6b2849286d719948fd92a917c6261a19dc8d3135605d457888d905490c6619d831906d30e0c9494365810a46b21b0c35b04f9046608c8e3a863b2a9c2aa8ab08633090481f41158dbe04549214313863a1f3a172cfcf0f350b0e811870a854b040c4844275839a0302121c1611a1e0572120cff1001908c6212891e84433dec9798658808f011c152421d8cd62022101c47510d9069e48c89230aa224ca08fc11f156904fe09f89ee831f425c577413f827e27ea0bfc17f13f61bdc50b417f8df21bec5964173a1122b8a0b7cb5511a2077c541413f8aa2282208fc5511555043e46488b50aa2230207cc5910af50176518800c802713c4772400b8dda002c009871d062a08841bb870104ca43e47968a5301ce08c4426805d06f212dc1b0403b834e00ec10b40138016004c1c6822106261c0413290f9129e32346df813d07ae216416986288017002c10e822080bf1594794400b821e002c18a816f05ca002c1108e4706ca294c10f83771e5a03ec18a801300be0eb40b18f1d023e03e40b9411f8016088418a82432552047c1e68384823f4054005405f8016088452982410486198c02f899913e503e61b582c3031e2d8480b8b5a8017002c07c810f89e6090a07cc22105ca03e43ca869506ca090c278859d139e080a07cc2430cc6004c110836506ee03e4087811f00c209844fe881904e903e6110837718aa090418980f90dbe1b4c030813f02fd03e6110837718aa090c331831304c227f440c813b01f104fe09f92b123c90b0e45a88c1194e2322121c24300170e347a2800a84870e340058243043b1bfc10e424386320b941c482c3043e090c5054319871a002c14f838101f60e242c982e50dda0b0c10f824106d2043c18c436986d22dd2161c38d14a6002a13ac27505850e26091838084c309844c34381871a3cb4005436b964a2bbc6538b5486d30da45b485c906d617c21bdc9eb15950dae5b48abd0c6627aa1b4c5f30d8217242938af486c7246454f8077116905ce5498a8302e62a2219ec6570cb21784249433b9fe2205a07cc7ef01f21e841b443378742195a18cc65f071613f4357858d07a10bbe0ba870a85cb08841c682ef05ca1c6c13287010dda176c543831306d643e40e7831920fa206218cc31306d6004c20a430f966a154c57e42ef844205d481f427584c2467413a42c399d209d2128c6f30de22c7a114ca0f0c6e283201dc049007508861c6800a82e72a3c274890482370f641d4411781b629e41d441058ad21eba07ac40d094a114a078d19d060502de358918c814344cc7f2403b834e024405781828017002c01d8585023607ec128400b807604140054021817e42ba005c03b0042028493e80a1016e002c2b887ae816f10e445f400b8076004c1e9800b014202dc08b80f5102e14045ba8173083e103420584351f9203c45be85c90bde17cc3038ea91d06388c3248299128503c61e980f082e700ec009800b014202dc40b8707022e13cc1e98b7514c22c0c0b98425044105ce53189df121a3b3456341178076002c05080b70026205c38391230f5e3cac2a786d705de0cda05bc01f0052197c1c540a1814210d4009800b01423f3401d83d3022e0cf40b988170f2a08a424d859d016e3ab475a8ea51d0a4afc30387c918962d1c5978b5d001e3b2a05bc33b016e19d48f0417386be0f4c75c83410b3a3ada08bc03b1c2a002c0508fcd06be0cf400988172246295c5288a370b92290c37b830f0a123cbc1b186c6814300ac18c81730026045c20b840b06f60c6401d800b0142197470a8817058608a6237822886c703ec8e3431988c6045e01d811706320cf41b182290632045c01d833d0ae20d8e014802b10261c1c0098817177e0b0a19ec03b001603d2193c6090c0e39ca18cc3190076324c371891c8633002c20d831920e60c9a19ac633072d0c9e2698d4f14ca23f218cc03b081a106c0098117102e002c1e9912306f603d43ca83c71d710b0e89183350585045e00581170cb90c3e2a78229845219e208bc03b001603d424885e100522e2c5328505130e02bc06c88b081eb370c649400b8076008401d800b0142138c01584171a16045c43280f51e561bf4584869e81eb49f4009881707a603d208bc00b0076004c5df84630679028620980208017004c1e9803b022e0284005830f0cd21abc3d3430f8076045c18783190d2a1bf434a802109b217748cc431980420c5e2f089fc861f004c1e980a1001600ec08b858b0e7e1e9c18784c11926) (ReplayFast.packedGroup 6 0x26a2002c4cf0c2e001c7bc8015000a22b422c42619a1600ac97a41f781964174855413b8cc217541be83c103ee0c7c09d84b104c10f361e688e683fb07f40604691812619fe10f845d9d9e1c2a07bc66f0baa117407b4677998a348a33ac53b0a923912259c3990965092612482370059043e465810e8ccf199c8708a3109a63db208fc11f153d193673c853d1c65191676285d70baa401a31bc05b00e6131c7ed43f987f246dc00643f9a36e205c38083f884cf1c7448982671ef900ee2c482251c02145401d4381872a0e0438743f9a36e205c13286450c520fe431b91b7102e1b6c13285890dd619fc32682768cbb3e844da464d902e191e10f86308c6f162431b46458b121b7c1fc8637a2b614c2318c1751e7918864e78419079118761d686e1041d18661c98c9a8c2b087c2f943358cea0cd2309c22700162572153d24b054e16d22b4c56912ce1b5433c45fd98ce3e1c2a484cd25563ef205cccdb017117d626c869c83ef0df40fb44018e5210022f8c027003609322eece67099a39b221fc531087e2082068c3ef01a1174633785d9046e17f22e7c6df20b21ac2068c0d10671169e2c2811d089649422c9c71b0cc23e3a2c6c41f043e03da0fbc2ff152207dc708426184c230bc4c345799702457c4778b7c8aeb1bcc4c445398b1615e2294d19d12f5149e28380fb2319148e76e91ca879b24640818882866f33b41dc42f386360bd433587bf07520eb404083cf0a460cda029c31b07520eb41e6852306d60bcc02945238bc205e4030885b010a0faa28dc1990559145e393840089d3049c2239242883b198c0b8848f0839122e4db8633135d0a2e132929914d20bfc17e82ed00d6122c232828b211d138e4d0901f1301137e567842516050b261648352898b1ca41fe448b8bb6122a260c863005912de3e1899c896715a438a44b184ca43e2180c30111ad127e11384148923012c126448b8e0209945f1862888ff197c19b440f8e36103a233c58104a90ee690586df0771009638d80248877208c41c442785ea1efa20dc4f309e2106a210d0570ff505ce2e78172883306ec20c856d184d10660dd92250b4e18e40dd8f3f0831106e0dd85a70c7233b420ccae512a510567a685f087b705e408681a287b32edc3c48bf28773199432d865709be460217bc2f707890e5e81987ab201106ee00581ba869f3abc30b8e74854b161c2b3843a8377169c1dc82a50376205c18e834f072e0f6486b80d287b318e456e43978b4e18e41dc89b8869f169c2f283b9054a18e40dd8817063a0d3c44b8235072e0b0c47a43978c72179411390f308360f6c45042c381a60e5c18b82c283770ee41ec85a7054a18e454a840b0f2e06ea205c63914bd0f662d3863914420ee6279831c869f256c27e834e85870c8c42d40d38fc20fac18b8089102a20dc01080d2854b0a9431c831d058613cc5b18b390aaa2dfa161c4f106390a9600582c307b236641dc840b05490ee61dc840b928a0b0c92e891b11f2417c44243f9883e0e52152c89b0fda0a944f843d9863a161c20a43b99b32109c3874397908a1a4c08d431d80160e5c1ec840b0c720fe476a831d08322aca18ec093072e0ee41ec840b0c6a0fe4210831d1da910662aa8aa887b30ee41cb8093043e102c31c84fd0f6a27721dcc971072f0e5c1dc83d90126087c79e86391da21064210c21f102e2a34768854f0f6a0ca419786c301f617cc20f87ed1eee3b921ecc093043e406c3da83d88773024c1cb84fd043e3cf41ed83b8872f0e5c205863909fa26e220dced108331ed44a6440b91d6024e005840b08320c64049906b16ad105e3ac806888170c64049840b02ea4564593440b81260c6420584170832418427e841b0842205c2d48705245e2bc41e385811b2644ac07d86e30a72111c05b825f18fd11861908c7e8843366420dc0930632284a20cc31901262c9a20bc319012626aa205c0930632234a1c7c4470a710c360ba8fa08127002c049830d156e41ac556430d81260e3c2c0830d02ea102c20ac70f072a2d147d0440b82ea45644b5438f8016024c1868175072a0e3c2058fa102061c2c3798a98881725a4832896a871f221c45391711f41024e005838f061a102c049440f8bb6210a205c175072a3e8420f80fb08161c2c38786f30a9e14e429a85810dc62c748a288c318f643b2205c17507670e542128f18871f0c340ba833ba0d21c2a049c093061a05d4866870a861b0cec186800b102e0e3c31c840b081e105420b90e50832106c1bc86391e3e0ecc52f441ba0d6248220cc639110219941bc8f5d1139105e31c8b62882b18e4407440f812618e453e440b8c72267a186c33b061a278455b90a515590fe64eb906b13a50c361c7833b072e0c3431a881721ca1ed42f683f9151a11d424f43f9902e3ac449f430d86760c321ecca0320d627d21cbc00b1bc90e3e19d8d9906190cee27e800b072e0cec31c896d0c72277445483d9153a1604586838e87b34184554433b86760e5e00583970c722c341dc858107b20e3c31c8a2087b70cbc19480fb0d8611fc6fc43d98c7226e21dcc63907722c0421288dd20be1fa44fc43d18bd21ed21dcc97f084a26321cbc00b072a107c1cb8df901f63e841614397872a10941c3438f860e44ac283929d0f690cee6cc89e0840b172484a4093840a0c640498db68453))) (q (ReplayFast.packedGroup 6 0xf400785a90d3e11ac733805b201a387403681331cd2131c6f487fb018a10cc3ab875d0a7614fc3a48e6d1c62135c2de81d11ca202843ee8e4b1912030470782b30962398a099c07b1bd21034252867d007a403470e846b1cce013473587fb0eae1d7463387490e9a04cc28c84531fe2051c07380e91c62392c29f8804828f1f54096413380f639ac01e800f0b5248e42ac8e310a76039c0a18e6d1dda392c3ee8e50814f403470e407b8ada003a01ec07b1cca00f470e819d1ca2066c72581ad001e06142d48de90196051a03dc03d1c3a0674728819b1c9606b40c2800f08d637a42d480cb03ca1e4c3a4874b00f60fb472b407b897233cc67a92c3054e398472f85dd179d00f603d8e511bd200f4732800f014e11c473540a7818a06142d487fb0eb21d747fa874903ca3bdc0d88e6d1cc61ff472f80791cc101ee01e8e65030a003c0cb8e4b0d8606d42de85c11cda39ac6a2877d1f2248fc2bb85a11cd100f6007803d018e029a01ec00f007a39ac0998e31030a16a46f485c11ca201ec3414133807a04ca0a3c1e500f71adc3c9403d807a38c403d8de9023b392c00785a90ff61d743a487dd0286394203dc03d1c62039c0c2869f0392144424e8e6910aa060c8988902807b153c01e853d1cda01ec00740a783f6394203dc12f0b7a057a01ec00f0a9e0b9c01e8185023a1f343b480a700f6399c24d849d0b7639a208ec185001e16a47838749100a1a0c72581971ca1029e202803d0b522ddc22b8e6d014e133c2de8e711ca21e4414980a5033d003e2158e65001e04740c28147093612ac70e8511807a138e6f484bd8ff6031451e41479cde003c269869f0a0a051c70e811d030a10ac73285bb1cce10146f487fb0f121d5c7c38cd11ce21acc0cfce61052e397a0a8c51109c5051e350800f09a610ac7328cf319ea01140cf9245097a0a4c39886b50d5e398473882bb1a7e37a208ec00f0d3e04742558468823b37a470e800f09a610ac34f811d004e006c01480e91c9609e4005827b028e14143228ddc828f1fec3ac8ff5018a10ac732803d09360d0c03d829303120934728908702a23d4a08ec11d04f2015e0058fe2801f015c0078133828e39aa007c42b1cca37a401b8479001e387434f80571bd210ac7328e69080e1d5c3ae87730e9204cc0e881c3039239b47288e4b1dee167c0c2849b08d104ce0078e1d023a015c099842b0a9e11cc26a800f1c3a37a47328185033a3944312844f8b4a39b2099c0e700164aca007c0570856153c2398de91cca39a444787fb093a1d5c1a187730286394472f8189052e003c7258e611ce20724166828080af38c4734842b1cca39bc02b8e6b089e01140258e1d1bd2395c2f68c6280af10ac732846f1bd2399c2638cf908de399c02b8549026639b2296c4d7006e399c02b869f019606bc91d8fcb17461d5c4ca80ab0efe4b741598e6301820ed40e68d031c9504ce26b846f1cce131c2158e651bd200dc737840700e61a7c23c87571f0e1dcc91b8601132a4b7473181511ca2192c7308b970d66190c0998504889f38c42a7844f0a7a39b426b8eff02bd113e2a78e311cd210ac732811d0d3e37a4239803709aa113c23c875718ce2014725902d02be2ca4418902a88f301a46f4444f8856399401b8185111e38740ce819b1ca2392c2ca895888570474026847108d639ac6f48e67085638c429f844f1cd210cc7f58e1d0f9a4034783819b08f1113e6f48e671cd638c429f852d0d3e113a215c04d023a1a7c21584a5089f103426985050cce114a215c1431ca211ac7338de908e239ac734844f03921b640c2842b0da11b660e4900d1c3a10cc29d86d19dd239b2227ce69023a050c728846b1cce37a42388e6b1c96113c8068e1d0866062429d810f1cda0a7c050444f828639442358e671cd237a42388e6b030a113c215c53b08563bda361c1431c611b062348e1c8d6f1d2c7e5452d8972129470e84331cd110ae7b38fea823b14b473286b71cd2101c21585190d3e04742348e1d007a1274216876b0ec21fec6f446b78d6e159c73546b7885614b42dd86518a9e11ca296c5a10a59156e35086431cce1a7c06083a1056639c44ca84cf224114b66f4842b08d6399c2968e6b0a3239a42ad859d1cd9156e204853b0ca610cc72884811c39113e2278e6c88f32014725443388f21fea215c49b0856054435b8e50885704742c3849b0a321a7c6798cf51cd6110473287710daa1b7c37184e708562de46f48651006e156c0a18f0d0c1e39447368e490b5625643ac875d0e8e1d3421981bb0abd156e6f480371cd638c43f7815f1dd612547368e4b0a7a20143be87850e8e1db42ad8432885739ac2208e6509ce1dc408e849b0a32399c20286c11c621fbc29f86c31cda17f43e087db0856156e0dd855a8d873bac0af46c1828639443298f0b1cd91ade28c852d1bd23994065803708de1dd473387590e8e0062023c04704f11ab65eb8e4a8d4f3bb4725469f81b609ea34dc1b3036239b496e8e628a7330ac614873089871ba429c444f83a23ba2043c087089e130a30bd055136d164e045866f200912c60d8877e89171e0c841445987ca0f8c0eb82d7197245e4401439787ca075c1cb43c18dd2164a101c2030afd0c7e891841b14a1096e34a82d1130d02e605c8e068437135c6ea401584b6086c08d40078916) (q (ReplayFast.packedGroup 6 0x14846f480251cd2101c0198e6f0862395c01c8e510d3e1d1c144842d0936127470e90d9030a066402387f280f711bc02dcde9001e38a4019805b004a39a49398e6680b700e4728805b0386399c04c8e6b0a7639b47748e67013239ac29d807b1cd9026601c8e510296016a03dc0390b7a394202dce311cce0094734800f1c5237a4019807b00b63faa03dce311cce152429f8e6d1cd600e472885b9038e3ba2020c04112c2016e3e687d11e0e1d8404c918a80730094734807300f6399401c84c90366016c6f4807b0566003c732803903ae1a7c04d8e6709aa030405481568137003c714804101361dd43ab82b3004a39a42648455174617f43008e31014e398406386b30be9031e4ca8e6e8153009473481c9242a0472053c69f05720aec731860f1ce101ee03d80a71c9602a40e48de9004a39a401c84c90366003c714869f00aa00cc06587750eae1d747c3877302721d2415981e50182136426a8e711cce10247f592370b2219ec24440a98072003c7148e311bd200cc06587750eae17f407340a780720094734800f1c5215dc5eb8de880f7003c7148185031a029a036c46b1cc9016e6f48055019609fc02b40398072075c0078160808f0384725403d8f32192c3d640399cda11c40128e6908de399c263805b00e6003c714869f1cca135c6f48e6f01962e8c7e589950eae1a6c3bf82b3018207340e88e4b1c62061c2964025804a11bc0238e1d007a39440078e29031a00e47328041004a01ec24d84e2808f12ac01e8e51004a11bc03d403d80723994012800f1c52052c71880df015239b40238e670bba3ef42a4803c808f11bc012403d8f0a1f444b0403988e200960128e6d0072387423a804701d9009601c8e1d0956137401c8e1d0d3e00947178090804b137471780251cca13740078e29007a392c07080391c3a39ac34f808f030a1fcc3bb84970cca190c0c284dd1c961a7c72f8a271cc6200419e402589ba00f401c8e1d001e1a7c6798fc9095a25d45e881a3004a071c2df85a4807b33d4679869f0072387401e8e6d0956134c735800f1c523a547b885bb092606647328e67080639442908652807b12ac0e6921d06ba007c2f080910cca47ec2da8fe8807339ac0078e2900ea00e401e8e51018e06340978e6d00da392c2d08e650a4204ac71883d50b52168a095ce9d174e168a036c03d00da394201ece6b001e38a46f480c50256392c0c5803c825711d40958e6d0b7a168a097c475025737a406280ec808f12ac6f480cd008e3982076c0ed1cd104760078e29038607243568e5081db163c735800f1c5237a4019869f09a603b408e85050eea1d5c7c38c670ef64844718812b0cfa11ac73385dd1cde14ec2ad81ab039e2f2415f8e628257134c34f85051cd6003c7328b771cce43140b086430d421a7c14382b30d1639c42688680823b134c0078e2900661a7c6798cf5093612ac25384a91c3a1dd425e8757030a06340c587b718ce3944725921110ce40ac71882b307ba0fcc5c98e63073606fc1de40ed89e239ac0078e291bd200cc3ba87571f0e16847328b770b76399a073c46b1ccd01ee6f480e71cce003c71480cb01da1d5c3ae8f870e9201ec0c2818d1d2a387203dc4d30d3e11c4732811d0a0a39bc95f8e710d661a6c03d8e6110aa00640a3411d8b5216dc0f281b31cd903b60078d071c51039e0078e291bd200cc06587c51cce37a4065800f1c5200cc72581ad030e11d40f284710eea2f5c73287570e963b2c7c38c6701ce20144b08e3103a21772036c00f1c52061c735806d1bd1039e34f8855001e38a43c5857301ce3984165875281cf06b434f885500f639c406781e501ce39ac076846f1ccd03b60d6806f00b6133c0b240e78b52134c2d5844e80f70b341698e610032398a036c00f1c52032c01ec61b0b42399200cc0cf0a8d003e0998e65001e37a401b8478801f1d643a380191cce04cc732807b007a003c34f84f109fa37a42348e6f0e2e00dc70e806d0806104c2318e69093a2b04217406d81da38c40738cf319ea01b437186d7043209e2036c0191cce1a7c01e800f09e211a470e875d0e921d2c26a80ed1c6216a40a18e510fba392c5c9806d199a1f8c380812a80db03b4718800f0fea0acc07381c9249e00f45c9869f00f6050c7288de909e211a470e80c500da015473685c503661cf47ed84d122620ea43f38e7081db04cc732807b1cd600f400785a90d3e03b40748e4b1bd200dc23c87570eba319c3a48d451cda13c42de84691ca21f7470e40ed825e03b403d815e81db003c07685bd1cd903b60768e4b00f639ac00785a90a7a35143c28f070eda1d742ac85191bd200f4007869f19ea1fec70e85c31e9e11a43d192b281db125403d812f02bd015e01b8958803304cc03d8e6b007a003c2d480570a32160429880ed003238c429f92390fb6319c2fe88050d4e39b200cc00f00ae04cc28c8e65007a16a434f8143210a39447258de9006e032c3ba87590eba1d1c3a480190fba126c360405780ae13c400740578d3e00f42348e1d08aa01ec735800f0b520474718853f00ae17742de8e510306498472541838fee1f7208ec07b1cd604cc732803d1bd21fec3ab8f8716ee39b474e811c80af00f403d8e6b0266399400785a90a7e25843e68f070e9a20142ae8e4b012603a402b41478396398a099c07b1cd6) (ReplayFast.packedGroup 6 0xe46414870c864f14ec70440b981722cbc193839087af07144be437192e62d9c43383ac869f0bbc1204327864e0d3a00cc1b1057200643a4837085df0bbc37983d702ea0bbc37986f1165e0fd459382cb1e790d963878e0d016d046601c811909e2024a08cc11906c90fd6037831887e70fdc2f7407396ae026449a406f843e01ca01ec06f00790fc603792bc87cf01bc2a543d180de1d3a1dec06f20990eee037861e871301bc3a1437180de1502189c06f20c50b7e037877e84670eec6b340f389ca091a075c5d30dd21c0407980eb0bee1c841328a871f02118c11940eb8ba6434c38080f305be10e4224881d19c2174c374846d01d608ca079c5d30dd21c048b48f9506e210e4390884321ea11b40758313102503ae07980ea8407061c459416982d2080a186c5cf087e14ca14fc021048d011e0238b4f053e27fc186800b132e0ef41f383990daa3bd4394913f0a650c360058997008e2d3c1de871314f60a7c4ff830715c20c345a083890e6a15ac2788b470da62c442848dcd1696198451884ed103d0e260238b4f15c2002c4cb829f13fe2cf45888ca701f61ed410f8388877b011c2b88b4e853f011c14f8b4e808f0f440238b41187e05d402e89ff15c20ef476a4047808e24bc04c925d0c720fc2023cc3f02ea011c5a0863904820fc627e8b4c877b154c588430d877a2d3c1868aaf04b22c42186c30d167a106c0ba909e861b13dc18643d582ea106a186c00b077a2d3c5a686390a32265c186925d1e7a24bc10f83951f42109407d8543155d0ef61de83d18016265a1dec7d7169a0a7c4ff8d9301f60e642b883890e2a087c80b8b46861b2b84462899702062d3c18681ba85330ef414c829b1a290ef66618297198d0eee0838c1287731a843008687001a18fa1c4c3990ae245bc1218027030109d626b827487031634812437792de222c03b88e686bb198c24684d90ca903de07b821f065e0ca407d83050266138219dc00d016e1c3a039c17508b901be429806f00e615fc286884e8667158421d431d895631aa187c081010a022c0bb81790fc2026c13380610a510bde33282f685d7199405a861d0fce1962172c6df0a260dda120c41b102e06ec04c82e504820c3c18e424181320cec19982eb124e143400586f50482268a19dd06b06670bac04c8924863b0ee4476430f813241ac49a82eb85ca205c20d83b903750b9620d85af05ca0c044c942e58c7218d41728259084a205c38282eb2366155c6ad83bb16290bae04c911d23650b9640b809915d241ac5698ad70776244211ac6390599026604c841b02ea497400582e51345026604c901b046a3a5c11a82eb001641ac187925d06750c3e1fc8639167108d680d82eb16ba0fe45b1863924ba08d2175c00b0b6644646f242c78c6206ea154c8ab14c6077c55a4267805619942f1865704a34a1c32d424b9826305439842498ffe2cea11cc3c5075d067e95a8f5282e710d420e40b7902e05cc09c800d0552067c18c821f08ba2644091824b047202da046c44d0b4e02320cfc1730272153c0068b35164e3d2c6c5841f043e37dc52c80fb1f4226420b9c2a9001605cc006830f1a5e236456d8f4b0a423e820b9c00b02e6067c049821f001a1174697419f89e204e20b9c3f51a5e04e400681fb0e1611743779145043e067a09cc13902e620a4005870504ce05420b9c817027205cc005870502a200346c58f4b05521c2c7d0821f0de214841b48ad2811b161c011883f089619b4090808c8273205c005800d027203ec32e813901f6002c00682491b16087c3858fa106d246aa124c249027203ec005800d0e163e842ba4249827203ec005800d0632087c124845d132109262aa832f134504e61638249043e04e2124c00b04a209244d142c7801609444d18267801a0baa128c00b04a20c6410f82c684a31554005800d0272087c18e4139990204e42a786eb001a024c70084470876099c1c082508493003422e41398016003409c82490aaa3204049821f058e0c7622e89b51b162622163c00d0fbe1cbc385845d1e1e46aa124c139001600344d182c70d2104e61c1854f180e148c09c8e01083e16240d181d7063a0ec4163871906661454289824906310cce006833306ba15541ca8b2086bb00348ac8b16866700347a582a907ca29ca163c54f058d0c762a78c070a2614542918e010b120764016825d1c9104e62c4837f02710bae33f8318859b002c4dc42cb843e0da211ac00b134508a611a863904510afe1f88aeb23810ace7a38a4c854f0dfc145427fa012061c819420d856a083468b4241860e1b1c1e88d98843b087c10e401983620062043c58b010d08662ef8db482ff46940bf41e5804e218a0dac22f071101160228684833f47143d841718bc205c20cbc6bd07590656812841f22da0cba0c1ce0f1979059617582ac828f089c881413983f2148c0d141338b0e238a097c0c51a023522095d167032902a605488f6823b1754904405d888a0172076c3331fc5039e2a48cf881c3466c2fc40c78e621b3c1d440a98c262842053ca9716ca077c46f409b97c6211204cc0930c8e0c72046c349011a42cc25b407b8056007c1264007934a001a036c0cd19ae00d43d4405b810a0ab2023c23f048100e62c185850125009605882cd24f1003e02d806d001e38a46f48033082e003c714807b1cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x30f464c80d510963ecc0d780111a3a0a44400853d1a5901e6149800f0e5a1c9437386eb0e561bb415a8b49055a0b8c6828c9501aa0f7c67b88010b8a0cbc0a84059819a053c0a2804b0dd21b9c37586ed0be20e0c12680ed041206144258d051872325434185a902a2028c1208d93027d0096300800f1712304460d8c0917761d5c7cb8b4918190016017800f0e5a1c94395800508de49ac5de8d511b8a00dc0128539176a1d5c3ac8ff50726319c7cb8059001e35440a28c5d04da34340a78cbb0f020cfc0668fb31b1206bc15b80550dd603c409a880501ba322c076819b030a2fe403c8d3081e314f47bd8dcb1b7228a45ea8dd280b3003c6a8814518ba09b4686814f19761e0419f80cd1f66362415b86cd0d921804314825300221e1c1c9853d1452372a012c005177a003c6a880cd24d600dc2378dc5005e087c37486ed0a421dd43ab87591f2e0a24012807b04da3d4c6868601056e039c12980110f6a042a012c005177a49ac01b800f1aa203342378dc50eea1d743a687590e8e3fd429084d5005e1b34395829300b23d4c7bd84031b7210b45d5849b17f20354282865b0b5200942af4059801e11bc6e2810724d6148407d8bbd1aa2033401b84d50c02118c08b877900b231740ac853d1b9616f477f4059801e35440788149199a016465d411781ba216a002c02f0e5a1c943958bbd08e6054c29c8005029a3172002cdab01ea00141368d0c800b003c6a880cd22d61d5c2fe8dcb18ce037c0028b431ba621fc6c440f58d9a1b2443840f182921bac19f837f06b60d640738a6f19ee0f7c64a40bf8dd21bac07a402f805e003c374872b0dda2e946ae80f1042a35bc911846b1abe02fc30086071ae613641688699021a027c156410d8d9a1cac32d40bf9aba11ac6af800f1a721ba437580bf256a10346b192370fa21d8498040bf801e34e40668d5d094a02fc6bf8d6281e3003c13d40e7856e095c5da40db8d9a1b9c39586570f2900be017800f0dd21bb469c8ba51ae60aec01b827b1ade085435192270526404c5f082971a3100be007827b01b61364366872b05a200bc078865b01ce1a62078c41f171615b4239402f842a036c20f800f0e5a1ba439286e70dd61cac37680f1049a12440178d39174a35bc5f08d1904960a5c0978473030a153c75583cc81e3003c39582ac81cf18040078d39174a357c6b180371251036e007827b05a2188c2fa40bf9aba12e45f040ab806e00d466940a39052063a035c72d0e4a1cac5de8cbb17f235bc3c48153031a14e202cc187191501165de834317f1003e00780bf017a0a040228059102e00349344059801e02f405980bf0d9a1cac02c4045801e02f405980bf0d9a1cac022805980b20fda033c9cf1b95011600784d7001e13b405e80bf0dce384402c9111139e1e546e74025816e00346e2400f808a1b3436486cf0e56003c27f84fd004a019c0ea8a7901e22924814881680cf0094007856d09fa1cb436686c90d9e1c9439582e9138207d495384f103a2057c0ac826f04e20e0c0498119102e043463f802d20e2261a012c00f0ada13f427f804505ae1cb436787250dce00944e081f5254e07448d1815f0706448c1f18a96804b1b3436486cf0dce1cac0ea830314f20d4c0788a49004a1e5481483a922463632007c045001e028c03386e717061ba43738b750dce2704033806b070635bc31980db16f901ae36782d7022e1bb4373912307c6259403589cc8147028c37585b281470bbc5e1406ba1ca2412032c22724cd003e36486cf0dce003c1c1813d1ade0db40ba81d3139e35aa007c0af01760114007826f04e201944088a4700d6074c0e583b10dd21b9c65b8c591772372c6848cdf190e032c85580350416038c3ab87590ebe1ef41dd8c6701561d143ad8345069a201428780a304820f4c116839b0ae60caa032c6e90dd60c04035806481474a741158a831a461902032c6e90d9e1b9c124806503a2071c8d181cd22462ea46528c4918ea33dc66780cb2156038c01a875707762dd43de8c670b9a0d14428880480cb1b3c3738d851772342466f9123006a082c1d78069199a1d5c62c8f9700c901ae37486e70141003e02286e90dce003c0e280a10145003e022806b001d028e37486cf0dce35646b591a3082d02864e782410791003e6b78ba51942356406590ab0eae319c05181d1039a02840ab8c4518e2153c237847101f63ecc4028d5f1aba003c2a2840504d6332c29284308147356437486cf0dce35ac05181c9075e105a051c15f188a11bc2fe8d5e80d702bc05d8a4703a60d442378471174a31146b58d5f1aba133407340458e4a0e4c051806b03e60ff41e583a50089028e17680bd0eaa0e4c05e8d6f05da0bfc37481f701460d046b541f7817a119402c9110808b0e4c17e82f105da0f74392806b035607cc1fe8247148e072c0ab841d196e2ee464381f711f606140228bf4883b1ba4373862081b7075436686c901b601648b98302882f448c1208a508827035c10343f98dce1ba41e343f790aa1952198d19d0f7d0c362c0830c810b02040428cbd0636383c1d68d6502f2018211bc2370661085e184832b161e3d1c07d8163043e193c5be8f9522d21cbc336821685ef0bdc2ed8d648193032414d82e287230c841d6430184823e641c8419f80f6067a08fc301023d0fd6527822712c5) (q (ReplayFast.packedGroup 6 0x5346b740458d9a1b9c395804509a6136426b84ed0caa371405b8066808b37145de8005008a013c0078d5119c611cc6d580cd006a1dd43ab8f87246e36e4078867c809f01145de8005001e11ac6a88ce3008603343ba87570eb23e5c7fa926f1a1a34c40368643178a013c6e986491b71013e0078d5103224ab424d807d17f101165de8025000a003c39687250e561804022846b24d6354402180cd0eea1d643ae87470e923dec22d8db9003e100c02785390a4210b424d849d17f20aac635404f805236e437586ed188e06144478bf92576066c65d8c8b0c4a06b46e5901903a628ba022c0050c0200942398ce3001e3544395835704ee1d441558d31003a3f7c14a849b008900be5d78bb70d9a1b9c39584d309b2135c27384ed176619545dc81390a7626ca012cbbd005e0094002800f04fa05540078d511b1200d42a7872d0e4a1b9c375872b0dda0ffc65d81b107be054c0318539030a1c3c451402f800a338a012c00519c62ef40278dab006a00bc0278601001e1b3436480c91aa236243169111019a0ae401282d10eea016406c87571b963e1c1aa92371b710326027847280b306fc076404f805e00140078bbd1aa2338c6c48dc5019a00d4235926b0eea1d743af87491f5a013c446827700b2098c90c8cbb100e0322027cce3006a003c6a880cd0eea1d7c7d6875d0e9a1d243ac8ff51b121cb4392872b0b5213c4079804f0a7214842af8093030a2e1c0f1861b19762fe40cc8c8a809f013c2de81431b9614f462e404f806a003c6a88d890e4a013a079cce3006a003c6a88d890e5a1c9439581070a7203cc240804f87fe013c65d40f399c6003c6a886e90dd61cac1588bf9053601f41188910805f00bc0028bbd19c6003c6a880c90d2a03c60738d3081db13341de40e78c8601b206ec00f019a02ac6a184810a76041c60840c9801e2ef46a88ce31b12372c6e980cd006a0ae40df84d107790316210807c81872e140368bd88157003c06680c517b901e60078276805f135c2c78005001e00bc0218d9b177a35446718d89019a0ae403c80d9100e16f4282849b0eea1d5c3ac874b0ee63fd43a3807d17f22e2c6dc8407085a02ac2378dab0c6e1f4c24181b71e4102ae007872d0e4a1cac6e285210a7206744b9814f07f501e60078d51177a001467180cd005e010c65d87750ebe3eb40078d511b122e7c6984059819a1ba437386eb0dda06c41ef8487170e07a453781850aae05bc1138964809f033437486e70dd60ae40d883df170e07a453780c9030a16a42ab804f02de0aa42f58db0809f35dc5f38b87090e061414982d4808702ac5d68043173100be2358005001e2ef46a88ce31b1236ac0668035004a201c2de8a650eea126c25c875917f23fd403e4025977a00d40078d5105721cb437487250dd61cac65d81b1004a131c6dc809f081a12945fc8375018614e2012cbbd001e354406683bc800b1b343958005009e02fc32d800508d600bc13686e70d921b34316802516fa1a546d792b8804b00bc002826d0d921b34027846b0c5a02fc086800d207d001601786e90d9a1b2436786e70dd61cac002802501f601641d8807907260e0c06e800d01ce08a4450862d0c52136c349846f01da0ebc18f8a4314a209644f040e7800a0374006802f07060e4c03c80590762009407d86e90d9a1b243678c4f08e6135407386290d2603b41d78a5104820dbc0dd40ed999a39fc0ac40e7801a1cac23981711ea503760178383072601641d8872d0d961c94373872b018f031c891407984da00ba02cc02f04da0094002802f00b2053403c80dd15a20e0c0738f5300524bc2073cd770a42360206ec149029a003c39686cd0d9218a41c18ccd1a3e037469e8d771b02329463a80cd030e186a06ecccd0dd21b9c37586ed039e4bc4169860f0be21d5406a829301da2f2c08740798292053439686e90d9a1b2437386eb175a2e545d48bb706b2073c29082bf0c5233341698d1f17221d540c3810e80b30094002805901f6003c6778cfb173630e467b93010eae3e1c03c8ad10a4234142378cff0bfa4afc684887f1a2101e636686c901e1016601280fb000a1b343648079189203c40078c41056e2e340198c490dce2b4402c846f18a2183452d8b7d01ce08446be4079804a0014017800f0dd21b2436786e70dda03741b98d3d175235dc98087571f2e03cc0038ad10a423604237815500f205fc3868b7c81e718045a48d1c81bb009407d86cd0d920374078c62d0c5211bc1df40dd87f2001203cc60d0c0a2ebc6c88cad0a3e182c1ce405981f61b34373872b08e6056426a80d902ce195c0068b7d0c12371c2908d9c804b001401286e70dd21bb48238006804b0014017800f0e5a1ba436686c90e4a1b9c37580f508de09b43148025028a053c02c8ba11a96310464e8cef01963ecc69e80790b8a03c46a64059805e001407a846f04da00940a781450d9a1b2431486010e5a1ba439286e70dd601645db8b8d172a037403c85c5177203c66ad80a30b5614f431c8b1a81bb2e545cd8b8d001e1b2436787250dce1bac1b98ba907fe29b41a3813714de154c4e6407985a6074c3aa80f280b300bc07a846f04da00940a781450d9a1b243148601043e033498087570eba1d7c7cb87491f5a016403c80dc81db32d41ec8bf30312320a06ec0cd001e1cac1568d2919d6) (ReplayFast.packedGroup 6 0x359c6b586e90dce357c29d80a3023e041c883401d8a02003c69c80550d421c94395846f0d72357c266860f007a356200cc0010026052c6b380d91ad61cb436687250dce1bac39584ef0286092c119853b050e357c2358d5d1ade4a8c290800d1605004e6b58c45002614f42a48d6708de357a009c0070002004c2a7815f02ba13cc2408be10ff61d5c6338d45092a31c2009c0071ace11bc2388d5f19fa3572003cbb9000e2e340098bb70a7a041c5c480010dd21b9c37584fd01462e940a78b950b562c6c1c1824080272ee40038b8d037a11bc2388baf175a152426689610f9a3c1c8c592af1711001e5d28bb90e5a1c94375814d029205145db8b950b8a2e242d5810715d214ec2908baf08d62eb2002c1b31255000600786e90dce1bac0028025002600040038ba1176e016413b801924322f0435188a516e10066002800f004a00040038ba100b209dc37486e700622dc4351804f1781001e0098025000211cc0028043001e001c6a58cc71a8217b4034875f0eb609dc00c800f198e17b426a86e90dce1bac3958f7b08b6028c6a3801f09e213fc6318bdd0556024200cc4730e5a1ba436687250dce1bac39586012432118c131863d01461d5400684f1254e487432a4007800a003c13b80050002010c06680250eea1d7c3ad801308e61b3439580070c02486400c86a319ce36742f6863d0cae003200cc6010d9a1cac31f863b04ca003420d85bb0ca9001e00c80050002010c01286e90dce1bb40038ad10062007435182bb16e2489c113802e80631b34395800d04b6195a00ec025000a1b9c3748ad10dda001c00c8001003a00be5128cd2803b009437386e915a21bb4003801900260004239801d005e367469080e7178900be2909032803b00140008043019a1dd43ab87a5041a013c69a4019800a000402180cd004a1dd43af8fad002611cc66e804500321a8c6e38bc50c8601b46944019813a34a2000c013004a0014235804500c600045db801d003236ca00ec00f1a96337437486eb0e56103404f84a50cfa019c1ba82b117e6024c06d4019802600045db800f1a96001466e8035176a1d5c7c3846b1b4a0114012840912523344300804f1b8d0006002802508d60114031800f005e0004024801d003201940658c9d100e03746a64019800a00c4012846b002648cc0c280d500920074000802f008a018c00c8035176a01e43ae8749006601f46d392651dee32b4007814904f901f626b827506de1412019c18501aa067465686c51dee35ec10d8da6803303340c280d500aa11ac0318cd5098e01e40198c05033a324498080190eba333c3a4821b1dee337a018c049003a00040178005004a11ac02280630156019403e8cd517a600c403c407d8e56003c15886e90dd60d2c00e80630dce1bb401a8bb50eb23fd403c8beb0536078c0c2926d01260f3460e4079801e03244944065800a00940228063001e350c66380350b322f3429f860118820d841344049800200bc002802508d60114031800f0dd21b9c375849b09e2139c25c868d015606ac0248d43198e00d45e68d5b0c66028a024c0ab009233545e984c700620ef4494859905760ae4300853b19ce333c43f8cde809300d45da87570eb21dcc7fa807d17d624a426384090c02181c242915117f900060178005001e000424d84a5097233646a380c517dd00060178005004a11ac02280630026003c37486eb00020354919809f009206146d08cd91a8e114c01a8bb508061d5c3ae8f870e9233446de84d90a0a03042d481f10356406465840018dd21bac1a5802f000a0094235804500c6003c373872b0dda0ac403c926d012602fc33e8001198e2f74608836306ee01941e640018c860004002872b001e0ac407680c317a503b600280930026003c37386eb0dda0d8c1bb827d01b630d46028149020e0f3430b81031922154416e81ea81b7190c37386eb0dda01b414d83cd181902fe395800f05621b9c37586ed19b2351c5f78c2105360f3203cc0ab001e06140338cd91a8e2fbc1f6905703c5019e39686e90dd6103405f837500cd00be002802508d60114031872d0dd21bac0178bb3081a027c25280bf06ea01e4033c1d9106606a2031c6cd0d920b443138062805f019c0078ba1002611ac017872d0e4a036c06a92331fbe14140608185052616a40f88b950b8a079c0e98ba881b7019c00e846b175e00145cc800f174201145c28079030a078c3b38fd5246e032630091cf04d101e65cc800f17422e1414d872b05621ba4375834b0dce1bb49368093079a2e22033c46b175e10242638013005e00145cc800f17420114012849b09722e1403e87670ec63f543b98cd1246e12145e086010c860b4434c4013800a003c39582ab002501665cc85ed1759004e022805905a21364002872b137a01e40338b8b063a007c0094079804a1ba403c893b0c72252203cc6e7129501ae37d892280cf003c14c8bdd17a60a545ec4059800a003c39582ab000a009423786c90d9a189c3958657001e1ba4373805880c71b9c374800f0d9a1cac155865700b3003449e80db1aaa339c14a8d34809f0b442fa4045800a01e2012c045177a00142388043001e35446718bb50eae3e1c066846f1b56009402792dd1ba60b1468682cf100e086c06a806b05362fe2027c46f1b5611c46cd84051b96133422b854918ba))) (q (ReplayFast.packedGroup 6 0xbd48e74071862e216a01cc3c3101500c610f82c6801b00c419d800d007202642c280710016246c4c18f431601026604c891a80733bcc1a7400d806202b40068039069d0036005834f03f602fc00681750c7201c44dc856d21e203ec34b40c185de106a05fc5190153002c2f282ef015102b605683d511d502b6005821f11d600340ba86390482161403881fb1372492c19780fb174d02ae0058d2e81531c3c38583870d761afc37a8a1307e6257a032c73d0402186201dc129015a10f4112803b0d1e0772031c0631606019407d81032146237a032c71d00ca2c0c5b28ca716750196338858300c9028e80680a18e5e0ac204fcf47043e0e8a000c001081d02760008f8e80fb00047d1407980021ce2038c00108bd01b600091f280d7000462d406980023b82032c0011ead01660008ce48047008c2b28f510daa19e41cc802389e233b402c8047004611042c385671902048c29880fb0a0e019433686710cc60cec036806900d60cbc05482270bd204c4491406b882a127c038806b015101c620a849f0152250c18388d480db2db44d488d1149e4a5c49c4065804613c42208ced1902048403284b708ea161c2b385310a0e011c27d80a10af501a64d1888b12c648344c740658b0e110415285d10ace14c42838c81024601640118065102e09245c08b750b961b1c033c9bb06122982032c4f1004611042e880a10b0e159c29886df0a0e011c8188a3880b333b464088cf0549008e0118587088201641c1856719022174702853109ea097472487ef0c1e195a011c587088201641c18567230e320409081111c0a14c401184f50692207412e86df1e9e410c42d827280b3017c177866d16ea0bbc02f8c8101f619c402c914b00c7002c4dd405980160cbc4dd40578cca32f40c1880113ed015697884c4809f1e6c0e885630726056a024ce990cea3a82022c6650752046c01082d30679010e33882c31aca47ec198869c808313a4199403d82ee20ac5fb4037800219a43c1859323e500d66c9852711e500ce45b91f680630bbc0dd402f83be16c2012c37d01d500760dd8a848033009c19090b50721004e19f81bb11a6004c00589ab164e4184578913f1901004e19f81bb0126087c00587b51355003e00589aa800f04542eb85d908a2065a002c1a10981000600084fd0b3a004c003805500021a8400787250e561404002846f08e21ae400c8d4d1b2e369c6e58037080a2eec3ab87590ebe319c7d6875b0772007462c815302aa309465b80df073a1e648fa8389067e361437d854504120c4416982690426342200ec00f1a9a183c6c28799029632da00cc00f0e561c9435c847108de1a840a6815302aa006406693010eba1d7c7d6801d18a2307465687991af60b4c70881cb040631f200ed3010e961d5c0668055099a17f461881b300e230f200cc00f1a82350c6208c11099a152402040058002001427e86eb0dce1ba405187250032004c39686cb0e560e4c1c18241139e031c6c24005803200140038055001e37046a58d811b4a033415c81bf099a0b7c3ab9300803300144708005000213bc2808007001e1c9439586b90c1e059c1698e110396007462b8dc1196a369400c90aa803b0014239800109e61cb437486eb069613f437386ed023e0564936919f034900662fe8756800b004c0038001001e1c94395846b0d72001400c82d3003a31346cb8d411b2a06f429e80cd1c220a440e580e318f1007627984fd0dd21b9c375801d1b8a00946e5401d801e1cac39286b905a613bc27984fd0a02059c70881ab039616ec00e8d4d1882352c64e8c6d1a8e14f42d5899a803b13cc2dd8037001e1cac39286b917761d5c3af8c670eb60ee400e8c571b8236cc64184c90e3e0f9c19f82611a09007637584fd09e61ba437386ed0146054408f84250bce0e0c120817f13de2b7c7e34019800a11ac00084f309fa004c00386e90dce1bac00c801d189235dc6c0853d0146047c212838304822b6200ec0050002003c39587250d7211ac0098007003a31346a080cd1f660e0c1308cfa803b0004003846b000a006427984fd0dd21b9c375801d1b8a009662e853d0146047c2128ada803b0004003846b000a006427984fd001e1ba437386eb003a31046a5853d0146047c2128ad902ea090200ec007006e00042358019037e1c94007872b0d7213cc27e86a10dd21bac37680cd05722eec69f83bd0ebe0a4c264875b0772067c7bd8cd90bda0f2200cc6eb09fa13cc350800f0dd21b9c6a68dc11b2e361415c80a31a7e026426f40058002003c39587250d7211ac2808013000e1a8430780051a9a365c6c28bbb0ebe3eb43cc8149196d001600086a1000e004c28084fd001e1cac39286b9000a00640a48ca48033000435080070026140427e800f0e561c9435c80050032004c00e8149197500760038001001e1cac39286b9002600740a48c9c803b00dc0df80cd05722eec1de875f09921d6c1dc81491ef632c200cc46b029232a2002c46b001e032c0028d410c1e42a46bb92350ebd001600780051a962eec307875f246a3602002c00f0dd61bb42d580570c4a2ba44d1875d02061d24002814518220f7c3078c168027001c00086a1001e1c9439580131a7235ac00c8ca10a0213f4279801d1ace16ac012846b1aba1ae402b875f0c1e3eb43cc8d58804b1bb44d186eb15d2) (q (ReplayFast.packedGroup 6 0x4235800b001e160423382190f8e06d489680731b0500062358447000a1f1c0668093009a10dc2238471000a107c02380231216025c02a80010196008c04a8f3b2416029c43a40978046015e8c180d8809b001426a84d90c56099402b800509aa1364315804d0a5e014202bc471000a135426c862b017a025c00580471ebe134c059844502e2107c3e58c07105a1cbc25f8bb100aa015c04c8fe504da09bc050409980aa172c103861503fd025e00284d509b218ac05e80b308e205640ae844704be0e4c21d8206812711140118093000a002c0b884ef086e107c0238493151a015402bc5cb0be6460c02b4093888e11c400282f5012609dc12f843b01460952049c44708e208bc21d900d04aa0bd4926405f98de044404b8cc90125001602f8005088a0f1a002c05f02aa0014005800f05f200c420f8445145a05c2002c00b00be003c0aa841f000a10440b88471088e172404c9165006102660f2843a800b017c06e800b032e003c0aa841f014e02a40828171088e10dc04c80c9145a35c401880d10032001204cc02301b2172466485f30062087c04c41058152107c225817501b23324018405f832e041402f802308e202545328713073215a47f2841311f9065e27e84450ade0f1a0cac0cb0b220332079cf1501e506461f783d682cb19ac0b240878cda021a00ac25d002905ce2f08172831f031c0c6d05f0191044e4f386aa8183002c007408f80324052042c08f0182021472040c18c0e19d2047c3271c8214f475e40858c9a14f43048eba80e70c2418380c080af0444113811280330064010c4fd00e5006627e91b702aa19ac00c83cf00421efc1f582fb04d6015c23f83a10bc208840a18e7a804306340118019010a3c5c1bc4019831a008c17c8021084e0bac00c8492805b43641bc401993ca007c289840d2002023a004c019011212bc016800901d221820c6c66b21aa13cc0c689c3236e05540b885c9043e053c2f9418d843e002c27980550312058c02380c7236a03620c4c3ad060a061e194800e82470c8c8c8407389e605fa017c123005e01ca0bfc143019a011c0bf8054813f027c007418380aa368c023417f8a1a3b7c06c41758822314a046c66f0ac602341868cb3046d04ae0ef812a801b00345734171801a2dd2031c00d00c5019e006806682df00341fa4167801a085a0adc00d0491029e00680a682ab00345be4153801a15e20a7c00d09bd053600689308297003482a4149801a26b20a2c00d06f5050e00689ce827f00343ca413d801a448a09cc00d114504de006915e826b003427c4131801a211a097c00d10ed04a60068b36824b00345204123801a2c6a090c00d131d047e0068a2a8233003453f4117801a2a4a08ac00d13bd044e006890c822300344b7410f801a298a086c00d1595042e00688c8820f003446d40f5801a2592079c00d130103c600689ee81db00344a340e7801a24ca071c00d1209037e0068b6081bb003454b40db801a2e0a06cc00d159d03460068a60819b003459d40cb801a2d92064c00d1445031e0068b02818b003447f40c3801a2972060c00d138d02fe0068a34816f003447b40ad801a287a055c00d113d02a600688de812f00344734093801a222a039c00d118101be006889880bb003457f4055801a2e02022c1df003b21d40234013801a002c00782f1006200745ba822700262c0c1c9804505ce410446f40458ada004a018c00d1295007600682ff160600743ca85d3001606540074013801a0bfc581800b001e1e5400985d3032a007600682ff0f2a19cc8c2800b001e0bc417e80fb0206237c0fc801d048a025a00ecf9522d21cbc33681248027003400582f105fe003c5818795002603ec08188df07260a2c00d4013801a2dd41789027034e089c1c9828b065a0c1c09f400f9376003602e800d00de024a006c00d09fa0072006c21f00ba003402a801305de2804281800e803b0154022802305de0174049821f00e600c40068013003a224450788f10c222762039c05d00de024c11f800d00e6004c17782a280e701740378093047a08bc233804480df008c022405d8676011419b805500ba0034317807280bb3bcc022405580aa0112007c00d1da2003a018c2ef074a0114018805580ba0d92018c05500e60114011800d00160e4c79280930546087c835803080ab0bbc02290b100460bc41c982db01261c34117823d016e0954332840101a20a3a029c2f300a5011602a806f0632087c768804480df01540548319043e154c022806f159102a6022805505de0c6486b89f080730df401c405585de003450986f511b21c3200dc1f90726055c04b888900360152022c2ef0156002c81040318f6a2622006c2ef008a00c4060800d05ca205a018c2ef001a03040188093008a205c2748267015100c6006822f047a011401882ef01530ccc12040598e3601640004045818200341778817048206ec38d807d008a02a431c8acc808b03041778817083200340dd8241015a0bac38d807d008a1b846b28f6d0b760ecc31c8b0d0ca21c32056c2ef015a02fc08981bb001a205c120871b00fa18e411a8b0d20664a7c28e870c817f0bbc0dd800d102e090438d807d18163c62056c2ef0376003440b82410e3601f405689bf213628ca056c425072a0bbc0dd800d102e090438d807d081500262c380088133) (ReplayFast.packedGroup 6 0xd437083230cb602041d5804300120116057817c80871b848fd8d6507d61efc1358eef00861b8433280450cb5020601a86e123f63594332865b13ca1fc400483eb0f7e09ac02180458b763fca004c009005900d6332811b07524aa4058897d05a60ce43df86590013123c0044033806a056c01940358636021a019c08100aa032400580cd007a0374054803302e2003c01a80450195021e040800b001e00cc0b8803d01ba02a485d83ad07523b5c0b183b107c60f9416b80a70b0243ec8c6821f03250206040800b010d020606d803300aa05c4040815520ee0cd4338814e810300f4054800b001e031c165904080670304040803d015200cc0634087810e031a040c00b001e03dc01e80a901ba19bc1928081063647642e78be9019616040464081810e00f400780a9018e032418380cd01ee015403e87b501f6087c09980d9008e0204286847d0b8e3b6c160818b1801021e01e800f031a02a203ecd93019101e66c9832500d501be03780f100f213cc08a4079816e1284837406d843e089c6fe817080d7024c063406980b6015404c81a280cb141c07c804680b700543308006808302ac08180be805716140158041019616b42a880cc80831624063402b8b0a050a003c007006e00ac00a80c900160af40074007806e00ac0238007018e142c00a80550192002c00787b5060e087c6e6808a806f00f4034801480570c6c01583af0762023c86e80788057058c00a808f006e00ac2458cbf00fa01e201bc041006e0d7c00a404182f2058c00380c7008e00542ea883b00562f6c23a8086806f05dc00a871d0082130c01b8cbf0e7e44c41c2404182f2005402080e1014101060b1802b807a01b438e8017013a01540238007018e142c0478edb021e01940864007802a00ac10f85f90dc2001a015c00b0e3a00ac04e858900b6058c02381951e82268c020812080570054208808f001e037406d87b500ca032200ac08f02e201ac00a8047001600ac05180cb024e4a340ca81270b1215f40b1859b03b2075c8a78e00814702f40b84053844e030200ac03d00d6005c00a88370762028c029865f011e01e606d8d2301b9005603c8015014641f42318ed3075101e6182800b011e05c4031c00f044e061a029c03d014601ac0238017002a0654015817b0e7e2a3423a8ec9019900ae0058078802b002c00a821f02e205540358063007a005c126839102c6011c01590170cbe037c8298128802b01ac031803d002e002c00a865f0056014c03cc0a302e2003c03c80dc8057009c01585e30141014e0b8808f001e1ac463b4015807a028c005806b002e029400a8052814b01ac03180a302e2023c39f817b0165014e01e80a30016055404781710e5e033c3588053014a444c4dc40cf801600f40b881550b92018c067814d028a17ca067c0a302aa05c404789e7040a029407a40b382aa02cc80b80bd844e003a059c9b9028a28b2052c2dd0225028e65f80c902e2023c87280a3197e3cfa051c06300d605c4005815102420524079406380d6008c0dc806280d7002c0078171011e089c035809118de0cbc20f8951029d01ae047817100d6032487280c080d70c6c005806b0e3a02740478171001e037406d84b521ca348c1e3912901910286128838a802b0054230409b9fe205c2048c03d0cc6245203cc079018d023e01e803080f300f403c803080fb0ec465e4079a1ca01e41d88cbd019101e611387b50192011c11387b50a160c6c1f283e318de0cbc19480cf05b210a421180ff0a421afc18583ad02c634ac5ed81b30992165c1f883d10a9a04c2034c48b00d9019618d867680c7162c031805b007a018c060800b006200f400b80690e7e122c0b882270311018e0b18047018e0654695405b807a016c05981f90b363c8c01e801707b601841ae405b807a005c031805b0b36069406a803d002e024411c86e302e62052031c3ad07561b8493d405b83de07f2029c0e3022e261407a404182c6414c023403d807a0194031817702f2010403c805500a619944be87bb00b501e6005800f007a019406e8063008e033428681631db6036402083b108b1010601e80790752494c371804080f30ea40238135062a003c0318305008e058c03c805506523b6c10f83a301b101e601e8315001e0c14031871d00fa432c332830f07d5018e01e90030f7200f4050803d03f600f42c281a301f6015c0b8800b001e053c81280c6807b011c01e80cb00c601e402a4081819a056c860407981b211f476580cc80c701e40318665075a0eac182831507620bdc0c3912f01b901e6031817700f2176c04d8d65010227043df4079807a05fa031c06300aa01e40478019075247f41d583050d121a2c0bb821d030d01e602b80db078e048c33286a50d5619cc16b805b80b614aa031c0a301b200f603c803d0e7e008c03140a38c86032c0c180cc80af011c8fb901d00aa164c20f805681173e540aa403d8116059427580bd007902860fd8bf68133058c02f409786fa093c3218cbf02a5013e0078031044e013a02fd1b5008d01366e8804d00be002c049c00f020602a2026c04d018d017e60780fb0b0a2222027c05500620a74068404d8f3603ec0278fce8003000425980048003111c222804d02e211ac00280010046107c005809308ce086412f862b074a0294907805e81273bcc000404d800a)))) (q (q (ReplayFast.packedGroup 6 0x44004800f1e8e087c9488035007d004600680cd0022005406580a70039005627e8011015200340b8801301b204bc01280db002a00c400c800b01a2003c033832b1e8e0084016810101fa088c2838047076a0114021908c802b0044149801a8023011c00a800900260044065800b00ce003c06880d906563d1c07d8017231a37e4172841f23060152008c011003a0332008c015001a00ac09e80d1004a0ed41db801301b20024066812f03c2482c7a2804700ca003c0088477062500ae00a802502e2034400980d90b5200242c480cd025e159c905803b008e0194015800f00ce06540728f2108ee08241f183e50976018c0b587648037006c012402d84fe0f92012c00d01b9008665780088037002c05481710096036a00bc03100a605c2006c009101a03340048047001a0344065920d1b0e02a2006c009004605fc00b800d0bb6083c23a80cd0042011a00bc013002e009400d800901b200c40548393185a02542b384731fca1354485402b8ace144c3588821071d0096153800c80430654764401b85fe003400485670726223413d828307c20142006c01b05f200c4006801b0ff20022006c01b244a002c0b8800d0042006c17c800f01b202a415081371cee1e7a010c4f30037003409f801b0042036a00dc5fb0011004e0118008801b002470681710016003417c84ef0a02003c01882271e8e03441e29010801b002c0048e0d001a0bc406d815502e23fdc80b400d878e003c0b884b50061002606080130152033406380090206329c065400980122514004801b00720c94004804d00360cbc10f800d00561a84062816f1fe2009402a813f012d006e1d28008801b0c2400d832b00260024026800c8037004c192802c8027004c01e80d11632004c00482f1072607e428b82aa8027002401b801b07822fb416b80130d5200aa00dc0370036087c7f8802b00120e4c13e82d700261aa200dc037002e00ac35080090726006c075813b007f04fc0a9403780c200ac0b8901702aa005400482a7003701cc77c801a8057010401580370182087c01f404181b6002417c8037018239dc03c806e806f002491280da8057036c44a8009806e0104166804f005600dc020814b20660024061404f806e00ac020805d020e0b34027814b064a43446c9902700b2410420f80ad0a9e05c410f838322d204fc34a8e2b188e3d4a027c04f02e2016601b8041005603b408390f300b9013e0158041006e041c02e90410056010401b814b07020172020c0dd0056031c02080c10152422c068404585c2076c1f44041805602a402080d9001600dc004804502e2012e00781470061011600580c70996087c820800e8083031c01b802b01520104068908b0181010606e8009006201dc02080c920be348c42b800e80830c6c69183b1202a0ebc601800e805700dc020804b008a037406380d9005600c402c8d230762013c65e80d0809f0374015803100aa0b741cd800b001e013c0b3817080b3010402d80d100b23d1c7a2800e80b3011401b8041018e03640158031006a0302015c01901a2002c0078f47043e00ac16b80590fc2015202cc06902e219bc155402b80320344005800f206603ec06e802b07d2075c0d481a300ea058c02c805f00a901a62f2887306d20f1a02cd039094605c2022c00b001e01a402c85d5008a198c87b8f4680b301ac0b880591e8e0112035c00b013e0112034c00b008a027c02a800b008a012c0188285001e01a406e806d1d8d01a602a864f02a9011602280d0809700dc06d40458122001a020c041000e024400b80c10056031c06c807d03f603ec034404181ba04f406880c100560e5a01bc4fd006e031c0668f150aa2032a01bc00b008200dc071801901ea29bc279806b021d00de020800b01ea107c022802b006e047c0258f46808b002c0208a6f027229dc65384fd0231010606380c1008200ac01b804509e60364035c66b083e10940b885ff16320342022c00b00820114015803700d613f4159406b883e087c8e1806182e201661138030808b00c42d48017083e0114025c21f044e470c0b8404580ce0ca2020c041018e13f420f80310016012c00780450151012e00589a30216039c879904102e2087c8e14041818e0064005800f009601640208ca702490166005800f2066002c035404b8032002c007804b00d640ca025c4fd149900de38e8037002a1c9c3ec4045820604aa01fcf4700820cba008c2891f6240cc7a3803f0ace0c2428c8185180e4624084850702e200440b68edb21d60a341d34043876e0e7c23d857e806b087c113809a802f016c01e8016806707240e0815e805b0334063806b194d00861e386a48033006401080088033002400c803d197a02d48fe83a9064600b401980af00e221ea019d1fd006a0e82016c6890fc2034c1f582fb1cf9002601e803300120c6c1d6802d07d6010c074804b00b1010e019802d0f7e0fac1388033005a1efc004913107d60c6c021815701ae0dac1358740808700cc01683eb00120c6c1d6803d01de08f402c402d806600f4021808900fe00b2021c03d00660024022804306360eb465e866500b203bc03080831c1e123426c865880c323a40ab405986360eb489890bb0cca01844c38ed700b1011618d849880870e0c004c03d00660024005800f031e02a201ac3a9064601141d540098cca) (q (ReplayFast.packedGroup 4 0x22001c0130da60064393801d006200e40014009804e008401a801d0062002c01f80370022035c5248eff001200b422d807b04f100260058009028100fe0138035001609f42f88d0f001600d41b3824d042a09ea01ac01d0062009c00980210da6496c2218a65007e23f2016c017017200b401a80851cf500360068da8807f0034388403d801a0dc201dc00d053d00e600682c8806f00340ea4035801a290a003ccab000d00c63d78006805f00345b3402d801a295a015c00d146d009e7948006804b00344f240218e2e001a00ec715000d006e2b8800680333bd40034017801a0f4a00ac00d0605004e33c800680230034301400f8732001a006d105000d002601385f10301001e00980cb0016004400a8007001a002400c80a901a2003c2b1844d01b200440108507008e38d40b48054802b004402b80068027001c00880570b52001c008800d001211142e880190152029c2e780d10ace14d402380fb1e6d001e005800d01ba011c009800709fa065400b80090022104427e802e800f004c01880db05ba00540088009019a03647db81d70036001c054878f0a6e332200dc01100121c9c330805501ca163c1c68194802f1434004801109fa065406c8edf023a015200ac03100220024068801509fa03340ca84110a1a3d6c054401581a2) (ReplayFast.packedGroup 3 0x9c0038031004644b429880951aae11ac48180010091000e01380210062000c16d8023005e242a001c027006200740108003001600247bd846b09aa3d4c4858029003e2e3c0968242801300842ce80270062007401a800908e600345328095069617d40a08243005a3ffc1ba400d804e00c400e802100321c9c0098003001211cc2d0859d0da6002c27384b90cb61a5400680bb038607b40ae802d22ba49b2006c0190e4e0abc006826b055900364e0827a8013008401380190e4e004c36b80030752005c0128191075a146c01e400380261b4c00c8727004e00840018009002e0094705800c8013000c00986d70752))) (q (ReplayFast.packedGroup 2 0x311c5fb80148003004c36a80190e5200d400e803100123a7c00280010019001656d80050a6100260138007000600c40048adb004602547f2400980261b5c0138007000600d400e803100022ba40088af700123a8426b803b047600ac74940118b56394c006caf700132c043198af08003004c36a80190e52) (q (ReplayFast.packedGroup 1 0x643948027000e000c018800b1fca0584019885f012a001425c81a524d900160188007012a02bc05d80010a32009c001801d001605840198f5311fa) (ReplayFast.packedGroup 0 0x3c00d80010a32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39565 : (runProg 6 (evenMask 217) (s39565,get4 s39565 0) p39565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h100 h104 h107 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,Z5488,Z800,Z800⟩,⟨(R Z1658 u94 94),Z6104,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,(R Z6889 u85 85),Z2613,Z2613⟩⟩,⟨⟨Z287,Z4934,Z287,Z287⟩,⟨Z1027,(R (R Z5637 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1888,Z6272,Z1888,Z1888⟩,⟨(R Z2849 u63 63),(R Z7652 u85 85),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z457,(R (R Z5234 u63 63) u127 127),Z457,Z457⟩,⟨(R u84 Z1227 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6424,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5380,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1427,(R (R Z5871 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6586,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,(R (R Z5507 u63 63) u127 127),Z869,Z869⟩,⟨Z1718,Z6146,Z1718,Z1718⟩,⟨Z2657,(R Z6997 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4978 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5716 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6310 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2878,(R (R Z7766 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),(R Z5282 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R Z5803 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z6462 u85 85),Z2151,Z2151⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z699 u94 94),Z5401,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1464,(R Z5986 u68 68),Z1464,Z1464⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6630,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4594 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z5557 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1749 100),Z6190,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7276 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5027 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z5307,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1352,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1352,Z1352⟩,⟨Z2200,Z6502,Z2200,Z2200⟩,Z3317⟩,⟨⟨(R u71 Z733 71),(R Z5423 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),(R Z6026 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2498 104),Z6690,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4689 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5586 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1792 100),Z6232,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2803 126),(R Z7578 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5193,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2021 71),Z6392,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5327,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1384,Z5850,Z1384,Z1384⟩,⟨(R u100 Z2279 100),(R Z6544 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3359⟩,⟨⟨Z778,(R (R Z5463 u63 63) u127 127),Z778,Z778⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6062 u28 28),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u121 Z2550 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4254,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,Z5492,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6118,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6893,Z2620,Z2620⟩⟩,⟨⟨Z292,Z4949,Z292,Z292⟩,⟨Z1038,Z5645,Z1038,Z1038⟩,⟨Z1897,Z6284,Z1897,Z1897⟩,⟨Z2854,(R Z7686 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R Z462 u12 12),(R Z5259 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5791 u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6438,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z654,(R Z5384 u107 107),Z654,Z654⟩,⟨(R u84 Z1431 84),(R Z5958 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2393 126),(R Z6594 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4367 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z5517,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,(R Z6162 u116 116),Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R Z7097 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z5009,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5722 u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u104 Z1953 104),Z6318,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7776,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z485,(R Z5288 u109 109),Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5807 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6478 u85 85),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z704 u94 94),Z5406,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5994 u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4614 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,Z5568,Z909,Z909⟩,⟨(R u100 Z1754 100),Z6198,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2735,Z7299,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z5040,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6360,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z578 76),(R (R Z5311 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1359,(R Z5832 u109 109),Z1359,Z1359⟩,⟨Z2207,Z6512,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u71 Z742 71),(R (R Z5430 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,Z6036,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4702,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z969,Z5610,Z969,Z969⟩,⟨(R Z1817 u107 107),Z6244,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2812 126),(R Z7591 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5207 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2058 104),Z6400,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z609,Z5363,Z609,Z609⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R u76 Z2284 76),(R Z6556 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3376⟩,⟨⟨(R Z783 u12 12),Z5468,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6072,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2564,(R (R Z6808 u28 28) u68 68),Z2564,Z2564⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z5497,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z6126,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6898,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u69 69),Z4960,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1049,(R (R Z5649 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1909,Z6294,Z1909,Z1909⟩,⟨Z2863,(R Z7738 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z470 76),(R Z5268 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z6446,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3118 u116 116)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R Z5966 u68 68),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2402,Z6602,Z2402,Z2402⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4554 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5538,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1736 u36 36),Z6174,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5733,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1959,Z6326,Z1959,Z1959⟩,⟨Z2913,Z7781,Z2913,Z2913⟩⟩,⟨⟨Z509,Z5294,Z509,Z509⟩,⟨Z1322,(R Z5811 u107 107),Z1322,Z1322⟩,⟨Z2183,(R (R Z6486 u85 85) u116 116),Z2183,Z2183⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5411 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z6004 u68 68),Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6652,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3547⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4633 u109 109),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z938 u20 20),(R (R Z5576 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,Z6206,Z1758,Z1758⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7413 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z5045,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5754 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z6368,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u76 Z585 76),(R Z5318 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5838,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2243,(R Z6526 u116 116),Z2243,Z2243⟩,Z3325⟩,⟨⟨(R u71 Z749 71),Z5454,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z6044,Z1600,Z1600⟩,⟨(R u57 Z2524 57),Z6708,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4717 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5618 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6254 u28 28),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5216,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6408,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z621,(R (R Z5372 u63 63) u127 127),Z621,Z621⟩,⟨Z1392,Z5860,Z1392,Z1392⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6564 u28 28) u116 116),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3386⟩,⟨⟨Z788,(R (R Z5472 u63 63) u127 127),Z788,Z788⟩,⟨Z1641,Z6080,Z1641,Z1641⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6844 u28 28) u68 68),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4330,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R Z5502 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6938,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z4964,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5708 u107 107),Z1082,Z1082⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z6302 u85 85),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2874,(R (R Z7752 u28 28) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z477 76),Z5275,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5799 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,(R (R Z6454 u28 28) u85 85),Z2136,Z2136⟩,(R Z3123 u116 116)⟩,⟨⟨Z680,Z5397,Z680,Z680⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5974 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2425 u63 63),Z6620,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,(R (R Z5551 u107 107) u109 109),Z899,Z899⟩,⟨(R u100 Z1741 100),Z6182,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2677,(R Z7254 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z5022 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5738,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1963 104),Z6340,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2926 u116 116),(R Z7796 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨Z1338,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1338,Z1338⟩,⟨Z2188,(R Z6494 u28 28),Z2188,Z2188⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z5416 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,(R Z6018 u68 68),Z1558,Z1558⟩,⟨Z2487,(R Z6666 u116 116),Z2487,Z2487⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5582,Z943,Z943⟩,⟨(R Z1788 u36 36),Z6222,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2769 u85 85),(R Z7522 u28 28),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5053 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1184,(R Z5759 u107 107),Z1184,Z1184⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6378,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5323,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1373,Z5844,Z1373,Z1373⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6534 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3352⟩,⟨⟨Z768,Z5458,Z768,Z768⟩,⟨(R Z1604 u127 127),(R Z6054 u85 85),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6717 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩⟩,⟨⟨⟨Z268,(R (R Z4730 u63 63) u127 127),Z268,Z268⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5628 u109 109),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1874,Z6262,Z1874,Z1874⟩,⟨Z2829,Z7614,Z2829,Z2829⟩⟩,⟨⟨Z436,(R (R Z5221 u63 63) u127 127),Z436,Z436⟩,⟨Z1223,Z5783,Z1223,Z1223⟩,⟨(R u104 Z2071 104),Z6416,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z3033 57)⟩,⟨⟨Z631,Z5376,Z631,Z631⟩,⟨(R u76 Z1423 76),(R (R Z5865 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2313,Z6572,Z2313,Z2313⟩,Z3413⟩,⟨⟨(R u76 Z796 76),(R Z5478 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1653 u94 94),(R Z6094 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2608 u116 116),Z6885,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),Z5489,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,Z6112,Z1659,Z1659⟩,⟨Z2614,Z6890,Z2614,Z2614⟩⟩,⟨⟨Z289,Z4935,Z289,Z289⟩,⟨Z1030,Z5641,Z1030,Z1030⟩,⟨Z1893,Z6278,Z1893,Z1893⟩,⟨(R Z2850 u63 63),(R Z7653 u85 85),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,(R Z5239 u109 109),Z459,Z459⟩,⟨Z1232,(R (R Z5788 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u104 Z2076 104),Z6428,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5381 u63 63) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5872 u63 63) u127 127),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2388 126),Z6588,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4358,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R (R Z5508 u63 63) u127 127),Z873,Z873⟩,⟨Z1720,Z6148,Z1720,Z1720⟩,⟨Z2658,Z7002,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z313 7),Z4989,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5718 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6312 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2885,(R Z7767 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z482 76),(R Z5283 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),(R Z5804 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6464 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z701 u94 94),(R (R Z5402 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5988 u68 68),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6632,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4598 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1750 100),Z6192,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2719,Z7277,Z2719,Z2719⟩⟩,⟨⟨Z334,(R (R (R Z5028 u63 63) u107 107) u127 127),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5745,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,(R Z6354 u85 85),Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z7850,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z573 76),Z5308,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1353,(R Z5828 u109 109),Z1353,Z1353⟩,⟨Z2202,Z6506,Z2202,Z2202⟩,Z3318⟩,⟨⟨(R u71 Z736 71),Z5427,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1580,(R Z6028 u68 68),Z1580,Z1580⟩,⟨(R u104 Z2500 104),Z6692,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4691 u63 63) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z950 84),Z5606,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1794 100),Z6234,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2806 126),(R Z7588 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5199 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z5770,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R Z6394 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z599,Z5338,Z599,Z599⟩,⟨Z1385,(R (R Z5851 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u76 Z2281 76),(R Z6546 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3372⟩,⟨⟨(R Z779 u12 12),(R Z5464 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6064 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4274,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R Z5493 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6120,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,Z6894,Z2622,Z2622⟩⟩,⟨⟨Z293,Z4950,Z293,Z293⟩,⟨Z1044,(R (R Z5646 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1898,(R Z6286 u116 116),Z1898,Z1898⟩,⟨Z2855,Z7702,Z2855,Z2855⟩⟩,⟨⟨(R Z464 u12 12),Z5265,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5792 u107 107) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z6440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z657,(R Z5386 u107 107),Z657,Z657⟩,⟨(R u76 Z1432 76),(R Z5960 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2394 126),(R Z6596 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z5519,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1733 u36 36),(R Z6164 u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2662 u116 116),(R Z7136 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z5010,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5723 u107 107),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u104 Z1954 104),Z6320,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7778,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z486,(R Z5289 u109 109),Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5808 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,(R Z6480 u85 85),Z2171,Z2171⟩,(R u126 Z3204 126)⟩,⟨⟨Z705,(R (R Z5407 u63 63) u127 127),Z705,Z705⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5996 u68 68),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2461,(R Z6646 u116 116),Z2461,Z2461⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4615 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,Z5570,Z910,Z910⟩,⟨Z1755,Z6200,Z1755,Z1755⟩,⟨Z2738,(R Z7322 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5041 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5750,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6362 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u76 Z579 76),(R (R Z5312 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1360,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1360,Z1360⟩,⟨Z2208,Z6518,Z2208,Z2208⟩,Z3322⟩,⟨⟨(R u71 Z745 71),Z5433,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z6038,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z6702 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4706 u63 63) u127 127),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z997 84),Z5614,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6248 u85 85),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2813 126),(R Z7593 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5774,Z1212,Z1212⟩,⟨(R u104 Z2059 104),(R Z6402 u85 85),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z615,(R Z5364 u107 107),Z615,Z615⟩,⟨Z1389,(R (R Z5856 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u100 Z2285 100),(R Z6558 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3382⟩,⟨⟨(R Z784 u12 12),Z5469,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1637,Z6074,Z1637,Z1637⟩,⟨Z2570,(R (R Z6818 u68 68) u85 85),Z2570,Z2570⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R (R Z5498 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,(R Z6899 u116 116),Z2630,Z2630⟩⟩,⟨⟨(R Z297 u69 69),Z4961,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,Z5650,Z1076,Z1076⟩,⟨(R (R Z1919 u69 69) u109 109),Z6296,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2864,(R (R Z7739 u28 28) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z472,Z5270,Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5796 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3119 u116 116)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5390 u109 109),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5968 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2406,Z6608,Z2406,Z2406⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4562,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5548,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1738 u36 36),Z6176,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2667,Z7220,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z5018,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5735,Z1129,Z1129⟩,⟨Z1960,Z6328,Z1960,Z1960⟩,⟨(R u104 Z2914 104),Z7791,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z514 u12 12),Z5296,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1328,(R Z5812 u107 107),Z1328,Z1328⟩,⟨Z2185,(R (R Z6488 u85 85) u116 116),Z2185,Z2185⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z714 7),Z5413,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,(R Z6006 u68 68),Z1554,Z1554⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6658,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3548⟩⟩,⟨⟨⟨Z88,(R (R (R Z4647 u63 63) u109 109) u127 127),Z88,Z88⟩,⟨(R Z940 u20 20),Z5577,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z6208,Z1763,Z1763⟩,⟨Z2757,(R (R Z7451 u28 28) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5046 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5756 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6370,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z588 76),(R Z5319 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5840,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2245,(R Z6528 u116 116),Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u71 Z751 71),(R Z5455 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1601 u127 127),Z6046,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6710 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4718 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5619 u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z6256 u28 28),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2825,Z7598,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z5218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5780,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6410 u28 28),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z623,(R Z5373 u107 107),Z623,Z623⟩,⟨Z1393,(R (R Z5861 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2306,(R Z6566 u28 28),Z2306,Z2306⟩,Z3388⟩,⟨⟨(R u76 Z790 76),(R Z5475 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1642,Z6086,Z1642,Z1642⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6852 u68 68),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5503,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6957 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4965 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5710,Z1088,Z1088⟩,⟨Z1924,(R Z6304 u85 85),Z1924,Z1924⟩,⟨(R Z2875 u127 127),(R Z7753 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5276 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5800 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2138,(R (R Z6456 u28 28) u85 85),Z2138,Z2138⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z683,Z5398,Z683,Z683⟩,⟨Z1447,(R Z5978 u68 68),Z1447,Z1447⟩,⟨(R Z2427 u63 63),(R Z6622 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5553 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z6184,Z1743,Z1743⟩,⟨(R (R Z2689 u20 20) u36 36),Z7258,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5023 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5740,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1965 104),(R Z6342 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2939 57),(R Z7828 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5302 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,(R Z6496 u28 28),Z2194,Z2194⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z5417 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R Z6020 u68 68),Z1574,Z1574⟩,⟨(R u104 Z2488 104),(R Z6668 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4674,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5583 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1789 u36 36),Z6224,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2770 u85 85),Z7535,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5054,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z6380,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u76 Z595 76),Z5324,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1375,Z5845,Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6536 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3353⟩,⟨⟨Z772,Z5459,Z772,Z772⟩,⟨(R Z1605 u127 127),(R Z6056 u85 85),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),(R Z6718 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3725⟩⟩,⟨⟨⟨Z269,Z4922,Z269,Z269⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1876,Z6264,Z1876,Z1876⟩,⟨Z2838,Z7615,Z2838,Z2838⟩⟩,⟨⟨Z440,Z5222,Z440,Z440⟩,⟨Z1224,Z5784,Z1224,Z1224⟩,⟨(R u104 Z2072 104),Z6418,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z646 u69 69),Z5377,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1424,(R (R Z5867 u63 63) u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6574,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3422⟩,⟨⟨(R u76 Z797 76),(R Z5479 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1654 u94 94),(R Z6096 u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2610 u116 116),Z6886,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4221 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z803 76),Z5490,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,(R Z6891 u28 28),Z2617,Z2617⟩⟩,⟨⟨Z290,(R (R Z4936 u63 63) u127 127),Z290,Z290⟩,⟨Z1032,(R (R Z5642 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1894,Z6280,Z1894,Z1894⟩,⟨(R Z2851 u63 63),(R Z7657 u85 85),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z460,Z5245,Z460,Z460⟩,⟨Z1235,(R (R Z5789 u107 107) u109 109),Z1235,Z1235⟩,⟨(R u104 Z2080 104),Z6434,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3071⟩,⟨⟨Z652,(R (R Z5382 u107 107) u109 109),Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5954 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2390 126),Z6590,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,Z5510,Z881,Z881⟩,⟨Z1729,Z6158,Z1729,Z1729⟩,⟨Z2659,Z7005,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4990 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5719 u107 107),Z1114,Z1114⟩,⟨(R u104 Z1951 104),Z6314,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7773,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z483,(R (R (R Z5284 u63 63) u107 107) u127 127),Z483,Z483⟩,⟨Z1288,(R Z5805 u107 107),Z1288,Z1288⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6468 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z702 u94 94),Z5403,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5990 u28 28) u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6638,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4602 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5562 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1752 100),(R Z6194 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2731,(R Z7288 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z6356 u85 85),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7852 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5309 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1355,(R Z5829 u109 109),Z1355,Z1355⟩,⟨Z2204,Z6508,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R u71 Z739 71),Z5428,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,Z6030,Z1581,Z1581⟩,⟨Z2503,(R Z6694 u116 116),Z2503,Z2503⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4695,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z952 84),(R (R Z5607 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1797 100),Z6236,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2807 126),(R Z7589 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5205,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1205 u20 20),Z5771,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6396 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2964 121)⟩,⟨⟨Z605,Z5350,Z605,Z605⟩,⟨Z1386,(R (R Z5852 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u100 Z2282 100),(R Z6548 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3373⟩,⟨⟨(R Z780 u12 12),Z5466,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6068,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R (R Z6794 u68 68) u85 85),Z2560,Z2560⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4278 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z6122 u85 85),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R Z294 u69 69),Z4955,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1046,Z5647,Z1046,Z1046⟩,⟨Z1900,(R Z6288 u116 116),Z1900,Z1900⟩,⟨Z2857,(R Z7734 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z467 76),Z5266,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),(R (R Z5793 u107 107) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),(R Z6442 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z663,(R Z5387 u107 107),Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5962 u68 68),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2396 u109 109),Z6598,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3446⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4418 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),(R (R Z5520 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1734 u36 36),Z6168,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2663 u116 116),Z7142,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5012 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1955,Z6322,Z1955,Z1955⟩,⟨Z2908,Z7779,Z2908,Z2908⟩⟩,⟨⟨Z491,(R Z5290 u109 109),Z491,Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5809 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2177,(R Z6482 u85 85),Z2177,Z2177⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z707 7),Z5409,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5998 u68 68),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6648 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R (R Z5571 u63 63) u127 127),Z915,Z915⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7366,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z5042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5751 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6364 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z582 76),Z5316,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1361,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1361,Z1361⟩,⟨(R Z2213 u171 171),Z6522,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3323⟩,⟨⟨(R u71 Z746 71),Z5441,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z6040,Z1590,Z1590⟩,⟨(R u57 Z2515 57),(R Z6704 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5615,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1846 100),Z6250,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5213 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5776,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6404 u85 85),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z618,Z5370,Z618,Z618⟩,⟨Z1390,Z5858,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6560 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3384⟩,⟨⟨(R u76 Z785 76),Z5470,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1638,Z6076,Z1638,Z1638⟩,⟨Z2576,(R (R Z6839 u28 28) u68 68),Z2576,Z2576⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4310 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5500,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6132 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,Z6900,Z2631,Z2631⟩⟩,⟨⟨(R Z298 u69 69),Z4962,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,(R (R Z5651 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1920 u69 69),Z6298,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2872 u127 127),(R Z7750 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z473,Z5273,Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5797 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z6450 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3120⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5395 u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5970 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2408,Z6614,Z2408,Z2408⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5549,Z895,Z895⟩,⟨(R u100 Z1739 100),Z6178,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2668,(R Z7250 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z5019,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5736,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1961 104),Z6334,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2920 104),(R Z7794 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5297 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1336 u94 94),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2186,(R Z6490 u85 85),Z2186,Z2186⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z5414 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,(R Z6008 u68 68),Z1555,Z1555⟩,⟨(R u104 Z2482 104),Z6660,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),Z5578,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨Z2766,Z7458,Z2766,Z2766⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5048,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1177 u85 85),(R Z5757 u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6374,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z591 76),Z5320,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1369,Z5841,Z1369,Z1369⟩,⟨Z2248,Z6530,Z2248,Z2248⟩,Z3328⟩,⟨⟨Z754,(R Z5456 u109 109),Z754,Z754⟩,⟨(R Z1602 u127 127),Z6048,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2538 121),(R Z6712 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩,⟨⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5622 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨Z2826,(R Z7603 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z5219,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5781,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6412 u28 28),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z625,(R Z5374 u109 109),Z625,Z625⟩,⟨Z1421,(R (R Z5862 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2308,(R Z6568 u28 28),Z2308,Z2308⟩,Z3390⟩,⟨⟨(R u76 Z791 76),(R Z5476 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,Z6090,Z1649,Z1649⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6855 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4334 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z859 u85 85),(R (R Z5505 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1706,Z6142,Z1706,Z1706⟩,⟨Z2655,(R Z6961 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z4976,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5714,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R Z2876 u127 127),(R Z7763 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5277 u107 107) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,(R Z6458 u85 85),Z2140,Z2140⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z689,Z5399,Z689,Z689⟩,⟨Z1459,(R Z5980 u68 68),Z1459,Z1459⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6626,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4586 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5555 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,(R Z6186 u85 85),Z1744,Z1744⟩,⟨(R (R Z2690 u20 20) u36 36),Z7261,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5024 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5741,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1966 104),(R Z6344 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2940 57),Z7829,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z525 76),Z5305,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1340 u94 94),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2196,Z6498,Z2196,Z2196⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z723 7),Z5418,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u63 63),(R (R Z6022 u68 68) u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 Z2489 104),Z6670,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4682,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z5584,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u36 36),(R Z6226 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2771 u85 85),Z7538,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z387,(R (R Z5055 u63 63) u127 127),Z387,Z387⟩,⟨Z1197,(R Z5761 u109 109),Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z6386,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5325,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1376,(R (R Z5846 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6538 u28 28),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3355⟩,⟨⟨Z773,Z5461,Z773,Z773⟩,⟨Z1606,Z6058,Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R (R Z6719 u68 68) u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩⟩,⟨⟨⟨Z270,Z4927,Z270,Z270⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5635,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1879,Z6266,Z1879,Z1879⟩,⟨(R Z2847 u63 63),(R Z7630 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z446,(R Z5227 u109 109),Z446,Z446⟩,⟨(R u84 Z1225 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6420,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5378,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u84 Z1425 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6576,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3424⟩,⟨⟨Z798,(R (R (R Z5480 u63 63) u107 107) u127 127),Z798,Z798⟩,⟨(R Z1655 u94 94),Z6098,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2611,Z6887,Z2611,Z2611⟩,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4249 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z808,Z5491,Z808,Z808⟩,⟨(R u1 Z1666 1),Z6116,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6892,Z2619,Z2619⟩⟩,⟨⟨Z291,Z4941,Z291,Z291⟩,⟨Z1034,Z5643,Z1034,Z1034⟩,⟨Z1895,Z6282,Z1895,Z1895⟩,⟨Z2852,(R Z7659 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5246 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5790 u107 107) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6436,Z2083,Z2083⟩,Z3079⟩,⟨⟨Z653,(R Z5383 u107 107),Z653,Z653⟩,⟨(R u76 Z1430 76),(R Z5956 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2391 126),Z6592,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4365 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5513 u109 109),Z882,Z882⟩,⟨Z1731,Z6160,Z1731,Z1731⟩,⟨(R Z2660 u116 116),Z7006,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z5002,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5720 u107 107),Z1121,Z1121⟩,⟨(R u104 Z1952 104),Z6316,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7775,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z484,(R Z5285 u109 109),Z484,Z484⟩,⟨Z1296,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1296,Z1296⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6472 u85 85),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z703 u94 94),Z5405,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5992 u28 28) u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6642,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4613 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R (R (R Z5565 u63 63) u109 109) u127 127),Z907,Z907⟩,⟨(R u100 Z1753 100),(R Z6196 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2732,Z7289,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z336 7),Z5039,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5748,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6358,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z576 76),Z5310,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1358,Z1358⟩,⟨Z2206,Z6510,Z2206,Z2206⟩,Z3320⟩,⟨⟨(R u71 Z740 71),Z5429,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1582,Z6032,Z1582,Z1582⟩,⟨Z2507,Z6698,Z2507,Z2507⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4698,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z958,(R Z5608 u107 107),Z958,Z958⟩,⟨Z1803,Z6240,Z1803,Z1803⟩,⟨(R u126 Z2809 126),(R Z7590 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),Z5772,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6398,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z606,(R (R Z5351 u63 63) u127 127),Z606,Z606⟩,⟨Z1387,Z5853,Z1387,Z1387⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6554 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3375⟩,⟨⟨Z782,Z5467,Z782,Z782⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6070,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2563,(R Z6795 u68 68),Z2563,Z2563⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z6124 u85 85),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,Z6897,Z2625,Z2625⟩⟩,⟨⟨(R Z295 u69 69),Z4956,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1047,Z5648,Z1047,Z1047⟩,⟨Z1903,Z6292,Z1903,Z1903⟩,⟨Z2858,(R Z7735 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5267 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1248 57),(R (R Z5794 u107 107) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R Z6444 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5388 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),(R Z5964 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,Z3469⟩⟩,⟨⟨⟨Z35,(R (R Z4466 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z891 84),(R Z5534 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u36 36),Z6172,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2664 u116 116),Z7195,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z5014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z1957,Z6324,Z1957,Z1957⟩,⟨(R u104 Z2912 104),(R Z7780 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z493,(R (R (R Z5291 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2180,(R Z6484 u85 85),Z2180,Z2180⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z710 7),Z5410,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u85 85),(R Z6002 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6650,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5575,Z917,Z917⟩,⟨Z1757,Z6204,Z1757,Z1757⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7367,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),Z5044,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6366,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 Z584 76),Z5317,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,Z3324⟩,⟨⟨(R u71 Z748 71),(R (R Z5442 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z6042,Z1591,Z1591⟩,⟨(R u57 Z2518 57),Z6706,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4709,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6252,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5215,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5777,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6406,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3018⟩,⟨⟨Z620,Z5371,Z620,Z620⟩,⟨Z1391,(R (R Z5859 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u76 Z2287 76),(R (R Z6562 u28 28) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3385⟩,⟨⟨Z787,Z5471,Z787,Z787⟩,⟨Z1640,Z6078,Z1640,Z1640⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6841 u28 28) u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4329,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6134,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6924,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z303 7),Z4963,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,(R (R Z5652 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R Z1921 u69 69) u109 109),Z6300,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R Z2873 u127 127),(R Z7751 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z476,Z5274,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5798 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6452 u85 85),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R Z3121 u116 116)⟩,⟨⟨Z679,(R (R (R Z5396 u63 63) u109 109) u127 127),Z679,Z679⟩,⟨(R u76 Z1439 76),(R Z5972 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2412,Z6618,Z2412,Z2412⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R (R Z5550 u63 63) u127 127),Z897,Z897⟩,⟨(R u100 Z1740 100),Z6180,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,(R Z7253 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5020 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1962 104),Z6338,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2924 104),Z7795,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z518 u12 12),Z5300,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1337 u94 94),(R Z5814 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2187,(R Z6492 u85 85),Z2187,Z2187⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z719 7),Z5415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,(R Z6014 u68 68),Z1556,Z1556⟩,⟨(R u104 Z2485 104),Z6664,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4669 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5580 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1787 u36 36),Z6218,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2767 u85 85),(R Z7491 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5050 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5758 u107 107),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6376,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5321,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1372,(R (R Z5842 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2254,Z6532,Z2254,Z2254⟩,Z3351⟩,⟨⟨Z758,Z5457,Z758,Z758⟩,⟨(R Z1603 u127 127),Z6052,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),(R Z6713 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩,⟨⟨⟨Z267,(R (R Z4729 u63 63) u127 127),Z267,Z267⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1873,Z6260,Z1873,Z1873⟩,⟨Z2828,Z7604,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5782 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u104 Z2070 104),Z6414,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z3032 57)⟩,⟨⟨Z628,Z5375,Z628,Z628⟩,⟨(R u84 Z1422 84),Z5863,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6570,Z2310,Z2310⟩,Z3412⟩,⟨⟨(R u76 Z795 76),(R Z5477 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1652,Z6092,Z1652,Z1652⟩,⟨(R Z2607 u116 116),Z6884,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4346,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5506,Z864,Z864⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨Z2656,(R Z6992 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z4977,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5715,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6308,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2877 u127 127),(R (R Z7764 u28 28) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5279 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),(R Z5802 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R Z6460 u85 85),Z2145,Z2145⟩,(R u126 Z3195 126)⟩,⟨⟨Z696,Z5400,Z696,Z696⟩,⟨Z1461,(R (R Z5984 u68 68) u85 85),Z1461,Z1461⟩,⟨(R (R Z2449 u107 107) u109 109),Z6628,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4590 u107 107) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z5556 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,(R Z6188 u85 85),Z1746,Z1746⟩,⟨(R (R Z2691 u20 20) u36 36),Z7262,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5026 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6348,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z7830 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z531,(R (R Z5306 u63 63) u127 127),Z531,Z531⟩,⟨Z1341,(R Z5823 u109 109),Z1341,Z1341⟩,⟨Z2198,Z6500,Z2198,Z2198⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z725 7),Z5421,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u63 63),(R (R Z6024 u68 68) u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2490,Z6672,Z2490,Z2490⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4686,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5585 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6228 u116 116),Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R (R Z7568 u28 28) u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5056 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R Z5766 u109 109),Z1198,Z1198⟩,⟨(R u71 Z2019 71),Z6390,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5326 u63 63) u127 127),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1379,(R (R Z5849 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6542 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3357⟩,⟨⟨Z774,Z5462,Z774,Z774⟩,⟨Z1614,Z6060,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6720 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩⟩,⟨⟨⟨Z285,(R Z4929 u109 109),Z285,Z285⟩,⟨Z1025,Z5636,Z1025,Z1025⟩,⟨Z1885,Z6268,Z1885,Z1885⟩,⟨Z2848,Z7631,Z2848,Z2848⟩⟩,⟨⟨Z450,Z5233,Z450,Z450⟩,⟨(R u84 Z1226 84),Z5786,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6422,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5379,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u76 Z1426 76),(R (R Z5870 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6580,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3425⟩,⟨⟨Z799,(R (R (R Z5487 u63 63) u109 109) u127 127),Z799,Z799⟩,⟨(R Z1656 u94 94),Z6100,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2612 u116 116),Z6888,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39565 ok39565)
