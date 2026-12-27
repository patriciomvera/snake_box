import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618414134) (lf 999907975236288582) (lf 90117)) (node (lf 11879637157) (lf 8412724198492798189612) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 1053962166686400598) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234498250) (lf 693629114774667272) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 80999653353768227677749252) (lf 15704580202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 8486529193584326639668) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 1130488177992351752) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 828744804203675660) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 1035911484024733720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 116560715481146) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 134700241387542) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 828753600967917590) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 17248559281) (lf 1080992560946430024) (lf 17248559281) (lf 17248559281)) (node (lf 7181475939) (lf 138003206307928) (lf 7181475939) (lf 7181475939)) (node (lf 3227993) (lf 7453376409769309945894) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335431) (lf 119855827861576) (lf 1335431) (lf 1335431)) (node (lf 1450121) (lf 136350985551916) (lf 1450121) (lf 1450121)) (node (lf 120410416455883) (lf 1117021358502264918) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 7453277314084833198088) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453732493) (lf 8264916047727113371672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174817457) (lf 105565330604086) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 8121139288) (lf 8781505939988143390732) (lf 8121139288) (lf 8121139288))) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 12885491776) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454554264) (lf 1103473179177041956) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 7969849206241004863510) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 125354795368476) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 119860458373196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778798116) (lf 1103500669249847366) (lf 6778798116) (lf 6778798116)) (node (lf 100064618266635) (lf 972874282441506864) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 4630814725) (lf 981901273039798283) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1053941275965325364) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8855464099248444571744) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7969849198544423469064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 7822257240352062128152) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 8634031089679745056822) (lf 12282388643) (lf 12282388643)) (node (lf 46734747664404) (lf 1130494775330652172) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056429) (lf 891803990382395412) (lf 2056429) (lf 2056429))) (node (node (lf 972878684850667656) (lf 810733699665920028) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12550824091) (lf 954875276826345544) (lf 12550824091) (lf 12550824091)) (node (lf 1126021967331868826) (lf 134702523793446) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309863) (lf 891813891624452122) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275589) (lf 8043600165833586163756) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 531485236082262054) (lf 828739306377019400) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 1116976279532273688) (lf 108863999836230) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 9150539922645040398388) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 128658162139236) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 918817892639277080) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 4353854988144777773078) (lf 138001997414420) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3252619) (lf 999903577189629972) (lf 3252619) (lf 3252619))) (node (node (lf 119857237680274) (lf 9150422815860589019164) (lf 119857237680274) (lf 119857237680274)) (node (lf 864796144299327662) (lf 131948912230472) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15034212570) (lf 1103490772168654896) (lf 15034212570) (lf 15034212570)) (node (lf 3162439) (lf 891802891542118436) (lf 3162439) (lf 3162439))) (node (node (lf 125906229502117) (lf 954857684774584364) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9150593983432754987092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 1071931485487005704) (lf 16712081639) (lf 16712081639)) (node (lf 1053936877918584843) (lf 7969876249829001691198) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 155659) (lf 981886979388424203) (lf 999917870841004112) (lf 155659)) (node (lf 11879637129) (lf 9150593961442522431532) (lf 11879637129) (lf 11879637129)) (node (lf 396360752573218824) (lf 1026943867054456918) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 15906726061) (lf 7453223270889304653832) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136196747268) (lf 16643981319) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11216124835161333678096) (lf 8855473082258443518004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434569) (lf 1130494775062216712) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 8412697165899917639704) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 8634058113476532584506) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 1130493676758532122) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))) (node (node (lf 15100780697) (lf 10469687324) (lf 15100780697) (lf 15100780697)) (node (lf 5033730115) (lf 16107044936) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1130512370872401982) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 972868784883367974) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 128649974579211) (lf 1597603) (lf 1597603)) (node (lf 15772016813) (lf 8412535051706494795828) (lf 15772016813) (lf 15772016813)) (node (lf 129207314784459) (lf 16643981398) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 855785093397463048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385035) (lf 810731500642664472) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 1026920777310076982) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1130522262853320712) (lf 14698586323) (lf 14698586323)) (node (lf 17249018103) (lf 8781623033578455236620) (lf 17249018103) (lf 17249018103))) (node (node (lf 48929945329673) (lf 9150638986443679940632) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1103490771363348516) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 882787995705966614) (lf 3244315) (lf 3244315))) (node (node (lf 1351843) (lf 9150638988642703196188) (lf 1351843) (lf 1351843)) (node (lf 55531042021443) (lf 8486529206778466173004) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676933) (lf 1130525565817438282) (lf 15906676933) (lf 15906676933)) (node (lf 136348502523915) (lf 909831590682116158) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 3020193804) (lf 7822338320538517733428) (lf 3020193804) (lf 3020193804)) (node (lf 43985633099788) (lf 126458870415456) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175194349) (lf 882780299124572168) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 1008906378532274230) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154915848402) (lf 1130514566540247052) (lf 134154915848402) (lf 134154915848402)) (node (lf 140754267570412) (lf 891809487940616212) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 50029859659795) (lf 8486313007608072929308) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738356244527) (lf 1080976068271767624) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 8191210137324945391642) (lf 3244337) (lf 3244337))) (node (node (lf 11611185315) (lf 8855256905078282829868) (lf 11611185315) (lf 11611185315)) (node (lf 1026937276964839618) (lf 1026937269984608340) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 630578719991365640) (lf 16577781959) (lf 16577781959)) (node (lf 954848888546885643) (lf 111063023091786) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 9739988966106397196292) (lf 1053965465221333003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 1053941275965440052) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 128658296356966) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 738667307118788620) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 128655075131446) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 138003205521428) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 909835981346619412) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1080949679992668188) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 14630469704) (lf 105015844192430) (lf 105015844192430)) (node (lf 1843297) (lf 138000521101360) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 828759099599880230) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 8855464092651374805076) (lf 113263053914246) (lf 113263053914246)) (node (lf 2040037) (lf 828744803935240200) (lf 2040037) (lf 2040037)) (node (lf 98965106786356) (lf 8191246185913173721150) (lf 98965106786356) (lf 98965106786356))))) (node (node (node (node (lf 548883) (lf 1026926274868150283) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 125355869110316) (lf 1368201) (lf 1368201)) (node (lf 58829979623499) (lf 15033172054) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 7305658325498614562824) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 702645110525100056) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9150639001836842729524) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 138001058430984) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279848181766) (lf 8486511163792654336024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719513) (lf 125356808634426) (lf 106115288719513) (lf 106115288719513)) (node (lf 103972048137830297584074776) (lf 1130507970409906202) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227925) (lf 891813891356016662) (lf 3227925) (lf 3227925))) (node (node (lf 12953264273) (lf 8412724189696705167388) (lf 12953264273) (lf 12953264273)) (node (lf 13624713411) (lf 8855392030659290234956) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 1130534361105285182) (lf 15772475619) (lf 15772475619)) (node (lf 3244399) (lf 972878686393663536) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409359877) (lf 112159246434380) (lf 1409359877) (lf 1409359877)) (node (lf 12550791331) (lf 8412553066105004310580) (lf 12550791331) (lf 12550791331)) (node (lf 129207314768067) (lf 125358956118106) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 101164197216264) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 8486313005409049673752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 918834385313693750) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 891795194289242132) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 136349643374616) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 137999715794980) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178789) (lf 7969885235038023893014) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 125358016593996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 138003608223824) (lf 1892455) (lf 1892455)) (node (lf 83571943997464) (lf 1071961177267748926) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1105927) (lf 123151745466379) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 8855355988668131672116) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177905) (lf 891787498379329544) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187981) (lf 1008889885857742872) (lf 1187981) (lf 1187981)) (node (lf 29140413874196) (lf 8634058111277509328950) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232775721031) (lf 1130534357749841932) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952545) (lf 108863999754260) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590831888008332066826) (lf 98966515908636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1008922871206674504) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 137999850012710) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 882806693040783396) (lf 3277119) (lf 3277119))) (node (node (lf 125906229436579) (lf 954857684640268332) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1117009263874195540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 792708304429285384) (lf 127008828350631) (lf 127008828350631)) (node (lf 10469212171) (lf 118759604551760) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 10268778629) (lf 1053967664244621323) (lf 10268778629) (lf 10268778629)) (node (lf 1958063) (lf 8265123228703135580212) (lf 1958063) (lf 1958063)) (node (lf 6375989319) (lf 131957099724906) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 855760899175251980) (lf 2023651) (lf 2023651))) (node (node (lf 945853788618670227) (lf 8412670144302153367576) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642841239) (lf 8633941019886220738618) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1130493676490096662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 111056043720724) (lf 3293449) (lf 3293449))) (node (node (lf 15944663597068) (lf 8633995046589074866204) (lf 15944663597068) (lf 15944663597068)) (node (lf 532528) (lf 15033172040) (lf 532528) (lf 532528)) (node (lf 6510329936) (lf 138001461477438) (lf 6510329936) (lf 6510329936)) (node (lf 3244363) (lf 891813892429758502) (lf 3244363) (lf 3244363))) (node (node (lf 10847144907794593103878) (lf 1053936877918928940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 9150621005030519259220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 7453160220494521352200) (lf 61030076801099) (lf 61030076801099)) (node (lf 98965106901044) (lf 8191327250706466537534) (lf 98965106901044) (lf 98965106901044))))) (node (node (node (node (lf 1204357) (lf 112159246352456) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 9150638997438796218412) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 1117018059967332438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 828759097586614280) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 9150287705672744402968) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 1130511267736879112) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 101164465651724) (lf 16712130791) (lf 16712130791))) (node (node (lf 83573018345606) (lf 8486529178191163850776) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614297241) (lf 131953878499386) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762026649) (lf 137999044706330) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 123155772539024) (lf 8486529180390187106332) (lf 123155772539024) (lf 123155772539024)) (node (lf 14161600707) (lf 1080976068271849548) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 1130534361507938372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 882802289357127728) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 1080976069815566412) (lf 2483134469) (lf 2483134469)) (node (lf 128654538801314) (lf 918833285130944564) (lf 128654538801314) (lf 128654538801314)) (node (lf 1053962173263995074) (lf 131956025983066) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1080995317913600174) (lf 7231979435594699227144) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 8412535036313332006936) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 954863182332723254) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 1130488178260787212) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 101166075904020) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007063) (lf 8633850931400998748188) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959832602) (lf 126456722931776) (lf 3959832602) (lf 3959832602)) (node (lf 122610245066955) (lf 1103512761596231716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 7305649328194964455450) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 8855491109851092566092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65428391780391) (lf 5534653800828964536328) (lf 65428391780391) (lf 65428391780391)) (node (lf 981868287690473483) (lf 972885284000301124) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 581639) (lf 136348502523990) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8265096207105371308084) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 9150621013826612281444) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 909801896888844296) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 1080947480969412632) (lf 1450129) (lf 1450129)) (node (lf 134152566751396) (lf 123157516910646) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641470487) (lf 138000520839188) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 130854232637460) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 8855256896282189807644) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405495) (lf 14227767368) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393488019486) (lf 1130534359494672422) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195205) (lf 999900283352629284) (lf 3195205) (lf 3195205))) (node (node (lf 12148056197) (lf 11543314476) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 119860995244116) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 891787497707831304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567060389932) (lf 1071975470918910040) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 221195) (lf 1080990363466727526) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 76971182817292) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 954865381355978810) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 1130507970141470742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 7305604289999667413014) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 1117018059967332424) (lf 12953575601) (lf 12953575601)) (node (lf 17248821465) (lf 138002266783818) (lf 17248821465) (lf 17248821465)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369))) (node (node (lf 12282355879) (lf 8265123224305089069100) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 128657088397396) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181451338) (lf 8781325793804024987656) (lf 7181451338) (lf 7181451338)) (node (lf 1080962874132037643) (lf 7969885260326791331908) (lf 1080962874132037643) (lf 1080962874132037643)))))) (node (node (node (node (node (lf 155653) (lf 100064618528822) (lf 8191327255104513048646) (lf 155653)) (node (lf 12416508069) (lf 8486511174787770613804) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 1080983764853276758) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 7969687068957837836296) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000833945388945089052676) (lf 15704342539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 8634103146174271488052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978770998051014) (lf 1103472077786349576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056518695862450) (lf 7010438364923710062604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 1053925882802651160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 1008908577555529786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 137998776270870) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 7305658333195195957270) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1035913683047989276) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 1117021358502264904) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806339) (lf 138003608961118) (lf 6778806339) (lf 6778806339)) (node (lf 3277145) (lf 891803991053746214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597575) (lf 123154362794056) (lf 1597575) (lf 1597575)) (node (lf 1515657) (lf 819754093060210740) (lf 1515657) (lf 1515657)) (node (lf 129206509478091) (lf 15704342614) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 792708306576998408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828892453707908) (lf 8486276976612030644248) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686353) (lf 100061330079798) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 134699301863432) (lf 5839167571) (lf 5839167571)) (node (lf 991350) (lf 891789697402585100) (lf 991350) (lf 991350))) (node (node (lf 13745439023113) (lf 9150620972045170425880) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 7822338327135587500096) (lf 16711622837) (lf 16711622837)) (node (lf 136354006204568) (lf 1130494776941264932) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 8634112140179386712092) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8634085144969901506636) (lf 1613893) (lf 1613893)) (node (lf 55531914428452) (lf 1130525565549002822) (lf 55531914428452) (lf 55531914428452)) (node (lf 9060286475) (lf 999895880608383024) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 9463472261) (lf 1026937269984591883) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1080962874132201524) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584202832) (lf 8781505937789120135176) (lf 7584202832) (lf 7584202832))) (node (node (lf 1140957193) (lf 837753099346460696) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8855392018564662329398) (lf 12282388627) (lf 12282388627)) (node (lf 48384216432660) (lf 1130500272888872972) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105589) (lf 91264834125844) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 7527082315773431414812) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1026932871938015304) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331803290) (lf 138001058676774) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326247) (lf 101165405175834) (lf 3326247) (lf 3326247))) (node (node (lf 10773132750418740527108) (lf 8264961094718503436332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 7231754255613330292744) (lf 15504007367) (lf 15504007367)) (node (lf 774704900767711243) (lf 972886383511928902) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 131956697071716) (lf 5436465227) (lf 5436465227)) (node (lf 64877763379250) (lf 8781623031379431981064) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3422740499) (lf 8265060162915189489688) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 4353827965996922093590) (lf 138002265882644) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3293443) (lf 891820483057057812) (lf 3293443) (lf 3293443))) (node (node (lf 119859250954395) (lf 102265050841116) (lf 119859250954395) (lf 119859250954395)) (node (lf 105565935583414) (lf 136347495612488) (lf 105565935583414) (lf 105565935583414)) (node (lf 123160269373646) (lf 1130512369932877872) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211591) (lf 7969885242734605287460) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 8265096202707324796972) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974503) (lf 6051207670890045292552) (lf 1974503) (lf 1974503)) (node (lf 1080958476085461003) (lf 8781532989073698357310) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 286731) (lf 12482723851) (lf 1071975465952673872) (lf 286731)) (node (lf 1450151) (lf 123156845821996) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 1053965465221333078) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7969732104954111623176) (lf 16175177957) (lf 16175177957))) (node (node (lf 112709673787525) (lf 16643981323) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 1103478674856214536) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 7305658327697637818380) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 8486484142194890063896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 119859250413626) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769369) (lf 1130494776270176282) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 792716003158392854) (lf 3326223) (lf 3326223))) (node (node (lf 12953297041) (lf 8412697168098940895260) (lf 12953297041) (lf 12953297041)) (node (lf 5033746499) (lf 16643981384) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 1130514569895690302) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 999890383050244134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950718084) (lf 136348502523976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550774947) (lf 8633895980591412068404) (lf 12550774947) (lf 12550774947)) (node (lf 120410416439491) (lf 8634085152666482901082) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090855) (lf 882806691161735176) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385031) (lf 7527082313574408159256) (lf 385031) (lf 385031)) (node (lf 3691421747) (lf 1053942375476953142) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 16712130777) (lf 101165136265236) (lf 16712130777) (lf 16712130777))) (node (node (lf 48380189523988) (lf 128653061865496) (lf 48380189523988) (lf 48380189523988)) (node (lf 136902151184537) (lf 1008911876090413120) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909905947) (lf 1130512369127571492) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7969876227838769135638) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 128653330300956) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 8634103159368411021388) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130534361910591562) (lf 15906676901) (lf 15906676901)) (node (lf 702645106632753163) (lf 104465953325118) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 13221601413) (lf 119855827861590) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 918833285802065972) (lf 26391299260428) (lf 26391299260428)) (node (lf 42336164282380) (lf 9150639026026098540640) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192107185) (lf 7969876220142187741192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957257) (lf 918817891968155672) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1026920777310191670) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 134699570298892) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018097) (lf 96762392346644) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738740763) (lf 8633886960198017777692) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1117004865827602504) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))) (node (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 954875284410613892) (lf 1035944469373567060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 7969624018563054534664) (lf 15503777959) (lf 15503777959)) (node (lf 85770967367708) (lf 972888582535184458) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 79791760533807327459983364) (lf 1080987064931844192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 1080962874132316212) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 131956831289446) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 747674506507747340) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 954846689658306584) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 138004682096660) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 108857020432404) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1116978477548503068) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1026943867054456904) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1130525564072607792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7305703377987562766374) (lf 3342663) (lf 3342663))) (node (node (lf 56628540137507) (lf 116559775957036) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 7010438362724686807048) (lf 2040049) (lf 2040049)) (node (lf 98960878764043) (lf 8781541996272953114686) (lf 98960878764043) (lf 98960878764043))))) (node (node (node (node (lf 548899) (lf 1053947873035026443) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 9150620983040286703660) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 1035953265466703958) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 7453232278088559411208) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 8412417942723020161048) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 128654940913716) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 1103486371437723656) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 882806691430170636) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 8855446045267516456984) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 126456320278586) (lf 136902151184567) (lf 136902151184567)) (node (lf 103972048137830297449857048) (lf 1130511268944838682) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277077) (lf 909828289865531414) (lf 3277077) (lf 3277077))) (node (node (lf 15101075609) (lf 8634085118581622439964) (lf 15101075609) (lf 15101075609)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 134703328395332) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 999900284157935664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 112155958018059) (lf 2483101701) (lf 2483101701)) (node (lf 15772115119) (lf 8633913994989921583156) (lf 15772115119) (lf 15772115119)) (node (lf 981897982156300482) (lf 126458467762266) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407411994799) (lf 972878683709308936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187975) (lf 9150395792063801491480) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 8855355989767643299894) (lf 3959873587) (lf 3959873587)) (node (lf 981901281160872082) (lf 134699569807372) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141303956054201) (lf 909809593067159572) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877015) (lf 774704903586414620) (lf 14563877015) (lf 14563877015)) (node (lf 34638576115739) (lf 8412724209487914467392) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154083866) (lf 1103500666968145956) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 8412526040109193527340) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 8634112166567665778764) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365607) (lf 138004682096720) (lf 61029808365607) (lf 61029808365607)) (node (lf 918817895927611416) (lf 891820490707484740) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 73735) (lf 125351037157387) (lf 73735) (lf 73735)) (node (lf 15906218125) (lf 9150503893848021368884) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952497) (lf 7969885227341442498568) (lf 17248952497) (lf 17248952497))) (node (node (lf 11879456909) (lf 1026904284635660312) (lf 11879456909) (lf 11879456909)) (node (lf 3557064724) (lf 9150566945342316298294) (lf 3557064724) (lf 3557064724)) (node (lf 52232775720983) (lf 134701180551188) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952513) (lf 12348686356) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957988797898440714) (lf 7822239228152575868956) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96111964126363120197550110) (lf 1053958868151468104) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938719) (lf 1130522264866586662) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309887) (lf 891813892295540772) (lf 3309887) (lf 3309887))) (node (node (lf 12148121765) (lf 94563771940908) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839556) (lf 14227783764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941383) (lf 101164196724744) (lf 135805726941383) (lf 135805726941383)) (node (lf 864785690750451723) (lf 122058139484240) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 10268844169) (lf 1080989262411497483) (lf 10268844169) (lf 10268844169)) (node (lf 12819226791) (lf 8412697181293080428596) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 136355146301546) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 882782497342128140) (lf 2023635) (lf 2023635))) (node (node (lf 29138736029715) (lf 8486457120597125791768) (lf 29138736029715) (lf 29138736029715)) (node (lf 100617327796375) (lf 12482838586) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 972888576092618772) (lf 3326217) (lf 3326217))) (node (node (lf 1946320908) (lf 112160655638556) (lf 1946320908) (lf 1946320908)) (node (lf 106115691389105) (lf 1035953265466703944) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510280784) (lf 134703329247300) (lf 6510280784) (lf 6510280784)) (node (lf 3342667) (lf 909828290939273254) (lf 3342667) (lf 3342667))) (node (node (lf 10847144912193109417990) (lf 1080958476085805100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 126458065109076) (lf 44535120453701) (lf 44535120453701)) (node (lf 60480320979018) (lf 675614716265152520) (lf 60480320979018) (lf 60480320979018)) (node (lf 981883680853491723) (lf 8781623061066245931070) (lf 981883680853491723) (lf 981883680853491723))))) (node (node (node (node (lf 1335429) (lf 116557292929096) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 128654404042796) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918090) (lf 15301640278) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 7010555456314998652936) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774704907479523460) (lf 85772107743256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607917) (lf 8633913996089433210934) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901283135817486237712) (lf 1103490769484300296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 972878683977744396) (lf 16712130743) (lf 16712130743))) (node (node (lf 819738705199775878) (lf 8634103130781108699160) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 136351925076026) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930329) (lf 1130522264061280282) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211543) (lf 1071957876451164182) (lf 3211543) (lf 3211543))) (node (node (lf 123158188490904) (lf 8634103132980131954716) (lf 123158188490904) (lf 123158188490904)) (node (lf 15235342531) (lf 1117004865827684428) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 891809488611885104) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124076) (lf 954862082686779444) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173398212802) (lf 136354072559706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317645164718) (lf 7305766411889671651336) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 8486322012608304431128) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 8265096208204882935862) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1103472078054785036) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 891802890870751252) (lf 2056411) (lf 2056411))) (node (node (lf 12416393353) (lf 8855211860285916020764) (lf 12416393353) (lf 12416393353)) (node (lf 12819325107) (lf 128655746220096) (lf 12819325107) (lf 12819325107)) (node (lf 122610245001371) (lf 1130534359360454692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338083) (lf 98967589650476) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 9150639015030982262860) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008889888475185176) (lf 999906881764573252) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1122439) (lf 1106006) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 129756131049612) (lf 126459138850916) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 7969903241739952013320) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1116976278525247512) (lf 1204243) (lf 1204243)) (node (lf 134152768102564) (lf 8486529194683838267446) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641372183) (lf 16443179028) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 891817184522125332) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 9150404801462079504412) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 123151745466440) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913148743045081579550) (lf 138001058758704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227973) (lf 1071957877390688292) (lf 3227973) (lf 3227973))) (node (node (lf 15369412773) (lf 8633995055385167888428) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 8412724220483030745172) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128805) (lf 74772159561736) (lf 16175128805) (lf 16175128805)) (node (lf 981879282806915083) (lf 1071978769453793374) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 614411) (lf 15436144742) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 8634085131775761973300) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 137997836255240) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 972854491231715340) (lf 2056371) (lf 2056371))) (node (node (lf 46732801155093) (lf 981868287690981400) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 8412670162993851039802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1103489670912180246) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 828752501456273430) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 8855392004271011168284) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 15301640264) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668568) (lf 16443179088) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293521) (lf 1071957877524906022) (lf 3293521) (lf 3293521))) (node (node (lf 15503646887) (lf 8634058105779951190060) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 9150666041026793046100) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 828747002958528520) (lf 16040960235) (lf 16040960235)) (node (lf 12080021511) (lf 972885277557784644) (lf 12080021511) (lf 12080021511)))))) (node (node (node (node (node (lf 286725) (lf 1008906381149601846) (lf 8781623065464292442182) (lf 286725)) (node (lf 1368229) (lf 8634085127377715462188) (lf 1368229) (lf 1368229)) (node (lf 48933703852041) (lf 1117012562409111638) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726117) (lf 828752500516749320) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000834017446539126980612) (lf 1117024658043895920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 9150611980239078457396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523156041) (lf 1130493675550572552) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 7305586270103599759372) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 1116976278525362200) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 12482953274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1130525562327777302) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 747680006884605974) (lf 3244303) (lf 3244303))) (node (node (lf 10537345169) (lf 1053928081825906716) (lf 10537345169) (lf 10537345169)) (node (lf 1597507) (lf 15704342600) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 138004682702958) (lf 7181492323) (lf 7181492323)) (node (lf 3342681) (lf 7969885243834116915238) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 125351037042699) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 7822239241346715402292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 1117024657037197398) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666798638) (lf 7969786148149640167432) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 253969) (lf 8855211858086892765208) (lf 253969) (lf 253969)) (node (lf 132504104607889) (lf 981884780365283382) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 137997836746760) (lf 6107603027) (lf 6107603027)) (node (lf 8121139288) (lf 7969885229540465754124) (lf 8121139288) (lf 8121139288))) (node (node (lf 48929945346069) (lf 126454038577176) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614280857) (lf 112163071557696) (lf 136901614280857) (lf 136901614280857)) (node (lf 136354476007576) (lf 1103478676735262756) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162395) (lf 8781505945485701529622) (lf 3162395) (lf 3162395))) (node (node (lf 3422855203) (lf 126454307012636) (lf 3422855203) (lf 3422855203)) (node (lf 55530236715075) (lf 9150593979034708475980) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778552356) (lf 1130534361642156102) (lf 6778552356) (lf 6778552356)) (node (lf 112159246352395) (lf 882809992917844030) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 11074084997) (lf 1053958868151468043) (lf 11074084997) (lf 11074084997)) (node (lf 3221594148) (lf 1116991671688036404) (lf 3221594148) (lf 3221594148)) (node (lf 44535388872717) (lf 125359358771296) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584202800) (lf 7305793433487435923464) (lf 7584202800) (lf 7584202800))) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150539923744552026166) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 1130507969470382092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105581) (lf 101166881308692) (lf 2105581) (lf 2105581))) (node (node (lf 50029725442067) (lf 810733700605444124) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 1035940071326974024) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 1130507971215212582) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178801) (lf 972878684917268506) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 8412535047308448284716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 981901273039814740) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 7305541231908302716936) (lf 16040911047) (lf 16040911047)) (node (lf 810733698323546123) (lf 999907981276201030) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 40133852209157) (lf 14630469643) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449600047) (lf 1026919677798563892) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 136354743648356) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 675616911396077580) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 8412634115505134338072) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 126456051843126) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 16442327060) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 107757508788244) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403986) (lf 954848888547246108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565935583406) (lf 704584) (lf 105565935583406) (lf 105565935583406)) (node (lf 15034212558) (lf 1130514568956166192) (lf 15034212558) (lf 15034212558)) (node (lf 3227975) (lf 972867685371740196) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436549) (lf 8634031084182186917932) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 8486529211176512684116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040039) (lf 6124994647185017716744) (lf 2040039) (lf 2040039)) (node (lf 1116987274648551468) (lf 891817185193279550) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548875) (lf 954868683179196480) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 8634103141776224976940) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 1080987063388209238) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 828753600028393480) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293082253) (lf 702645109585575960) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 126455917625396) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 1130500272620437512) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7969741114352389636108) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 9150566928849641881624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614297269) (lf 123157785346106) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426767385) (lf 1130500273828397082) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 15100780689) (lf 8634058096983858167836) (lf 15100780689) (lf 15100780689)) (node (lf 6644392003) (lf 8486457149184428113996) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 138001460625470) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 891813893100847152) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 136347495497739) (lf 1089541) (lf 1089541)) (node (lf 15772000419) (lf 8855256909476329340980) (lf 15772000419) (lf 15772000419)) (node (lf 129206509461699) (lf 123159932829786) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 891813890416492552) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385055) (lf 810731501582188568) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 12214403126) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 855766396733407252) (lf 16712130745) (lf 16712130745))) (node (node (lf 48380189507592) (lf 9150666008041444212760) (lf 48380189507592) (lf 48380189507592)) (node (lf 16711622809) (lf 12885606464) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 1130514568150859812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7453376400973216923670) (lf 3293467) (lf 3293467))) (node (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 8855464088253328293964) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 134704670638160) (lf 15369543845) (lf 15369543845)) (node (lf 819738704125280280) (lf 972881985465417790) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 13221798021) (lf 119852807929867) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 8412634130898297126964) (lf 11879686309) (lf 11879686309)) (node (lf 43985633050636) (lf 128657893703776) (lf 43985633050636) (lf 43985633050636)) (node (lf 17248952559) (lf 8191237149027105013768) (lf 17248952559) (lf 17248952559))) (node (node (lf 5436219409) (lf 954846689523990552) (lf 5436219409) (lf 5436219409)) (node (lf 3557179428) (lf 1116992771199778870) (lf 3557179428) (lf 3557179428)) (node (lf 134154915848388) (lf 137998105182220) (lf 134154915848388) (lf 134154915848388)) (node (lf 17249018081) (lf 104465953177620) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738707987) (lf 8855247889082935050268) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 13690830920) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 1130514568285077542) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326257) (lf 7305658340891777351716) (lf 3326257) (lf 3326257))) (node (node (lf 15369281699) (lf 100067101294636) (lf 15369281699) (lf 15369281699)) (node (lf 1026932878448541828) (lf 1053958868151484500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 8190984947447971807240) (lf 131407143526599) (lf 131407143526599)) (node (lf 1053928081825431563) (lf 999910180299456586) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 9740205138888510980100) (lf 1117015861950873696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433767) (lf 1116991671688151092) (lf 1433767) (lf 1433767)) (node (lf 6375989323) (lf 136354877866086) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 792710503452540940) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 8043735262827291246616) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1130488178931875862) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 972886377069330452) (lf 3227913) (lf 3227913))) (node (node (lf 1946370068) (lf 10469572636) (lf 1946370068) (lf 1946370068)) (node (lf 4362584112) (lf 1053965465221333064) (lf 4362584112) (lf 4362584112)) (node (lf 53332622901328) (lf 1103512762401538096) (lf 53332622901328) (lf 53332622901328)) (node (lf 3162443) (lf 855785095410728998) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 981879282807259180) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457193447558) (lf 125358553464916) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549855972) (lf 7231799291609604079624) (lf 136355549855972) (lf 136355549855972)) (node (lf 918833285130780683) (lf 972881979022901310) (lf 918833285130780683) (lf 918833285130780683))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998269764829248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 126455380754476) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 1053967664244621398) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 747672310303211528) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 8486204919017992585240) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 9150666023434607001652) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 1130507969201946632) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 891813890684928012) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 9150593950447406153752) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 128655343566906) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930389) (lf 1130512368456482842) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293461) (lf 101165136740374) (lf 3293461) (lf 3293461))) (node (node (lf 15101075601) (lf 9150593952646429409308) (lf 15101075601) (lf 15101075601)) (node (lf 15235326147) (lf 116561923440716) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103500669115629636) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 1071957878195994672) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 1035940073541779532) (lf 4630585349) (lf 4630585349)) (node (lf 15772115107) (lf 102266661453876) (lf 15772115107) (lf 15772115107)) (node (lf 1053955576194228418) (lf 9150639022727563657306) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1080995317913796814) (lf 999900281473581064) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (node (lf 3691405331) (lf 9150503894947532996662) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 137998104690700) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 82468740972564) (lf 16711884985) (lf 16711884985))) (node (node (lf 101715094462601) (lf 8412490002516081475612) (lf 101715094462601) (lf 101715094462601)) (node (lf 4161232946) (lf 123158187999296) (lf 4161232946) (lf 4161232946)) (node (lf 51683154018330) (lf 1103503965503078436) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227941) (lf 7969903249436533407766) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 8633886968994110799916) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 9150621000632472748108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1130534363252768862) (lf 56631493189671) (lf 56631493189671)) (node (lf 954846689523597323) (lf 909834889216999492) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 188423) (lf 126450683002891) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 112162266251316) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8634112179761805312100) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837104) (lf 8191246156226359771144) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187977) (lf 1035911484024619032) (lf 1187977) (lf 1187977)) (node (lf 1098979476296319140) (lf 119858981978166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426915254343) (lf 137999849668628) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248821441) (lf 118759604551700) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 819740899860201500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 1080980466318344264) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105784551419033653416149022) (lf 1130525563401519142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 101166076264484) (lf 3350935) (lf 3350935))) (node (node (lf 11611185285) (lf 1053936877918814252) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 855758700151996424) (lf 135805726941351) (lf 135805726941351)) (node (lf 918828887084204043) (lf 130854232637520) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 684626317392527492) (lf 1117018060974129252) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 8634058110177997701172) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 136355548954736) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 891789696731086860) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465171) (lf 8634031073187070640152) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 7822338323837052616762) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1130500273559961622) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 118753162035220) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 8412670146501176623132) (lf 10537361549) (lf 10537361549)) (node (lf 12953575609) (lf 1053967664244621384) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 134703463465030) (lf 15101321433) (lf 15101321433)) (node (lf 3178833) (lf 101166210482214) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 1116987273641639980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8855491114249139077204) (lf 48933166964805) (lf 48933166964805)) (node (lf 7382851682) (lf 7969669054559328321544) (lf 7382851682) (lf 7382851682)) (node (lf 1026919677798285323) (lf 8781650082664010203198) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 1597573) (lf 9060401224) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 9150666019036560490540) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 15435874390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 7231916385199915925512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 918820095555379332) (lf 774702703623634968) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030833297) (lf 9150422830154240180278) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298487312) (lf 1130512367248523272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 999900281742016524) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065759912070) (lf 8855464059666025971736) (lf 100065759912070) (lf 100065759912070)) (node (lf 106115288703129) (lf 105558888218688) (lf 106115288703129) (lf 106115288703129)) (node (lf 136354476007636) (lf 1130525562596212762) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227927) (lf 7231979443291280621590) (lf 3227927) (lf 3227927))) (node (node (lf 123158188490896) (lf 8855464061865049227292) (lf 123158188490896) (lf 123158188490896)) (node (lf 14161633475) (lf 13690912844) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 134703462613062) (lf 55531981545509) (lf 55531981545509)) (node (lf 3219847) (lf 7969885249331675054128) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 116557292945492) (lf 2483200005) (lf 2483200005)) (node (lf 128655344107682) (lf 98961818452020) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 7453340364479616499720) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 9150404799263056248856) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 8412670160794827784246) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547396) (lf 1130493675819008012) (lf 48384216547396) (lf 48384216547396)) (node (lf 2056379) (lf 101166210138132) (lf 2056379) (lf 2056379))) (node (node (lf 14563877001) (lf 9150359765465805717532) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276699) (lf 131954281152576) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 1103478676869480486) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 855785094605422618) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 819749695013699628) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 128656551526476) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 6124949611188743929864) (lf 65427854647335) (lf 65427854647335)) (node (lf 1035911486239457304) (lf 1071964475802632260) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1237127) (lf 704523) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 8486457135990288580660) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 8855491123045232099428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 972852292208951304) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 10201137176) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8634103147273783115830) (lf 1499191) (lf 1499191)) (node (lf 65427317907479) (lf 16845832212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 104458973855764) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 100066027552796) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372719) (lf 125351037157448) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 1130507971886301232) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260741) (lf 7305766427282834440228) (lf 3260741) (lf 3260741))) (node (node (lf 15369281669) (lf 9150503889449974857772) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 8634085149367948017748) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 972852292208459784) (lf 16711999717) (lf 16711999717)) (node (lf 1008900880973791243) (lf 7305793463174249873470) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1155085) (lf 15435874315) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1103464381204840456) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 999876089398591500) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1008889885857857560) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8634031091878768312378) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 1130512368188047382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 7305649325995941199894) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 1117019159478976584) (lf 12953526449) (lf 12953526449)) (node (lf 1859683) (lf 16845832272) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7305766428382346068006) (lf 3342673) (lf 3342673))) (node (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 131955623329876) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 7231817306008113594376) (lf 15906726091) (lf 15906726091)) (node (lf 12080701492) (lf 999906875724660804) (lf 12080701492) (lf 12080701492)))))) (node (node (node (node (node (lf 548869) (lf 1080963975187660854) (lf 999910174259544138) (lf 548869)) (node (lf 12416589991) (lf 8855446056262632734764) (lf 12416589991) (lf 12416589991)) (node (lf 396360752573235268) (lf 14630469718) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 15906726093) (lf 7305649318299359805448) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017453136398098442) (lf 16107044875) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 91882494649641645491191824) (lf 125356405981236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 1103473177297993736) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 675616915288408076) (lf 2007269) (lf 2007269))) (node (node (lf 47830836387863) (lf 10201251864) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 8412697184591615311930) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 1130534358420930582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))) (node (node (lf 12953297049) (lf 1116978477548617756) (lf 12953297049) (lf 12953297049)) (node (lf 4765294659) (lf 1117024657037197384) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1130511271360757822) (lf 6913024035) (lf 6913024035)) (node (lf 3244383) (lf 8191246172719034187814) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597587) (lf 128651921014856) (lf 1597587) (lf 1597587)) (node (lf 12550791341) (lf 8264961099116549947444) (lf 12550791341) (lf 12550791341)) (node (lf 129206375243971) (lf 16107044950) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143398363182) (lf 8781442887394336833544) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 253963) (lf 94568200896536) (lf 253963) (lf 253963)) (node (lf 8855301943827497320592) (lf 1008906378532159542) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 1103500665089097736) (lf 6107619411) (lf 6107619411)) (node (lf 991320) (lf 972854491232206860) (lf 991320) (lf 991320))) (node (node (lf 48929945346057) (lf 8855491081263790243864) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 8412670166292385923136) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867454554264) (lf 1103489671851704356) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 8855491083462813499420) (lf 6644097059) (lf 6644097059)) (node (lf 55530505150531) (lf 123158993305676) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789637) (lf 138002265931850) (lf 15369789637) (lf 15369789637)) (node (lf 9060401163) (lf 891817192172601406) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 13221568645) (lf 1080980467862077524) (lf 13221568645) (lf 13221568645)) (node (lf 3221594124) (lf 12080185396) (lf 3221594124) (lf 3221594124)) (node (lf 43985633099844) (lf 8634112177562782056544) (lf 43985633099844) (lf 43985633099844)) (node (lf 7583957040) (lf 7453367386077380771848) (lf 7583957040) (lf 7583957040))) (node (node (lf 5435957261) (lf 7527136356769936703512) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1130512367516958732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007277) (lf 882802288551657492) (lf 2007277) (lf 2007277))) (node (node (lf 50031738724379) (lf 8412526031313100505116) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1053954470104891464) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1103489671985922086) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569))) (node (node (lf 10773348927598900822020) (lf 8633895976193365557292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 1008922871206690900) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015)) (node (lf 918820090991050763) (lf 1071965575314260038) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 40133852274697) (lf 1026943867054456843) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450159) (lf 1035926877187522612) (lf 1450159) (lf 1450159)) (node (lf 6376005711) (lf 8855491124144743727206) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 693631310173995020) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 8855355973274968883224) (lf 10403111059) (lf 10403111059)) (node (lf 531458844581576726) (lf 9150639002936354357302) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287348821) (lf 16844980244) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 972885277557686292) (lf 3350935) (lf 3350935))) (node (node (lf 119859250946194) (lf 1053928081825792028) (lf 119859250946194) (lf 119859250946194)) (node (lf 105565935550638) (lf 1117012562409111624) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967062734) (lf 134701986218032) (lf 14967062734) (lf 14967062734)) (node (lf 3260743) (lf 999889283538616356) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113556504708) (lf 8855392013067104190508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 8634103163766457532500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 6493929528659879837704) (lf 1974501) (lf 1974501)) (node (lf 11543085067) (lf 7969885257028256448574) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 286739) (lf 105562176667712) (lf 286739) (lf 286739)) (node (lf 1515687) (lf 9150611975841031946284) (lf 1515687) (lf 1515687)) (node (lf 50032947060803) (lf 1117015860944044118) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 7231871349203642138632) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479126669) (lf 7822122132363240767512) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 8855491096656953032756) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 134702523547656) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 828759097855049740) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 119856968712216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 9150611983537613340730) (lf 12953526455) (lf 12953526455)) (node (lf 103971162662587912732344344) (lf 138001058578458) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195157) (lf 882806692101259286) (lf 3195157) (lf 3195157))) (node (node (lf 15101075613) (lf 119857237147676) (lf 15101075613) (lf 15101075613)) (node (lf 13356277955) (lf 8634031101774372962380) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1130525565012131902) (lf 15369789603) (lf 15369789603)) (node (lf 3162479) (lf 101166881570864) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 1105992) (lf 872488965) (lf 872488965)) (node (lf 15772115117) (lf 100067638165556) (lf 15772115117) (lf 15772115117)) (node (lf 129207314800843) (lf 8634103167064992415834) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 909828288926007304) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647215) (lf 8412526029114077249560) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 7822338321638029361206) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 17249018073) (lf 882787994900283412) (lf 17249018073) (lf 17249018073))) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405433594008) (lf 8634058116775067467840) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 50033349713947) (lf 134701180911652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 891795194960723990) (lf 3326235) (lf 3326235))) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 9150611993433217990732) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 138003205521488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 864774700399067160) (lf 999903583229689918) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 882795696314450053) (lf 123154362794070) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879686285) (lf 8633995059783214399540) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871749) (lf 9150666047623862812768) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194289) (lf 7453376393276635529224) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940489) (lf 83568655663128) (lf 9731940489) (lf 9731940489)) (node (lf 3557179412) (lf 12214517814) (lf 3557179412) (lf 3557179412)) (node (lf 48934106587207) (lf 1130525561656688652) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018049) (lf 107764488110100) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 9150395794262824747036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 116554004594760) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690001999) (lf 134701315129382) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244351) (lf 855785095276511268) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1080980466318360660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 675614712372822024) (lf 131407143526567) (lf 131407143526567)) (node (lf 10470088732) (lf 1071967774337515594) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 9740205143287027277830) (lf 15033171979) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1564847) (lf 12080300084) (lf 1564847) (lf 1564847)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 101164465160204) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 8265096191712208519192) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 864793387868880954) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1103472078725873686) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 999907975236206612) (lf 3260681) (lf 3260681))) (node (node (lf 1946370060) (lf 7822338307344378200092) (lf 1946370060) (lf 1946370060)) (node (lf 532542) (lf 1117015860944044104) (lf 532542) (lf 532542)) (node (lf 6510329944) (lf 1130534360165761072) (lf 6510329944) (lf 6510329944)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211))) (node (node (lf 10846928735012479320070) (lf 1026915279752052780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457663250566) (lf 8634112170965712289876) (lf 126457663250566) (lf 126457663250566)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227)) (node (lf 954862082686615563) (lf 1071961172301447230) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 1106053) (lf 12885426187) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 8855491092258906521644) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 1080989262411497558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855504637150434525356) (lf 7969741112153366380552) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 8633778871607937433624) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 62127843385361) (lf 1103489669972656136) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 909828289194442764) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 123155503644696) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 9150666026733141884986) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493337) (lf 1130514567479771162) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326229) (lf 972878684648833046) (lf 3326229) (lf 3326229))) (node (node (lf 105563586494608) (lf 123155772080156) (lf 105563586494608) (lf 105563586494608)) (node (lf 13624729795) (lf 981896874993303628) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 1130525565414785092) (lf 15772442819) (lf 15772442819)) (node (lf 3342703) (lf 7305766433879904206896) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 1053954470104891403) (lf 1409392645) (lf 1409392645)) (node (lf 102266259734690) (lf 105565196386356) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053962173398221003) (lf 128657491050586) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080995317913796782) (lf 1071957875511640072) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695889) (lf 7527091320773662916632) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 1130485979237498892) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812229816) (lf 891797393312530452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307280507017) (lf 8486276978811053899804) (lf 119307280507017) (lf 119307280507017)) (node (lf 34088820293658) (lf 125357211287616) (lf 34088820293658) (lf 34088820293658)) (node (lf 50033282596890) (lf 1130525563267301412) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309861) (lf 972859988790345750) (lf 3309861) (lf 3309861))) (node (node (lf 1859747) (lf 8855247897879028072492) (lf 1859747) (lf 1859747)) (node (lf 97926681079912863791333380) (lf 126457528238156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780423) (lf 630578715964833800) (lf 65428391780423) (lf 65428391780423)) (node (lf 83571944112152) (lf 107764488208452) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 319495) (lf 131950455947350) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 954862082821095476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129756131049668) (lf 8855473108646722584676) (lf 129756131049668) (lf 129756131049668)) (node (lf 974947) (lf 8781541966586139164680) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 1053925882802536472) (lf 11879456905) (lf 11879456905)) (node (lf 134152768102578) (lf 8855446061760190873654) (lf 134152768102578) (lf 134152768102578)) (node (lf 48934106488855) (lf 134701985955860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1157561459784024256) (lf 122058139484180) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 102814874558611) (lf 8412535038512355262492) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 1117009263874179144) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 1103512761730449446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 972878685588357156) (lf 3178821) (lf 3178821))) (node (node (lf 15369347237) (lf 1116987273641525292) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 8634058127770183745620) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 882780298318872584) (lf 135805189808295) (lf 135805189808295)) (node (lf 954857684640038923) (lf 999917876880851032) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 909804095509004300) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 9150539907251877609496) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 112162668904506) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 138001058545686) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 122052099571732) (lf 3195149) (lf 3195149))) (node (node (lf 10537353356) (lf 8486457122796149047324) (lf 10537353356) (lf 10537353356)) (node (lf 141300197744825) (lf 1080989262411497544) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 138001998348358) (lf 17248821471) (lf 17248821471)) (node (lf 3211601) (lf 972878685722574886) (lf 3211601) (lf 3211601))) (node (node (lf 12282290339) (lf 11543429164) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 9150639019429028773972) (lf 40136939708425) (lf 40136939708425)) (node (lf 7382851658) (lf 8191029983444245594120) (lf 7382851658) (lf 7382851658)) (node (lf 1053941275965161483) (lf 891820483728162884) (lf 1053941275965161483) (lf 1053941275965161483))))) (node (node (node (node (lf 1204359) (lf 5771952139) (lf 1204359) (lf 1204359)) (node (lf 1515697) (lf 131952938975276) (lf 1515697) (lf 1515697)) (node (lf 113813212455107) (lf 1080992560946430038) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897071) (lf 7305703361494888349704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891648401540) (lf 774702704563159064) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460881) (lf 864791188845625398) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298454544) (lf 1103492968507588616) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 8191210129628363997196) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 9150611964845915668504) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184565) (lf 1008911876090298432) (lf 136902151184565) (lf 136902151184565)) (node (lf 123159866671256) (lf 1130534358689366042) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079))) (node (node (lf 123158188458128) (lf 9150611967044938924060) (lf 123158188458128) (lf 123158188458128)) (node (lf 15235375299) (lf 9150566957436944203852) (lf 15235375299) (lf 15235375299)) (node (lf 6778798148) (lf 138001997496390) (lf 6778798148) (lf 6778798148)) (node (lf 83571943604235) (lf 8191246178216592326704) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 4630683653) (lf 116554004594699) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124066) (lf 1035926877187407924) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535388921925) (lf 8634103170363527299168) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 855758701360300040) (lf 1974385) (lf 1974385))) (node (node (lf 113261375783046) (lf 100065759117336) (lf 113261375783046) (lf 113261375783046)) (node (lf 12550856883) (lf 8486457137089800208438) (lf 12550856883) (lf 12550856883)) (node (lf 48384216547348) (lf 1103473177566429196) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105595) (lf 882796790993436692) (lf 2105595) (lf 2105595))) (node (node (lf 14564139161) (lf 94568469331996) (lf 14564139161) (lf 14564139161)) (node (lf 12819325083) (lf 136352327729216) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967331868874) (lf 1130500274633703462) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260711) (lf 882806692369694746) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 819749695953223724) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 9150666036628746534988) (lf 125908377182403) (lf 125908377182403)) (node (lf 531485236082262086) (lf 6493884492663606050824) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 1080947482513244184) (lf 909835988728627270) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8634031088580233429044) (lf 7449485359) (lf 7449485359)) (node (lf 129756131000460) (lf 9150639028225121796196) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 999873890375827464) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 8855464076158700388406) (lf 34638307680295) (lf 34638307680295)) (node (lf 4353854988144777773126) (lf 138001460477972) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3227907) (lf 972881979022753812) (lf 3227907) (lf 3227907))) (node (node (lf 102265051635858) (lf 8855274910680699322396) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015911309487) (lf 128649974693960) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269373646) (lf 1103489672657010736) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342661) (lf 882795692287361060) (lf 3342661) (lf 3342661))) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 8855446078252865290324) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892581) (lf 999873890375335944) (lf 1892581) (lf 1892581)) (node (lf 1026915279751708683) (lf 882809985938522174) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 42334217805837) (lf 1080992560946429963) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 123157382692916) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 1130485978969063432) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 1071933684510261260) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1026904284635775000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 9150539925943575281722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1130514567211335702) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326221) (lf 738672807629848598) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 17248559289) (lf 15435874376) (lf 17248559289) (lf 17248559289)) (node (lf 6913040483) (lf 134704671424600) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 882796791798988838) (lf 3178841) (lf 3178841))) (node (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 136353669906516) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 7305604282303086018568) (lf 16040943819) (lf 16040943819)) (node (lf 12080021515) (lf 972886377069412422) (lf 12080021515) (lf 12080021515)))))))
set_option maxRecDepth 524288 in
private def p36040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc8b782fd062a442406080c9032e440c6405109a2de0b7402b825d0d7245841a591090e821ce43c5879b0e121d14142863f22e6220c05851738d72118431c8d1f08d23462884c0570d721af4884516180ae1ae435e9172a21344240f74a9b9a16344433d866f0d721af4676830505c245bc54d515da2d645848ae8d0ca2e70a0c3a4823f0f32068439e81eea2c3458435c86bd22db440484b516b8cce45ac8b086b90d7a286c14a8364a2d740ec33d866f22da34448b8829522de087c8b551718d72286a8b7c6b922de0d1c59d516f8d722ba28b6c21f21561ae48b68295143545b635c8b3b0cf619bc17f903b0d7235c41a38ae88ccf199c81d420184020bf28b2c63f0c6d449e35c86bd047a009484b46678cce0d1419c82b3224e42ac8b2512784821afc36086b90d7a08ec13382711a1a449c68f516b84160bf28b4c21f1a1d459e10a8382a2cb19ec33786b915d20bfc10783048ccf199c33d86b9066e0acc1568ae915260c2416b51638062337a8b0c26921a91c3e387879d0dd5457e2528662a06340c4640515d84f243528adc5c50c79454635c9150a2b312042b15157871600528aac6bd05d60da28a9c0cf1331454631e85e30c710a1e35c86370c7a18fc2308286a29f04ec1ba914d81aa065a8a5c2ad0599438613786bd0d7208ec11f8241034243828a4c36b0511451e3cc873ca28b048c08551438192031463c46ed8f321bb28a0c6bb0d7232848328c9ca25f015c897513f80aa02c48788112a27b1aec26d85671aa944ee06680b0a2730e4422f5137817a10ea89ac6bd226709bc1b25131862a0d8a897c03100d144b66a685bb1b3544ae3ce86f6a14f429c14251298d761ae46858d170b76419468a5127a24a195463851258c823462891c61b186d43be877873ca24311f487e511f875a169288ec0b10106446e380879b0de94466062824305092666021809a926f24dc4a481bf1331445e35e8b12a20701748818761808605da36dc02f0dca01b40f886e900261b6c3b083e2a1d711bc2398d9a8dcf1dac05886e70e151b9639c87410db61b94374876921d5445638280b08dc302c438087050db61b84374876521d743ac03651138f321d92888c2510475443e02e82eb0239443602b80591a95442e0f89109834208fa883c0cb1ad144161c584db07cd435686a90e70d7a1ae433d866f04de08ec128836506d208fc187801b004203441808225220704bc03a5101804a08fa87fcd6520ca358a87ec6bb0acd43ee8328da2a1ab435485b50f980d2000c0854287850e02c287bc081050643d637b879d0e8d43b687680b0a1e71e6438e50f18e3a43be3cc8704a1db1c1c82c810a850f1c24143874b8dca1d2a875c00707c543a606680c91949439e13990e48e331e6c38c50a380d202c485186e88e571e4c39550e58d7a1ae40d7823ea1c709bc8608d84a1c3096c02b86bd016242a4382836b0dc20d8c39e82dd03dd42ee85d8738a1bf05e408550dd82ea430a86dc79b0e7143663ce8726a1ab1b0435e86b904ae09bc86a50d784ae43560d4823ea1a710f435d86b920ca11446d28d991b660e1c1f990cd1b6a434623c8566a19f1e6c3b050cd88ca01640be80b10e021c1436d86e10eea1d9424c854b07c1432e3ce8702a1931af4863c269218b0de41b250c38d7a1aec0b150c18d7a0dd41b2471f8e3e1e4c39f50bf821601a485ec71921771e6c37450b98f3a1c3a85bc6bd0d7242b285ac0bd0acd42ce3728740a16316042f950af8e8202c43728708a1571af435d90aaa15b09bc11d50ab81ce059a854c283214f02c4852c74521471e6c38050a18d761ae406682830e8a1b6c38080b108c6119484e509f8d761ae4238846d213b36948328daaa13702d41b4509989ca1a82831c1db20c5425e35e86bb02cd425623e8566a1271a34351509189ea27da0d9c1b103661a0a847c68d0d41422634590888d4b13c4352508d894612fa845c69307ba137a844c2b705ad421e279856ea10b0d94841c0bd0ac9420634d86850d9e0c4c35b507f835a00aa83ec68505720c9416b507b86421a2415c82d6854b1af41a182c504710a4e1528293017d41e632486c889c31a5c279810909c141de1378236a0eb09b411c50738c220f0422b50718c0e10a422b506f89d241b625184bca0d70d0c834c1a920cf09bc11c5033872e40ca832c477072e10ea831c68b06360b52830c7390f361d1282fc0b70abd417605b8198a0b701841f450598f261c7a82bc3eb20ab170c2e48682a0a70ae416a5051817600aa0d6c1ab035a1a0a827c06108ee0fa2826c4790875412e35a813f0a4d412606a812f032d411e24080bea08b118c24e504381aa04bc0cc504181aa40fe02d813d00e940f6059819ca0771ae435e8b14a073036415350378ec21e6c3ba503584d618ea819c477086540c6650852d195940be0cb8199205b1b54364502b80c20e3c1f550298d22142c3525027882214c2812c2710475408e0d78236a04319e4335901f8c2a1b2280ec4110a6d406e34784f90d493036077816097bf406c5ef84eb1819406e27884fd179d406634886a4a02f12ac256802aa02b1a9432d82cca02709f4323501185660d1c19a4b2b835e09b40ff4b1f8a96129c2984b1d963a13c427a8b1e963b2c742838b2aa01f403c55185071591403e27884f5154d403624784931749) (ReplayFast.packedGroup 6 0x463c6cb46e1a1c63642043d179029a1aec35c8087017a10ec01482590d7a099c11e86e10192441a370c1490cde1ae435d814d20ca19dc2ec843b072210dc84f817d00f2014c05887010f361ba43708d978d7e1b0435c86bd08be195404c8d97028e2c54589861b1631365e35c8d968dc3014c6d286e11b31021e2959179010d14ae06480c3019635a48c78ccc810f05241a291ab0cde1ae435d814d20ca19dc2ec909f02fa01e402986bf0d821af405887010f361bd4295823b047e09040148439087a021c0a38b151626186c58c8655231e16e481bc02f0109021e21e824100a602c4380879b0dea19bc33b85d90d7e1b0435c80870b72463c04c86551b2f26bc4d5861b134916e66668cc1198e0fec2d9c5bb09b914ae03c86bb0d721af411d823f048200a40d484391a7610f48698033010a33420d3c0b10e0a1e6439e90af03e6069c1718662829b0524296852b029a427c03c817d1b4e032c029825901621c243c587951b561afc36086bd04de45e41338d8b1a9a19546b286411632189c19983eb8b7216cc331414d8a5a369c06581491b56427c0be8079029a014c35c86bd22f208fc6a680210052068413190af0b620fac896414d8a5a369c06580bb029214b46d5909f02fa01e402986b90d7a45e411f8d4d004a06840d482631a5a02c401987010e0a1e6c3cc86e90e7a01a40f7812105ba045c1b491c305c2362a0a4c6bb0d7205340a4906508f610dc21d8da3087a0e141c88d97006a0fdc6d8807900a6032c232903704b209dc6c7817b237940de23280cb0d7218e431e863f0b62126c81b91d4829309c40a49150a377118c029838b2375475602991bb87f60f8a0a4c14d1b5236c423f8da307160fec8dd81491b1d473e1b98d82a39b43246b541498d7a0d946d880cb00f2014c35c9179047e35540d081a91a6e00cc03686e90f361b6400a814923a946ee0a6847f1b460fec23180cb00f205ec8dac0530d721af48bc823f1aaa06a413091bb1a6d330e06480c3198545563ba849aa19b0fdc26e414d84e245440a690cd0a5a11fc23d8d9b22aa46d28abc12102314336296817d00f2474435c86bd1b4e119c8bc823f239206848e7414d8296053486691cd04ee455c6c751cda2ae363c8608d82a19b473403c86bb0d72476423d8437087610f41c291db04b209dc6c690cd237d476e8ec847b22a147668e6852d1b1609dc8608d78a39b1ae435e91cd23af008405c823ea3ab36c423180790d721af411d90e1052a35aa8abc0790d721af48bc827123a208fc6aa8da9034206a41308d37006636c402986b90196118c85780b10b621c0c31e879d08fe1b748ab8da2a2ab362c13b9154a3a7034405f5155a2aa35e28e6c52d029601e435c86bd239a45e4138823f0342473c8e8c6bd0d7209c411f80290d7611ec21d51cf80a61ae46cd8da71a9a11fc065846704c218f42d890aea39b052c238852d00f21aec36086b9239211ec21b843b0722117c06891cb84e202fa8e4c0530d721af46d3917904e2032c8e450cd81960fec86651c9847e0fec6a681a904c234b48ddc0b1006646ea8e3cdb509b6341a8e2c4db180d1c2e38580b0a38734142968cfea3831e6436f509d8d761ae484e51bf8d761ae46c48d8f20ca14b46c551bd816246ee380879b0dd201b28dcc43d093146de091810ca36b1aec35e8b0b160a14b426d8cfe8dc300d41fb806c8ab71bb43bc44dd80a61b8226cc0e10a5a17c40aa855b0666137426c8662a36741946d450eba1d636942358daaa3631c0405850a5a14a0a228d7c5c51ac546b614c823aa35746ac13182651a8946ae6ac82611b2143ee87d8da8a15f42bc0f8506183e6418414451a9843e360a8b9d1730e81466635d86bd23320d1c58551a78d762cc28d0c05323414696376874887d30e3c1f4406f80a601ba8d1c5690ac146860198068a33f461469d519d80a6428a8cdc03119a943e62e3863ca17f014c87c878b0e8207bc0078005217d43e602986f10e4243e284fc475213d43be87781f2a3331aec56a51978f261d428cacd5d05c233d2865c0150162432c36e5185835246128c9c05d0231462e0bd807923151d6e3cc875aa3231d543b5518f8d721af4127823aa31b09ac3278638a3170d4c0a787530f161cb28c4d11b0161461e38180b0a30b1ae435e824d0479460e02980c3010201ac8c0c6ed0df145fe253854b0a6545f61348364a2f7099c11f51798d721af48b851778efa45d63aa86fea2e71e2c37e5171835e09b411f46e38f161b8a8b5c4a50a0a12fa8b0c7090161457668890ab19f12a6e8558d0e8e8f0ab416746678cce45ac8ae8747153543962f1863c95e335c41118c948e8f2bc46ae86bb0d721af40b3816321ba00940b48cc519be01dc062803701021bdc3ce8747047e096413882851b2219046c64af1a1561afc360916121ca45c4578838321ba086412b50e58cf619bc87251618cf619bc8b790e5860a07e48724a9ba2ba344454d916122df0dac8b7903aa2c31afc8b5915d1a222a6c578838306364582578c6b90d7a2bc254dca9b22ba19ec33781f905fa0c248b0d03b0d722a4c884c2ad06712a6e8728a9b1a15440e187838295e345bc5784a9ba2d6457435f81e915360e0c18783270d722ba48ae8d110d721af4170888119da440408b4a9ba076457454d8d0b22d6343468886670cf6)) (q (ReplayFast.packedGroup 6 0x186c8d68c389a5705ec23080bd00f21ae435e847b08fe366c6a5826101621c04381879b0f3a1bd43b78cc787be105c00382e30476331c120808487bf11041718cc68293021c35d86770cde0f540a490b50bb20f7c6a290610dc10f7e0a490b523560fec232807900a61aec35c817b01621c143cc87651a5603641ef843b0046441e13380be87bf1c143cc87650e061e743b7866f07aa19dc2ec8465010e01e41ef91d5219a44b42dd8417198311041718cc087bf1aec1ef8c329a570f541f083e5070a0e2c0a5912d1b5505261ea80870d7619dc33781491a8a34ac37090f18bb241862dd8c329a5702f4232808700f21ae423d8d8b071632f429591ba997b1d8c3ce876f0b73105c22082df85c633120a4c3fb08ca0f5403c805302f605248d5848301621c04382879b0f321ba43ba8765197a0b7c2dc812100d6001c01891d519d616ec66a45b981761aec35c81190ed6009c2b485b885bf01e40bd80bd0d721af48e391b5047e136c0d082df19e532f638287990eca1c0c3ce87270e021e6c3ba86e902f602dc1fd8465010e01e402986bb0d720f841c28007002210e40358151087a04840b4849915ef15a40cc414982f602f405d846500f2014c35c86bd02922bdc05882611aaa136c268823f19e6354c012813302311dae05b80bb0cf619bc08e819f06fa0bf20a4c47b02f602f41fd846500f2014c35c86bd029202c413091c907160b8c11d83e1198209043b5844122ea40da0a4c0530e0a1e643b2814907c12bde23d80bd08ca1ae438287990eca05248ea852b8b62193c31b414982f601e41c591c8810f05242958086834f02c4878810c828b014c35c86bd04ee0d941b486390c7a0dac16e863f0b6217148d790611a95021e04386bb028a159a0a6c0b10e021c143cd87990dd21d9469583e082971aec35c843a828b0524043847d028a362486a80bd0d7a0524043847d029a05160a481451b1a435405e86bd029205146c6836506e635f20a2d179010e12040a281490dc211e423e8461017a19dc33786b90d7a176411d824115ee052c88b85bb034e34fa57bcaf700f2014c65e8d650c82429a57bc25f04c634fa0a2d1790292021c24086e108f211f433b866f0bb205148838af705c605248648cc495ef1b0403e844108b62bda883d12d222d2bde35e8af6828b021c23080790296051c885910705c6052404384810dc211e423081451981442e0a4808709021b8423c84611a9a05161318144a20f00bc22080830dee1e743bb83eaa1f311f46cf41498292438e06180cb019235a4666c2e31999434e2008498a16b1ae48c642758d7209d2199c17b00f20cca6c8c0531a57001c036427584ea43e2691c4811b650fae35d83fb234612620a4c08702921aec8684149810e1374871917921a6021c35d814907d642546cd43eb810e05ec03c8d230a5e0faa691c6bb212a352a1f5c26500a602c435d90b50d761ae435e823b047e09040d081a9212a1c143cc873d0e021e6c398826500a634ac01981c303e207bc15583ea8293099403c817b00a602c438287990e7a1c043cd86e90d721af41ea8cbd1a9a44b40f881f30342001416e82e1047e01a467f80b9029132f603c805301621aec1c58cbd216a1c0c3ce86dd00f2014c35c86bd047e06840d48d230066005406f8cd4997b014c35d86b90d7a16ec2b380bd047e0684857414580f2014c05880870d721af4133918505c608ec11f8241034205148908d9b0e061e7436e87010f361bd403c80531a56331c0198d90828b01e402980b10e061e7436e87010f361bd465e803305be3534660838b02890b7e02982de997b1c0c3ce86dd0e021e6c37a807900a634b465e838b005e05160a28080a1a7021c26e90d321c7448487550d3a2f20d148d5817b00f2014c35d80b10e021e6c37490d3212a3692869d0d307f636ca869c0530d761ae435e806d005e00cc2b38cd11a7602f488850cd8e0a1e6439e87010f361ba48bc8d59068a46ac02986b90d7a467c13381a3234208fc0f781210042009416e82e1022e341a85bc2e1217d40ee81d8d9b08c6367a81dc46b08ca369a3a8c25d04c234fa39cc6b904e2456a2f8c0530d721af46a582712215137635d84810acd0cce07082e1227d0b7e2dd90ae834f1afc36086bd0c82195458c414982420472043c149010e36d435c86bb034e41946d1847300f245e46aa82630b760ccc16f8d8f02f61372199c087066513762f886b90d76419426e8da28be31ae435d90651b460fec6d841a7810e069c199c0c9235235aa171c267231d069e0438da9034e363c04390d50d7a09a48e7836485bf014c35c86bd22f209bc85b8d55047e0da41b2824104c6068416e836b03de1ce43cd8745050647320d3d179010e35540a48db508de01e40bd805304ca02c438387930ea214bc0d3835720760b8c16f85f10cc5069e03c817b04ca0ccc1f581a69b2f1a5c3314d91a06e02042078145828a00522dcd1b9087114ae06480cb1b1a43246b4414d9b120d941b98d76810f45e40a480870dc2053484f817d00f21aec35c852b017a09641378267087646fc6a28d5d072216ec06490cd1b0d14ae0a480870dc2053435e852b0b7246ac12f826306ca34fc1b98d428b731aec35c86bd047e00a421c843d0476090433790650cee176484f817d00f2014c05887010f361bd481b85b908a2) (q (ReplayFast.packedGroup 6 0x14c230847b090211fc6c58d8f1b120e2c43143dfa16a0f7c04386bb0a56105468c8cc121564714681452b88fe09ac3b74415a2f211ec135872704d61aec35c86bd0e12021c24086e108c2438c13586b91a16098429584d887bf438c13580870d761af41ef8d111b1a059c00f8d2b010e457466f812322c6199c029846108f6120423f8d8b1b1e10546c44ccd82ce007c6954cbd824601a21efd17907bd105620a886387f6136c03583e10e73433c37446e7810e1aec35c86bd0e1234421efd0b50dce09ac043847b090211fc39c876f0e4e1b8413083de8dcf030c0658ccc87bf01ec230826b010e014c05887050f321d943738d1919820f7c85591051a051dbe04386bb0d721af43848d148e73021c35d86b90d7a1c246854727810e1aec35c86bd1a2e1c2688081668dcf021c333841109b91b860bf81831a0a42ac68e44dd80f60fec02986b909b202c42d887010c6e1e6c31f915489b3014c03d86e72375021e871808687d346648d3408787d2021a0a2c31505f9021e04381450d761ae46d9847308de367c8328da687d3021c0a4c46123a21ce481d4087829243548bc81451b1a05146a8814509ba01e402984d923560fa40a480870d761afc36086b90caa36cc31391231a61189e05887010f361d1435c86bd0b6642bc16e81a1233208f412082828be308f412090a689bb05ec6c644d987d2051435c86bd1aa236341308271047e08ec0bd81a10482189a1f4c145029235a20a2c14508ca11a423184d909ba427213ac6bb0d7243fa0a2c14921aa45e438486bb197a051413a81490d7e1b0432a808707d2432437043e9828a09d40a486bf0d82195404386bb213e05148d5807900a602c4380879b0dd2021c6aa81490d7e1b0432a82750be20184384909d1ab21c9c036840107d23662393c07900a602c4381879d0ede1c9c043802d000e000c002802f082e05443138cd1087a05a412080a28e1345e413a81490d7e1b040a286551aaa021c2f8847d0e621ae40a28275235602f403c80530d7a1c24370864121e11c26043814502921afc3608655017a1ae435e823f04760684120862721923562313c07900a602c438287990e7a021c85481ef05ba46622f8d0c91b4909d60a486bf0d82051432a8d55010e1aec35c8d5d1ac635bc8328d650be243f46b5827502f601e4029826501621c243c587950e0e1e4c3c487030f3a1dbc380879b0dd2021c2ab8627092612446c845f1829245e469f826502f6021c03c80530d761ae435e80bd047e06848578275986e186c61c41459aaa1af42f8827706d2051413a82e910c505160a490cd21c2051412d87391a95438603c848108fe352c6d1817d21c117c68bc8d5521de1aec87c8cbd1aaa43bc87c85f10e7236222f8c07900a63554877825d01621c143cc873d21f21ae413887390c7a16c42f850f980f2014c35c86bd017a120423f87311a96362413080b10e0a1e6439e85f10b6218dc31f90f1a14e090411d50ef829243366b1847f0e7143263208d30a13f190461c4daf9ad6136c67a4d5587f64442698c6bb1871339e2d89164998f16142fa4cc1890236c265ec5670e61218e23f8d768e6305ec0be8d8e829345e486481488b6743bc05841498292363404386bb0b6611842b384610d761ae4398909f1b6a11cc23791b310c51cc623090b48b6716cc0a490fd010e1aec33b866f08fa120469190f921e235422d9c1491aa205ec03c80530b6642d48d580b11aaa021c35d86770cde17644319061219916ce0bd814900f2014c35c86bd017a16cc8d580b10e021e6c37a86e90e6233348c2823f047600bc69881a1048246840e1808101ee339a2d9c0bd017605ec0a4807900a619ec337847b08fe369c6d88d511b3e0e2c13080b10e0a1e643b283df220a0f8c68183fd1b5e04cc10f82fd02390f7e35c852a829305241ef846121f90f7e1ef8d4502921aec2b3808700f211f424084791b121b846c585bb071632f48dd43eb8f3a1dba1efc3df08c211942348463216a42721efc1490d76159c0bd814900f2014c23e848108f246ac05887010f361dd41ef8d4b1a9a33041f543df80f205ec02980b10e061e743b787010f361bd423c847d017a021c35c86bd07be0fec6638d9a87bf01e40bd805301621c0c3ce876f0e021e6c374848108fa11e404385b31b360f7c6c8cd91082d16ce03c817b00a602c42d990cc89b31aec35c846708c643ea0a4c4d90292021c85a88631aab01841338d2b81b202fa431c6bb0cee19bc35c8da50bb230cc61b88630c3630e41338d2a9aa7014c05887010f361ba40368005215d34ae35c86bd04761dae14e80be8b7303640cc44d98292021c03c80530d761ae405e846109b2363c6c4817d20ca11fc6c591ab01621c04381879b0f3a1bd43b785b9000e1ae435e82e3047633141208441010913662308149010e01e402986bb0d7205ec69591ab01621c0c383879d0f261dbc3c4910b20ca444426c86bb0d821dac2ab848d17420b8c22d476b9b52105c1718441199d13660a48053010e34ac230807902f646ac058910b0e061e7439387070f261e2435c86bb20ca136438287990e7a02ec1c2801307da16c40f844d982f6118403c86bb0d7235546a68d59186e155c2b4856b09b2354c67981330ed5444635d808716d1442e05e80870d7619dc33786b90d7a36942ec8c371866) (ReplayFast.packedGroup 6 0x2f4691823b048242820f8c05703e1189e36086b90d7a435c11d4149810e052426ccca1044635e20a4c6c104ea1ae413886bd047608fc0d4825701a200843a8817b00f2052405f848108fe443438486270446136437046278d7a09c435c823b0482021c644903121d2189c67390a68e13021c3848c8c90ab04ec6bc476f81aa1cf602d80748e4f1c1c05847098e1235aa389c46322751c2629682230dc319ec33786bf05fa0e0c1f442e3810e1aec6448c7f20620b8456a4275a2d2021c295807904ea1af435c826704760904171918502f608840438ca1010e32c42378c8900ae1b82373c4a7204d17c6251866285bf19bc33b85d9010e1aec6448cb1193a40c483042758d7a1ae4133823f05c6021c33d866f0d82116c85a848108fe09d468e8d151a22345c6408d0b1a3232e43738441060a33b417084db156109d685a847f09021b04171845b0d7a1ae4133823f010e1aec13a8c951b16363416f8d8f1b121b9c220852d19f2136c5cb427580f217c435c82670d7a08ec120823f05c64614886827520761c2437387131a9a33fc6cd8da7199236a413082e101c2136c063913e8e2709d4337867b060a443403c82e30d7a1ae4133823f034208ec12091850e260384393852d052a0fa2393cdb11b4634dc667838b0072110406380850e3b00548e086f88e271b0422d86bb2386340c65b844117411c2604386e119411b9e01280210cf619bc10e82fd023d1b860438c89194a321463c82610072110406386dba31202122f8c5f11a2209d437045f184ea1cc2147c28f017d0a4614880be8a57088464a44d98a5a360a1efc7930e2509d624090b4810f09d4873808721aa09d2043c275010e19ec33786bd04d20d941b4837315360c0213ac0870d761ae435e82751a22059c01383df1b1610ec05e86e687bf09d41ef91791a890f7e03d808704ea45746888cdf0246430c0b483df09b2458c89786eb0f3a1bdc6c690dd198a11040414275a2f209d220ac3fb050f190424d42758d760a1c043827521a21b8213ac3df0ea21ae435d828720ca102c043841504ea34546a580c921561c2220ac3df050e1ae435d86bd082a13760b380270e4e10ea20ac75123a2102c04380531a3e3434685912908e6032420a814b0722344c1fb8d530dca002c0f84415810e347c239840b2252218c6854287a2f2105414383df010e1aec8d584dd215614ac0bf86e1212a33f2295c3df050e10548d584dd09b242ac3b7828723560f7c20a84dd215619ec33783050a5611bc2318db28a57449c03d86bb0d7a059c06d84d92156014c05887010e0a1e6c3cc86e90e3a330429585f1233633cc65e8cd48be301ec02980b10e0a1e6439e87010f361d1437a8241010e199c14290a90c36466485781f3082200140d182e1010a33c41288cb68a57014c67a8cd90db634fa26ec0871a3e343468b8d151a1601ec23784dd22421b8226ec0c9010e199c02986b90d7a02c438087050f361e6437487450e7a137467682e10b6607bc30d81a10be1137606480870d721af426e8025047a0904892828489bb0184043805309ba46840348d09005a00d40d4802b071e344a26ec06122ad10568bc828707be330c20a872709b910561ef828719861aec35e8167004a33342b3828723560f7c66190ab09b21aec35e8167004a036c66683d521d6014c42a80b10e0a1e6438e8415050e0f7c8d58cc32156215435d86bd02ce036c26c83d521d6338489382410a55215633783d50cee176403d8dab19fe36a489684db10a914ae1ea866f0cee1764029852b215216ec88b83470b6533866b2919519ea36bc03d913e999b1ae435e80bd047d330e1ea866f0cee176404386bf0d82347c6868d0b0b76195468c864118d5218e02986b90d7a02f411f81a103e21b941fd88628e1333f43848ce08edf353467f8ce30e130b8409190be89bb021c35d85670dc1136686e8cc2882b33cc66a913d236d0a1e143827122a10a1e1ef86bb0d721af405e8709010e120437090e308fe118405b80bd00a61ae46868d171a32347468a825d00f6137426c83fb071602c421e843f088216c438087051a2632e431b879b0f32012c04f863f0eea1d94120849f07c20a1c2b4856b09b60dac68d8ced033e04e468743df87be099c37343dfa2f20f7c20a8ccd010e1ae435e8d1500c2099c11d8297017d0f7e20a86bb0ace19bc1ef867707aa17648d58415010e014c35d86b90dc21dbc205843b004e0e141c890971a26347c89483f708e60f8c43e87650f321c1487180b08edf10546758ccd0edd14ae35d86bd02ce036c85580870dc2341c8e38d5905c244fc061852a99d70f7c04386e1235610546758ccd84ce3332675c0cb07aa43ac0438d1f1a16345c2dd84d8999b1aec35e8ccc8edf021c68c4415810e105405e876e90c702f4043876f8d761ae435e87091a3110561058087082a1dbc37083df2356218a3b7c0bd22421dba431c0bd0d761ae435e870910c533060298d0719d61b6c6ac48638196118405e808700a61aec35c86bd1a2a419468b918505c608ec03d8d091972090405880330882446c042441587be1054393c6bd017a1ae48b646db85c24512295d0dd19a1105610580871a3e09941fd80cb08c2342c2dd808700a60b8c36d8cb887bf021c35d86bd04d6438c1ef8d111b1a059c00f8d2b010e457466f812322c6)))) (q (q (ReplayFast.packedGroup 6 0x1b2269dc38707c134de31680be8eab1d543a14d31a32634b6013905a9a4732841e74d1d8902336268dc2f905e21a0a68cc47d07e1344e13b90469a2311f41f74d0f871e343623e905a9a1305240a84ce799ce03fa683c445010534161e583cf0c22116a681c131023933fe156833499fb02d41b24cf98262443a67ac2550d9133ce1c7905a99e300a41e64ced8d6a148a675c10d19cf1c643864ce389b6044a670c78f22a9337e25d810099b309dc31d4cd58f061892668c177032d333e198814e999b06b40f34cc58dda01b2648c0c9080a3242661c0d10242010c39e4cc1870e0f8a65ec6070d9132e601280e905ae079a65bc277017d32c61a2836e995b16b41e74ca98dda01a2652c38f079d32861ca83930d053276024825508aa027a64cc17d0f1d325603490bd18f1324632084690935323613b836699130aac1664c8584b63206062803904863202181c48f088d0bee17d86750605320603b90f68db701dc36d4c7f80ae42ba2d9c0570b6531ee0309056882b033420a46e580b21b923cec0cb21a50cce13083328f3701dc8c147998d7a41aa3cbc46523a91e5603b903680db014c036406980a601a2035c05300d5053e03c814e83df015c0f7408580ee0212044c0770111054603c815082ab01e40aa43e380b20f8a040c0770101106603d841887c301641f043e780b20f9a1f2c05907c907d602b81f483e7015c0f9411380aa044a086c0550219043e02a810e82230154088410b80aa042a20bc07b082d106e03d841a810701dc04147938922111a20ec07b0839054e03c8152802b1e6400a47818f321e0239ac7990e691c463cc87108f1f1e6c8d846d98f361b623c6c79b0f1d1db63cd876c8eab1d543cb478b8eaa1e323c2c7550f091df63aa877c8ebf1d543af47838f161e5239bc78b0e6d1d663c987828dbb1e7436e47338f3a1d6236fc79d0e65005636f80148dbb1b7400a46d98db2005263cc0e100aa437a16cc68b05b107fe02f81fe86871af41a144c98d1213222a0c6bb0a81150e35d85428a8b1aec2a2453f8d7614fa08fc05d023d16be34385ae899b1a2426644c78d12131a265c6890995180635c860085af1a2c16b42db8d160b6a16ac68b05a91ade34286b68a8f1aec2a343ed80c20fb21f7c06107dd2e5e0439140967b1a2c8294b2b872e413a578c04720812a6e02f8b2a9333021c6544863810e3292430c087193921560438c988f13021c6464773810e32223b2c08718fd1d4e0438c808ea3021c64a47458c221b223a0c58d0741046e02e811a8e4b0324897411d80ba047208bc05d025e045a389c61508ad1c2630a902e8e0f15e436447058aea0662381c57503350fc603083f08e031ad429246f78aea1592371d05d0ac91b8605b85648ccf1e2c3a942df9ee60b84789427582fe42fa104c7550ee505263cd872480eb0b7c6bc807505be35c203ad17900ea050c33d866f21560b7c17f86670d7e08241c190dd0d82052422d827485bf082403a90ab010e0b7c6508d8b1aca33fc10682170ea201546a68d2d05c2068c0f787410f161bf486e90c3199205a42abc077018a090c01c808085bf088c16f452f802a1b8c3a042df810e325403d90c302d243748558087191a31fc8a18c7918f6097402a817f006e0b7c04086f70f3a1c0c3898ca485bf09048934209810e0b7c1038209192114ae01383d085bf01d485580870cf619bc182852b21ba050c33390ab05be088426c42df86fa087416f43e98d721af48bd427584ea0fa20a4c14919ed13660438c9085bf0fa404386c11912328463f82e10822116c55b427588222ada0a4c2e11a850466156866280eb45e403a40b180520f4203ac0751a1e021c1118c8080eb01d40438af080eb01e413a808702f61d440a48119194235346b28dab1b4e015c23480cd0c8202c4380879b0e8a0b7c42a80d500b601d216fd1491ac904660a482750d7e1b0435d81190caa15243a8817b00f219ec33782df09b211bc297855705fa1b84382916f1a8635f42088057019a190438987010f361dd4822849b0ad215bc2b183f908fa35da382cb3d0c8235f22abc2750292046416f80870aae322402d80d5027601d60cb876100e9155e03c817b04ea1d440a481190d7e1b0432a82df09b214bc111805708de021c33d866f21d2329405886410e0a1e643b2855701a21c1c1828c7f05c22baa383c087194a015c2379121026232740cf838b0b760f8c2ba83f91951155e0438ca50d8231e422d8441178114be5cb8d5a89b332dc6c242df8d7e1d440bd807906d60e0c16f846f172e088c0438c8921d2329402b80b10c824292171c52f0cc50b7e1b586bb010e32c46b78d591b66035410b8463019a321454d8cd1048226640c788630ac5046604384d905be052413a808702321c241718cad0446360a171c46f0ea205ec33d866f0a5a1b841f483050262088c03c808705c603440cb819f02d215a463d855701be1e340a887550e5d0b8e35d88610c4e450c05a80b1033e1c1c2b487930f12155a08cc75102f601e4043867b0cde32c46ac8db500b6015c29686e107d204ec10b82dd060a34ec82481a302d207bc3a0878b0e5a054406d811885bf1afc13a83830292088c16f830f05c604c4030811c996f021c1118cb0990b34ec062824315352e5e043822319192a6e6ac80572151218e02b86b90d7a) (ReplayFast.packedGroup 6 0x2cc090819e8e73004c00287389e4f10047935167a2ce0b6a6ebc0611bae0fec2008ee29baf018402d8dd907e6375a926c4e50add1ec63d886b524be02ec2b2882f249a016c1fd8e34900f124c403527187f610047d94db19b62020a937c023002e16a41e7526d8c261b22935c0fb09851ec6935925f0f62496e92e925980c2016c73083fb20051ec692d80b30f62494492c525ba4d60cb492d41eda3421ba40f6878ea4d7497c931832d24ba49ac6fb8405105d49ae40e83f9249936a61c38da8a4d3018402f805b07f210147085261a4c2139c27d881ca4c3208c274884ea4bf497c1969260a4cf46941424c8d80c2017479b8fff05c216ec7f68c8d2015498693092658166067a6e8cde7024a3742931d26324ca213c284881ca4cb13cc27b8822a4c71eec3d884ef0f6d4986194925e9bef018402e805b1cc237dc26b8e54a4bf3f4c92ec0bb0ac9496605d805d24b2496c09385651e31496e05d85651fad496605d805b0aca38d292bc1f50e3e044a92ac6050869494e0918f14a4a30ca40cf524f9c6a3c640918ed6a49b01847e2524b802e0084308861503cd4926080870f8e1e01a23dec7bd0f620f743db52478c260784880d10105a9491612d8e26a487096c63f46e58dca07c2920c2bf068548fe09b9192a47b0e1c1fa83e0a477068c91cc26303e148de24c8cc5998a1de291ac043019e1cf2919c01d004600a480b84c6a46311fc1f8522f816e04cc0cf522d816e02d431e522b88a248a61c88432a44f03641bc819d032e15d40a0522581be05ac0a852238a5a0552910c18304ca0d5a90fc05503024582457c0eb023d224e457921f112603ec4ba521f81ee03f447848af915e251c07c8a5aa43b01fc0b9521b8d7a1b2290cc69b062e1ada90bc3af242b16042cf430b86164222909c3ad0b3d48462d0920f8cae1a8a25cc65d0972168a906c42908b9482e2bf859ea4131b14211845aa40f0af416c52058c3616142f9452b803214aa901c1d305b5480636785190d6d35ae6b5806ca3ff15242b851fd8a9647da8fdc0f923bd1a5634a85850cc547e62478642a3ef042478c51f5892215b28f9c4e70add47c6347904ea3df0ec42cf51ed8c161b228f5c411163d47a607d82cea3cf1a4435151e38556478a8f2c2ab059d478e07b82ce881f06fc8a5440d881a103c86551e189fa425a8efc4a309da12fa8eec0fd059d476e20885f8a3b3129427f80fb097d47560dc914a866f0acc19b51cf8b0216828e6c68b0d910cde0a38336a39300bc03591810f29471e76a8f4502d63a6a85ed0bd02154716025809ea387195c32e84dea38306d40db8682a37f015c0d186d888db01ec236878ea37309840c19114a36f068c0e151b581a6093c04f51b3889e1b228d8cfb908023f428d7ced308023b3a8d6c47f07dd46ae133824d235306a411b51a786fa0dd47cb51a3808a1cf28cfc3af0b49466e2528532a33316042d14d23809a348a8cac27d06d9463e73d81271cc946360688e78a30b00bc8c1c44101053cae20284011e5545ee0bc80e1029d456e01c915aa2eb32a437c516fa302020266fc03f19bd45b613780bea2d303240345165880612ec035870f0201458e36e86ea834f01540d3515d8d3a1a0a8adc4410486021487a8284a2af1904144515581ce047a88bc477222d454619f826f06c1452619f9076a28b1a6c18686b6a28701fc2265035890240d28a0c4a309ce12fa89ec57f0b4144ee19182d6a273074c16a512f863a0b5a896c6cf0d910c9619282d6a25309bc1b351258952131a891c6030d914486240863aa2371b3c19586b6a22f0e5c1f8511189461302887c6bb0d91443636586c8a21701dc1e9c1bf04910f261e4801d07a544162498646a20319fc2d750ff8952132287ec3a3089543ee25484caa1f301dc82b50f783c20b62878c2b905b143be04c845ea1d70c7416d50e78132438e0ad8176a1c30f0426550df89fa1a8286bc1db05b5434e36a857aa19b1b4436450c9878216ba85dc4eb097d42d62c58600a15f10a429f50ab82b61502852c07900f63bca850c6610671427e3998776a13b1b4c3645097897e196632c86a0a12b0e8c2cf506b8b1e1634015476b895214fa146c28d0ed541860c680bea0af09f4123505381fa05c2827c4eb0d41411e34786a0a0771a243645037835208e27d4c07b00ee3ea2818c07b1e253f3e14a83829f5312442244f3580f201dc0b74f138b0217e2779c4a50a6d3ace137833f06d1389e02b8769222642cc88a800b03e1386e03d846f0f1d36d6025809c9b6710dc89c843a9b6344ac3b1473987c61ce40364dab9b56386c1328e269b5f16443004dab84be09747214da9806a0fdc1f1873900d5369e021809c9b4b039c08b4da381ce057a6cfc61508b9366e32782a69b3303b415c815e9b2305fc170810a9b1f16b41e64d8d818e00ec22280849b17057c0b180ef0a7d36261bc819e9aa3354482445d38a52157a2e6c5cd0ba61a0a6c1c5290acd35e62cc86828c97192c1534d719ae2048c0948f349ae33acc0938ef29adf0e6c1cc86829ad742ec0f842df85be3ea26b4c3810d91359600c91929ac7068c8d090bb03dd357615b82d49ab711a42328fcf1f7e17141f84d59805e1004222806b1aab46040414d5385ba046a6a8c29522a5353602e80be9a9715fc2d14d45818600bc0344d3f8c1a)) (q (ReplayFast.packedGroup 6 0x394424b8e5309a60ffc72a8e450aee192a676c03702d6040241cc7110e51192e030805b1936218405d85fb8d9216d6922926e892f016c0308e5101c6000c02e8def01ba017c7088e2d1936218405d8023002e13946768109020e15e42ba8e5508ce1ad436485fb0c2a184c3078609079a10d47228e4f0b6a10fc10f85ed1072387c2d8849704b616ca2fdc46700be018402d8e11017202cc70785fb04b609841318e1f234e192c72b45fb9c2a018402d80b900a20084393872b232e08dc11c83310bfa17ec7278e57244648846ff8e1d867e38ea70ac0b900c2016c010807b1c9e17f411c4e0f817202cc030805b002e031c0668dc51c3e027c306837d054d33b670784e500b601840718e2d19da14549344e0f80b6018409f8e2c9b1f1834866486d8cfa132a071c05b00c238b4071805d1bde21b409f8e5290db134c27784f50f6221b2071c05b00c202cc9318e5324a21492001c0e30006363a6e1cdc907e6370a6f6ce1d07e6388a6ebc06100b63e147164dcf80ba016c6f683f31be5363e02d8dd71bb51efe70783f31c2907ae866928c800707ac200800300c23baa3d4c6e900d11e2e12180848b6b1a9c3d441eb8006038c0308ee28007038c03083fb252e07ac03383fb07ee16d423880e300be01747948f7f0302136c3d38219043e000a0f5c3fb01c6018494b85b501c60fdc0f5805f1d7e087c9598ec68b7b136c3db41eb80ba3aba0e3c2dd0b65000e7af8f990346000c1ec924281c716f495a86b50b6a071c272805d01c60fec75a84db025b1a9c42c40e38b7a4ad402d812d038d000e12d80c900a2000c88a80652226038c1f3800f03d644fa096c5b500ba373c26d84e5027e04b43db41c7a56a4a942de84e50b6a02cc030805b0046005c4308eeb0d6a071c2b48493091a04fc0cf837f25264a1a0e3c06100b6376476486b500ba3ac40c084670196017c76080510046005c3c592b9222a1c2c3768735228e1df40e383cd087a127431f85ed0b6208640f881a31d75071e2cd85ad1d7600cc0d191a1038e07bc09082cb05ba0b8419783751db51e2e294806100b6376476486b500ba3ac40c0846701962184952854900a204fc75b91150e16451c3c585550a46149426285790a7e46cc030805d1d62017c7608023002e1efc6c781091d763ba60d181ee9d6f02cc030801700ee01ec03c8e751dd23adc0ba845101393b2602f80611d82096c10f8ec8a57302ec030807700f639d49158ee8a56f374c76883fb1da54ad676985b5256a016c02e83fb256237a22acc7230f16156295ac0611da14ace23880510302136c3d380038192096c3c781a70dd2000c03452b189b6216a860c0bb0172008c0a590c100e916f603085bd25623bb42028eeaa5630ff41fd8ef48b7b018402d85bd1bb14aae03092ab1f3b4ac41fe8f4d87f63f42442c1bf05a5211e1d18406901b203428085e910292036406827d108d2056442827d10293a2e064806100be3d347458033048645d43ca4f9b9f3610147ce52b19f864abe2028fc0a55b018402e8f31080a3cba955c06100b638b471983f91c614aa630786c8a54f451c0f8480f90ae203c13e87d8a54b008c00b86890d0e0f3a951c4e5208d4a8610f8e1ea4d3411c3e04f859c560fcc7184f839ca63bde7fc84011ffd3bbe32d82ce909f018402f8f8524d23e0a402cf63080a3d822dac5b5100a018402d8dd91dd63b442028eed0d6a3bbc4369047109d3bbe402806100b63764775840500c23bbc2ba8eec9bbb411c3db47bf80c2016c6ec84051dda375c011801707960f3428b87b3091e179c3df48059bba16d477b83fd07f602cc02f805d1d6a3b4c7618ef52542067c1ba830f1dba0b8440252a1864e4a0a77bcddd07fa0fec77b85751de9491687f8566a44f008c00b8ddf8bbe0f3a6eec05b1bbe489c92287b124c614946ee524580b615d42de522780b6374c09f85bd9bba0fe46ed45b58ad2489a072d24507cd038e12d8051230e490c36e85bd0b6a038c0728662a16f098485b529f843e3e82646c1f105ba323294ec6d324354a3684e9282a44f489c3d8928d0ad94a0e05992828fcb1a9c3f2529b805e428a94cc5070d4d4a5e7e0925b87ee3eda656c023002e32b2913c0612502496c768925b00c24a0402d8e2d080a3f0c9388fc500ba3c4402f8f71090e123424a84930f62048c01880dd252e1ba437586f10e3244ac85c874b1b223e9c94c8e952536489c0b48101096a147294dc05d00c23c4402f8f710166014400b8f8d04b60a14120809f013611447df807b0f1e05e40ba8f40a533016c0308e2d00620084041879502d609048a48f40a52f016c0308e2d00620174788812300d14a568ba8082a4b7497494a813f080a496a94ad25d080a4a043d8806100ba14947988eed02461a9c3e052938d0e1b24308860b10714a462d486c8a50f1b241e6860d250d4a3e2148600a51b141c2778858a4bb4a0402d806124ba3952945c53b0ac54a2630a90eea50f1a9c44252858346490a940c3fb07f21ec405d805b0aca4a02941c13f033d4a067308e35027e149293bc0bb004649da93fc38b082d49f625284bc906b20c41ee8834a4f706fc2d252798046005c30685a9079949de306860308691e9602d807700f61e946e084511c5d49d63d381a68c9f098c12d8e370c9e3862939d2711c59201e4038804a4bf) (q (ReplayFast.packedGroup 6 0x35ec24286510ca61b22242d2ab00c2019c1fd929701c6030c74c800300ba3c5406e805f1eea35ec018805b09b202e405982151eaa068c24284551ad20a9c04c8707207912160598023002e0f3404f81eb0b36090438a87370389038e001803100d21ba438c86eb00ce0fec001805f00ba038c9558f151eea03746c88fab090e12142ba82e51fa51216001806707f6017478a80dd254a42e489580310046007c00b864b07960f340f584b50b523a640808ced02d21212325c01f087a113c2288e99010605a40b58485a07a3d0c1bd8484890f000c03383fb00ba3c5406e805f1eea1bac85c86e90062008c00b8fc900f60e2c8df8f55195a16b425a83cd0202040c0b482cb090e492c22d42e58302136c08640e380ce0fec92d406780c2038c03382e524e23f02242d21b02bd0b96001805d00c2019c78880e3024600c47e080cb0f52019c071800300ba0184788812301ba0b947e080cb090a15d47e2818108ce192c2bc8d7500b621843788f8d06f220f436446f180c2017c7b8805b00a2008413c825b0e591216071806700c2000c02e8f1102463f0406580dd00be3dc402d8051004212147e2818108ce192c3788f8d04b61c94374872d8f1e01dc03c8e951e82089412891488de3019c071800300ba0184788812301ba00c41728fc1019612147e2818108ce192c0598379033a05a437884b524911bc60118017079e17a428e464b80ba0184788805f1ee2014417d8fa704c20b843d090ec890b0b9405d86f685cb038c0308f9d00cf038c030821f00ce3e6c03387a7254a000c071803100c2016c4308023002e0324956812301ba1214427825b0e4a1ba437586f121b642e436f874b043220140d18d6303e20b942d881eb08aa192c1e7859b038a1b241bf86b10bce203435088148c9707ac0598017096a0f04080816901360904141828506d618fc0cb832d0bd907ae0598023002e02741e5816903d5122687f83ca890b4ab409180c90062018442787250dd21bac38c912b0dbe086440284851d46101475244858346008c00b8485048610f40e2859b079912160308021010602140b5878b0482383c8a48f3880cf1e9c952800301c6087c018806100b6218402e813f0d6a0864242812300ce3cbc7848efd0f5e3c7c3258e85108e12240ba80df1df1192e02e806100be048c781813f006202cc02880770486192c0b480f70e0a46dc799873508ce46e2325c2430346096c64087ad06d61be439a9147236e07bc16582dd065d122602e806100be3c0c12d805b10c24a94797813f0166014400b884702ea192c77c872d0e5601e40bd874b0e4e122423182851e5a0904228809e908f02cc00b81970332027422a902c8c970174030805f1e06096c02d8861017602e4028802102d205d477c807902f605440a78529066248ac11b8f2d0482094c23190a906d6192a3d7c05d00c2017c781805b10c2086477e81a304b61ad409f92a50166008c00b83750f5e065c16e816903de1cec89587ad1d0a192c2d487c188aa0f323d6c243010112160718003043e01843d382190d6a04fc272803100ba211c06580690dd21c6424287ad1e1203746c891a71f2e4a0c3d7857505ba3e7c3d9c1810215121603082190d6a087c018805f00ba3c0c7b580dd00ba018402f8f03019604fc3cf805100d21ba438c87c11efa09740bf878f090a118c3d98e8b08a23e023e0c05d00c2017c781813f06ea1ebc94182dd0aea042c0c08f868f5b032c3e0825b0e4a1ba438c90db043240643d64e0f80c2017477e8f5d01ba36423d7c0b906ea0d84878832e8f5b018402e87ad1ac607bc1878efd001e1ebc6c8836e908f1e9c27288469bbb139435347a781c6018400187a70d6a04fc70781230f8213946ee4e1584320b62708c27d06e1383e030805d1e4e3cba435c3af09d23fe241ec0b90166008c00b9279054e185430983cc8f4f3bdc20284031fed192e3839282892f05fc85b41eb896a0402071c06100b6000c71680e303d5121e059801704a2026a0f5c06100b6125c729805d1bde03743d38e512506016c030805d1bde0dd471d817f00be38441be8e1f04b60b8432580cd03d644fc19980771bfe05d46e241eb80b6018464d8861090e118c2448e4f10d649dc0f547a780b6018402e8def01ba125c729864b031e15d47288e550f4e4a8402d806100ba37bc0c0846700be384405c825b019a44fc16e82e106ce38ea325c13f00be018402d8e1100ba37bc0598705032e39541be83750302387c71d8e5104b6033417084670f4e44fa24bc05b00c2125c25a84bb0a023914325926f00b6018464d88610d920dfc81e86cd10b1192e24b806100b601746f781250f6e0624930449780b6018402e8def024a007c24b864b1b8a20f46ff8ceb82ea058241ec05b00c201746f78125092e192c6e284e501ba326c43080bb0166005c0bc810d0e364364707809d013618543e5883d109613340a3922b1c9e488c3648ceb1ca9383e02d806100ba37bc09280dd02f2043438d90b921b2192c6e280bb02d204040a8803f007a3914703922b1c9e14b472a80b3193a016c0308c9b10c202ec3648ceb8aee157a325c05b00c201746f780dd0c9637fc0bc8ceb19d9192e01b805b00c201746f780dd00be384400f816102ce05a4080870d0e32364470e449789ca43fc41e40e380b6018402e8def01c6) (ReplayFast.packedGroup 6 0x8646dc8de304861f92096c05d00a2016c3b2806701ca4a94383400380ce014407280e3000600c41fd86b500ba017c78292a50046005c10c85791dfe068c10f8f0b0192096c09692790b520f342f6843d08aa16c474381f122e61e2a096c05d00b61d9436440e580ba373c1fb83fb1e5101460338051090e03941fb83fb025a15d40f58ffc825b014403380e50006048c096864e83d7000c072812300ce04b42de40e5890e04b402880e300ce1c0435a90c10176016c01185230d12132c254857503d60fcc2328e4d0302136c38e870701ca181c1c5843b1c8d1c7642583f3017602cc02d8023002e20c42198e47088214b46e18dfd04ff05d404e41eb8aea02ec02d8023003e397c724818108e2136c1c3884b01ca20c42198e590a5a110c7008ceb1b8503960f5805b0e0e183410f86110c2a215c6f685ed0fb216c413f80e48c9f193c29244878e6a038c0288487025a019c00182190f42048c913871d02461e7c01880dd00be15d439b83d709b63e2c7b391bf0dd21c9410f8fa28f43014424383a309ca102239ac73500a2139424383a30006048c2044735825a1ef4033471d89ca15cc3dd464f8b7a1ec2243c12d00a2038c380848700ce0fec02880e30af215d43278465254a017c02d86b504321c7493c8455089e16a410f85ed1b7a37346dd8dbf1b8e16c40c081a3019a096c03d8c7e8e3b4304364464f80a215e40118017079a038c86092a52521192e39d81ee890f019c2438023002e192c1e685e70bbe20d4247885707ba21e2325c07d01720084327845a890f192c24380230176052c02880e3254a1c5636486f186fe4a0a325c0bb0046005c22792550799121e02880230176052c95285792366008c05d814b254a121a2fdc53b02c116d6342851c890b0b748a841eb80be016c3df412d80a204fc071405180ce01441fd83fd0006038c94f805f1f12048c06e80c90e4a096c374871921b608646c88f651fda358c0d1837519190146028806709ae216a028c48501c6019c001805b1cba0fcc2328e4b0de217ec38a812d01ba016c028810b21da1c6c03b807b000242e46e58e5b08a207aa096c05b00ce39741f98e4b0c9602ec0c092590b6a04b22fdc05b00ce3974071800301ba121423285fb00be385c05c82dd05c20d9c720464b81c6019c378800301ba121402d8e5d08ca17ec05d80b9016601440ce81690c961c7472087150f420b741b083310e6a1c9c0d3872b09b637dc8bd855f02b6380a39ac05b0e6a39723d0c0e300ce016c72e800301ba121423285fb0e2a02cc0ce864b0de20144876873583024972378c05f00b6385c12d86f08e2b016c38a471d80b602cc2fd819d0c96017c70b805104c20b840bf90ed0e2b0334378c21f1c49192e03b80791b9605d470145fb80be016c70b805106fa0dd47128e4104b60334170817f21da1e7c18887a0890b016c03384851c960fcc72e448580b60484653805f1c2e266407180b31cba12140cf837f06ea390417086c900be017493792790992201c339868106091216071805b194e266405d848506fe17ec2bd448580ce016c00180e302423974232805f1c2e02cc0288023002e065c0b4812d0d8a087c93792790b52389426483cd04b60334810843d08aa203c6e5810700ee00dc88e412d80ce016c65389990d9215dc9588e6081c7000c02d80e3025a121409181251c651216096806700ba016c6f483fd1e2d04b600180e300b6019c02e812d1bd20fec929412d8006038c090806700b6048c6eb812d09b638d42ba87b10a4904b602d80e30006048c64784d900be38c4096848524be15e4364883d0449121e00b92910799121602f805b01c6000c0918e0d1c6204b470281a3090e008c00b86f10c960f342d484848de3016c0718003024638c4096818f05b61f2c07b87f08c97038c0018123087a1e9406e812100ce02cc02d8051033205a42428455089e370471780c701060e2c38e448581c6000c02d8123191e1364242412d81c61394656864b24be1454096464b802e008c2d683cd01720084325864f8c2a181c11c464b80b6038c0018123191e13648168485a13a017c02d80e30006048c7068c8f09b20174364837b0909121e02f805b01c6000c0918e0d191e048426c80b300ba00dc01f803d1b8238ac7028c9d0d9238c42bc819f06f61b4c242c2fb1c520b8440340e380ce000c02e805b01c637a406e8e3108ca121c0c084db0de238642428735087a1c5402d80e3000601746f480dd255638c4033846507e638ac243818109b61bc470c864b0e3642e4895805f1c1a323c26c80b9016601443d3926f195a38140d186dd071638bc2288d691b82031c04281a70482193c15347a780b601746f480dd00be383405984b5020205a439b819d06f20bec71482e110051cde28b87b68e6b016c071800300ba37a406e92ab1c62019c23283f31c56121c0c084db0de23864325871b2172323c26c80b30046005c1e583cd096a16a42d68d691c0a00f40808169207a1cb628b81968e2b192c38d90b901c6016c0338e3107e638ac001805d1bd2037403b80010f4a370421e81ea8de3016c02e8de900be383412d80cd24e9121e071805b00ce38c424392aa8c97038c02d80671c624aac001805d1bd2037417284879c6a15d49404485807a085470240e381c6032403383fb1f1e019c1fd805b09b2))))) (q (q (q (ReplayFast.packedGroup 6 0x206c5494d59a0b6176268fc29504ad345e335910e9037308c62689ab0ffb03f48a040b9847e02e401547cf81fa478214ec54109621a0433e86730cd6128421286bb081608ac1a186c90ffa0a74366881b084a102c42387cf0056210c440c88123e234567898c6490f703f485d4847908e03f44d54847984642ec639429d8456089c210829d104a1094205884710372fe443f88431035211e21084250816211c68a88430056017c03085d90bf2161443d4d159e263204685c881228203f44d048819e26306a423c8810056025c6858847017d342e4d580fd19f612fa683c04d08bd33ee27d84e716bd258e07e91e4853b1084212829d109720bc8b6484989fa03f425f482f800620ba3fec541045612c433e842508161ff40158843152621167898a8690870f14414c1e30b5d1fa63f4802a8673102c0a188450672258c4218ced10510ce62058338908b212c115815d0842109420588450f9f22043e7884919db03f42fc865f059d212e115815d084210943fe8845908a00ac048884a99d726b407e8bfa853b02cc048829d005528d60c9852286732a4c2fc865f067228d2656c29b0e0d32361e2845e908f2f744c980fd108d0a7614e845f009a095a423c84703720b4a640cf1318892ede07e82d2950b2a5c52dd205151921ce43984be92c7442458a47e980061fa243fcf1317d921e61d791988ca7194c2d6825690e719742fc487183ae095a40dc02b0006206a434c4930ae5219e07e816c90b713bc5e6485789f613f42738b62909f13ec27388ce9097117c0268847852e095a422c227017d210e8848b00907b09c4872483794b63c4c52f48358bd21b5a418c4bf105b19841674829a212258a412c2710c71207e2fc865f0b020ce451848158bf216045424813a03228ba408c4fb09fa2912407c0cb246d1ea601f87a8901b0eb49054807819a455a20ac4690829201606c8d889007037c676478b80721e2a3fcc17d24451fde0638d068feb09a469547ed818e35623cdc02f0f351c06231870086570cac90047e381ce48fa3cac0c30f291ede03c86b90d7601ec68b90651a2a45e468591d11a3e19dc33787b68fb7181485a47af84da408a29ac7af0fb6027a123c5350c06091c30288730f5a18243f181bf0fd91fc602481e68fdb01dc12487e28fd7178c1f847e1886e10d425487df8722132a3eec437086a00a41ce90ab04791f6e00d801d047202f421a47d78b761b923eac65d0a6d1f360ad85428f7b01e488447af816a02dc11c8029086914d612387ad00ee1ebc43f85350c160f4c43847af8f5a091c3de87ae8f9712048e547bd80f6178c43e87bb8b0a17e23dbc5bb0bb221f23d7c7af0f6e10f430b807b0bf216143de47b78c26183c81888728a6b21fc30787e0848f1eb43db87bb048e01e429a87af00ee3ea43e5818f02de1f323ddc7ad0f6e14d412387af1f521f2c0c787ad0f5e1edc29a860500ee01ec22582471f521f2c3dd81930c1210f40ca80a10fbe224c1d887c901ee1ed23e9c1bf24211eee03d80770f5e112c1d182471f521f2c3ee84cc8a6b14d430487ba8a6b1f4c12385490f5e01e403d807721f21f547d4844b0a6a1f2c1d183b10fb61f5c3ee91248fa7091c40986090c0a01dc3e983d310211eee12387bb0f5d1ede3d682470f5e1edc7d487ca8f6f1eb436287b70af51f7e03d80770bfa39da3dbc2470f5e1f743f587ed0f6e18143ddc7bb10511ede03d80770f6e20923eac7d50fbe18143f047ed8f5e01ec03b83b108951fae03b88450c1218143eb83d310851f7627287af00f601dc28a87b7105a411c40f47d58c26182443847cb80ee21a430486050fba0f4c433444982b61c72123c7af048e40c43f3861310ed091e03d85f700f601dc123864108911ebe3d7861110751ebe43b910b0f96182430a87ae8f971f5430387ca8fcb0afc17e47d981f6477a3e5d0310fc11ebe81888368f5b1ebc3d647bf8a2a1ada3d7c07b00ee1fac3d787b70ff11ef62ef887c8f7701ec03b87b7891e11223d8c4c70ce61ada3d6c7ed0c22181c3d647af8c06182c3d6c7f720621fd23d4c4bb02051e9e06486e48f4b1a0418047a185720d0a372c7390dc91e7e89e85a10b022eca3b2cb7f0c362e123b1c24d0f311cde5bf83ad176d18de01786368e3f1c7c0884735834609840f74725819e369a38ec4a90a811c563418ca10b2a00aa383c6d30ca91c061c4843f082d1bc62e292308c9f06bc83a4637818645bc034463588f24a2a2dec6070b2e109c3004487806245a21bec635017a18da0f5c04b013504b61ff84450076031c2328387025a48f43b191130e661de41da84ff093104b61ff84450076031c27684f3076a427c24c40e589da13cc27c8be081c7011c39e40678556198a028c5bb2471000e02e806700a2000c07183fd07f63cda071c05d00b637d41fc8df2802f1b34364400380ba016c028876501c6019c059805f0046005c001812d18fa379409f86f125060664072836b06fa05a46f382191bc61b2464285a90f8236e2096c05d00b61d94011801707ee04b40f580e5079a1bc494841eb87ee07ac096805d00b61d9407284550e2907ae1fd805d0166017c7828e87027e08649418199043e3bfc1b58169190a3c2a096c05d254a33ea001c4e500ba016c02880e300ce008c00b80e500061ad410f8de7025a16a41e684550c2a) (ReplayFast.packedGroup 6 0x2f967118be697773c4c5f24a4f82b6486c3358540905b0afc1ac83428bef1a743f242d18ffa179c29a864f1c3a102c2f582d1149e17dc87189a88bef3c4c2fc85f7133e15f42c2861902b620b462c4a4f8bce383c353482d8bb219cc2a042d18ffa293c2f585e708160b444168a191776388c62f482d81fa1af420586531e26283c90e8bae85a30b444da8f130bc220b2711c1bf00fe0922527c5e7149e03f484b8e0f8a0213ac2058e0f1e262d72527c40b1c462a4a4dac9b51506293c1d8807f0895396607e881a9caf16048f747fd8bce1ff270bc6d12435378e23d86549ac712c40ae85409813102c7894be58bf21eec32b8be50bc21a8c5f54a3183721692416ca830f762a0240dc82d09811ff6205881b0d7a194c6f180b91c2e102c3fe8f131462383c4d48bbb184203f41d8911094633c4c4d580fd212e2eec1d884c28ffb378c05c8e1708161fa436887fd09ca15ea3fec7fd01fa267c82389808ffb425c8468c188fd31fa43fe8c09132328c462147e998be30543f4899a8ffb264472b8c430ffa30624c8cd631321395e07e90969bc71af43298de29c9f12342234de3881602e441b82d11c462a0c5348a4f1bc639362518e47876212f2711cf130bf2299432b904e9c3b0e5c23b8434981313f42758c0b1e26302270bc15b0a8212c41ce822b086a414404981769c070aac700c4a70cc5375e00188229b7b09dc32a4bc988f62f22494c92909ee2e0a6ddc5d90bd936e634c85d899031a445674c2ba02e13223efc7df005530061e1809708bd2f5e6228c1b163e30c25eac3c309952cbe18782fa962b1a248874b0989e24062400c003203220024c5c025004e44dc11f4815986e102c6de44b982864422168c815152102e605c82d10972262a583c5eb18c92a168478a8c931702646d980bd047e0094423c16702ed12e616880b9108e12e404c840b13161f540a18176897312e45fc4a7394e624aa25cc4b9081630dc6dd8c4d0d4e14140c4892a897312e4423c22b0132211c05dc023017512e635e84b90d7a102c6dd8c4d18e6005e342801689732f5c6178c350d0a0ce43648b2f0d9a30ac54284b9074643ba25cc099098612f425c81b904ae2bf613c8370950b139c6004a758da215ea539c0fb22d528c62738c18908f211c94449478746485205dc0bb0875211e1de83c50056207e0ab817685a302e4168840b103e211c4a38a3114e629d44d785f70bf225fc30d8657134a17744d88e0112d929d63ea85f9028e197c8ee8b0094e73c4c6eb87d5028e2c42518c40b146217e461d8bd90cae1a842808b689463262c2ee8db893173c4c618494785a2207c4a389ab14662c524a3c0b905a2251c40f48478816179c5188f131316211c57d8a3312e9211e2f38a3108163c4c4c589a108163c4c4238b1093172f544c5887f160d28c64a38a3115fa25e4519c147221128c64a389ab0816211c58a4947961226345eb887f81fa1d1a3eac7d50bf1207e05c82d1103e179c2058a930bbe2a1240fc40b106e21fc789881f146229cc0a3894690ff28cc53a894b108f051c77942d19902102c1688bff17f2483c2fc42d19c0602e4640887f08160b4442385f90cae197c350850123ba25b2707c4eb0a022d7a168c40b18e617e44d8857d0cba197c07e82d09c07298c2058c8115322a4c2fc8657148e380628086a09bfb0bfc6fbc0e702c137b607e85f90afa197432f82d185a213040dc83a30b5d379e2fc86570d4128ae2a5856e91034064515487f990202e42058de7110221fa6f3ca93108e2fe26f2c4eb1309378e2758a689baf3c4c4d04d639e2617e46b1899e9b9f13f43534dcd9dde1a8a6b1c65721bd320605c8d630bd23202685cb1f184d3206366840b1b9a117c03e8dcf108a320443f8f131a15373e5498bf902e626aa6e6c40b0746373c422887f1e2626846e68c309b9f2a4c5fc83a3186e26ac6e6c0fd1b8712942604dbf808a095a6decc4d1b772c7c6114db98f7630ca438c29510e1358e342921a9ab326ac5fc87fd184530fe61f919f17b92f6e76c86411da5226e8d78dd2909f03f407d889a89ff13fc4274bc98532195252dc4f10a0e2d3a43dcc3b18da2e2c61483dd0a96400a423cc37094a211a424c04d079d05ce07e8172904b033467047e9894621ea383d1b11c65194e342910c853b1b4c14d821907050a5e23d870681730a7404c817721ce10842128159013202e412b91d7052e441a05cc1a903aa02e219cc68522590a7619c85410cd619cc33e84b1053a194c3f48bf9084220948b884250816416c2ec8bfd0bee210e30d8bf2903721fc5fc47e9884a102c5fc910f0da21b2c3f488431ac602e23f4cf130fd22fac5ed86a58d1e1a923f4cf13179116fe1ee85be8ca70ce414e91710a8212c433e86730cd6128421084250816206c3f48653104a212442180b9035216bc1d1905b0bb2296c260906f01fa25b252dcc27240a3072424cd591e26318c9028c5a8ca7109435d8849108602e40d485af08a2194c36448498816443c78986cb0da22124632887b134121264c08c19109230223f4d1710842109420587e9104a211442180b914b6369e0d485ae94b70e8c82d85d914b629ac8378a429b131a843478a6e8fd31094887840b108a210c3f48d63835216bc22886529a2f0ebc837481b867215042508a931a2e206c36688469037)) (q (ReplayFast.packedGroup 6 0x1e4e2088793088e12345c44e5b89e2141c5b249a9935215b2711c5090ae52e06248848d1701377624690069ab313942664d0b989a30b412686bd0ac6314c3058c5120e62e9c20892051bb9304e30d86428c17182c32941458d3a05122b1c72d1821093612684790ac50936165824c97cb1a1c308921a849b388c22488150046102c6858023102a388c126844908162f9458f8c3b16122b525f2c4490046102c613920517ca18441e08c130b5e06e464485df15c90936224840b049a342e2ee8d0b240a30cc58f8c1c9a17342c61c424d849a3562711c02308922054711824d0816396c2ee8c51240a312272dcc531297479c56c424d92960932609c67d21c1252e1e08611017620b40ab894b017a08c421d839d1825388e22485e91ab137762ee8c489ab31a1c35e86d70d9218445f247e58d360afc1a1864f02ae1f92617c51909992ee6124807d02ed264e25d86a6902b313440a89931ab12c1e13e8644902b205429ac7cf0a692b460df913c950712442b94a1786b2396a4c9c8150952264c26583a318c249ec50d49938046205422484a9081627ec4c98a830746285c3c98bbc942f2ee450b89a71c1e2e02541d0fb102927ee25490e09353152c61149a3872210e244bc9fb185e276c56847df9bba1332396c68f0d45008e05c802301761f7c583402381722c1c36880230a2a15ea011c0b90d122c1c3688ba308921cb401190ff0a2e268c4d489852036225a4d1ca831345008e05c8689160e1b442548d6308921af469f8022960f17ac58349a38952102c5de89a314352e8e307921a960f1cb45838c4c93272e8c4c989a31409383e246914295cf276c5734ded89e2141c5af4da7a4f62862583cc7325322e12396c5eb0e591f9618287e50632464a3efcb07087200a4013801d073a1f7a68ac1bf144132b60df8a0c83fb19f433981fc98272f543ef4c09a0ce0d0a541c6890c1a4a72396c72d150602e45f2c43907220e742654a8398122a0a5ebd09509952f263478c06950702e45418b078c1a1a2470b4a838e5a102c2f38bd694e71a343478c1c83fb07f42ec4a0d9336168a4e3c0f702e11cb62f38c090e5a31924dac99b23311cb605c84a91bba1322011c72d086a00a4011801d0fbd26ae28b84c88e5b1b4405b872d0af5268e03f844b13370e8c26547158d3a1c524bcc4e5099125ce02684ca817317ac05c49718d0a1af415f869b0d05252e41b82388f77183c65640b981722ffc05c87ba9273129c5e847bb8bc6424c5f944c1a03206fc4e34173876249f205cc1730172183c306824c8547160403389c2849b10dc05e82a3087102e62f58173049a1eec05c8c37152631cc4d5818914e502e63dd80b90bce130241bc58f1b4d13066308a93143631cc2608c4c8173179c0b987bb18c202e461b8c73189a2ef425284fd1c8d1eee2f585e70f7624e44a586d10af6139441b4873875e12f241bc873106e31924a5c7bb0da205cc2bd84e5150e29e425284bd075e291a49cc7bb02e602e43688bc9086d21ce2058de68f77179c3dd4845875613ec93e45f783f617da3ddc40b1a2a3c4c62284fd1bcd130627e81bf202909362f3824c854700a411c424d849a0a8c54980fd18c2221450d42a38bce05cc05c824d186e31845498bbd094a03f41d884c0849b179c3dd824d01720a8c58391cf242e06fc4ec483793e228823f4c0d101351eee71182a2849b05cc21b8439017a00a411c817308720e441cf8437054603f42058f130fd220dc6f1824d0b5e34542f087bb10e6304c2748b72906f102c3658ded1a291fa6205843708720e441cf80fd0fd21b446f1824d0b5e3c4c84b850116f51fa62058ded0d3e3c4c0b487e88fbb03e445a42a39c1e179c543417382e60a8c306860b0c1e14d43ee8837171e25e45f289e4906f1f740b982a30c162fb44f8860f13d51f76531817385461834305860f081614d43ee81731336252c49c89a312e105ce306860b0c1e05cc4da80fd110a03f441b417397562a0c0b98a0c8fbb102c78982a30c16183c306853513421f744228e8502e701fc0b947dd8546183c30685350fba18344b947dd908a3a14151860d0c1603f43ee4e8585463a1472b8e869d170afc1ac869b0626193c17e4e878c1a183c4ef4e858c16183c5084a4f8d360c4c17e484588160a8c30588448547179c15147fd85420e0a151c7fd0546298c5278bf88f9f10843e742a38bce0a8a676c4fb18bf139c5b2488d89d614045ad42d181f62232151c2a305a210843fe8c5f0f9e26aa62fc2a305a21ff4210840b1e2626843e7c15b0a821a041a1826f047200848b6808f811e05da151c7fd054633b43e78c5f1d0a06fc5db4e858bd6286272dc64f0fc91f3e07e87cf212e13942758a75181533b6151840b19d9388e07e8dcc8547388c549429185460a42711ca871c1f485c523414583f605126f2c1bf0599352e0df8d4a98bf17ac62f4c598092028a5ddca63149f27ac5f689f1837e473a4d1c1bf076227c44d485a30afe17844d149f18b4619746f284bc93b706fc6444975837e221435384bb233120de4ed8a0d0762130425189f08fbb22145d845358a6a438a168c7fd0bce0b4441b8bf908161f743698a4f1e2625d23eec40b1e2625d459387dd02b602f41b78345054920de16887fd0bce20dc62c840b177520de20585e705a220da62cc9e5171e) (q (ReplayFast.packedGroup 6 0xd148ca424b881609f4125807d23320e8c22c4ee394f227c461b4b6796ce050c35e8ebb0f9e3bf477b8ee29dfb27dc8bf89fe9def384461c917f184d3b8e598917f16592d9e5b380030d7a3aec59b8c631c2228425b3ce4f20fa1af475d87cf1dc62d9c1a287e51dee2ee60df8bb89df314642644ef7939a27dc4ff84a70d2e019c2c08a1a96cf1af475d8b67057e1a6c18c87e50f320d7c3278185054e0c04097822496cf0dbc5508b31165a2d9c59d4ee3952e28dc4dd817700fa415a75dc60d0ca51f3e3e78b0982b63bbc3408a388f9f056c0018ebb0ce61a0425484af1812006c32783cf16123bdc2b2894b0f9e0c64771922f06013bde0ad8ebb0d02302404783430042150c210916c9ddf056c51590aa9dc71a0433986c51d8e3b6e18c86b69d8f056c4a54ebb82b61514855866188421592299c5330cc20b3275bc1bf1c470b3432f85a08beb16042fa4a418bd6185a4eacaab13aa276c5204c8d875e49f25efc6170d912d9e2c08b5b8556129c6cb44b38d7a30240128029096647025a7c2b9063e388a422ca6f116a28bc76484e081732d9c5a784f31199000e00180b8904f2f7c5ad84ed11a1000e00182b902b620763cc82d89033385416b465986120b5a05dc479086d000e2f488270572418c2f480bb000619645f186590bd2206232cc0030bd2209c64685e9103a2e8461d8b690756141c32c481d8bd23adc422881d17853ade40e8b8a9c471e6416a4c8d972a2ffc5ac848d0a0e388c80c88f906162b1a5efc4e90a0623f25b3c4ef0a1223aa584c15b1c9d2a9e248848d16a9295e43d8a51809605da512c4a70a9613824a5d1290685215e30d8c48817317a405c4535944a2c2452b40b98172000c2f3853518a62ffc63a8bc309222d9c2b94535904e215c29a85490172179c4a5815b105a000c52884fd0add29465ca8a51092215c2528cbdf14a1252e413815b10ae20b44a5485790ae2a9c05c88270bce323429a4de786ce0a92646c00317fe152463a8bc3092215b45b3c4e718512a9e42b8c52950b11e421a4a7d875641ba528d0191585215e05c88571b9e294229ac15b0a6a150a528c5e7174e2dc459a8a0b18a2123c80948578006215c2f38b9516b227ac5948bfd091a404a42bc00317c5209e41380b910ad196632c84bc90af000c42b8a5114fa30ec5e18845171529f627e901915aa13f480c927d156e0eac5564a518006215c40cc81918a5215e5f18bff14b6406456348278172209c42b4a4381f6236a42bc00317fe0afc42b8a399812223600d887b82ee034404f48578286215c5cf8b67075641bc60248579de62f0c2088c72904f000c28586a6904710443ea48218d0e16248ae481d9b9e20665b88c2d1032140493e4819974e0eac5b848158c22025464648119022141c51d43c59576140455340b98c2202e400183c502b615943e784210a8a12841d1850b0d4e12f45ff47cf8842115a1e2c7cf0f9902e605d8be506fe02e42d686870c2202ec1e286bd030e35a40c5873d0c9e0892126c021046202fa072c24d10ae3afc47b80e517a1142e126885714b62ffa126c24d111a314a126cbc717c213d45a840bb97ca179c36b40b98006147405c8611017616342f385af049a086440a850b14a229f240ac56114fe3b247eb45db9e2e3ddc7198f911daa3eb413ac26105c2048c06482748173158400180b9049a176c40a88571d7e2f442778b56902b158430885df0006176c28e845720ca21ec2b0840b1bce20523c9c6a10c171a443468ae48bb7158405c824d17ca1b5c30880bb004e16342d78219040a16ac75d8c528b570d6421cd19305f502ee308845f012a02ec41b8eb6817702ec22b424d9d8e2f9205cc0030c2202e422b40038b560efc1e38003049a0ae483e82d705b20c7c0e892651d6d09362d583c10d7a000c30585db049a29fc54b8ec9147215c2001c5ab0bb60f1c1df83c108720ae416c81d11d6e000c40c8827104620842088b1f103910e62d584390bb712a4224815b0a8a11e43c94439849a16ac1df83c10872176c2b08a7f1d923774521856d147312442498a388bb7093453f8ddd0bb62a126eecddd0a0e13bc5364ddd948a13c451e4a8f894e138253bc5850c3617d2528ca51115213cc51e4a518a1213bc4564a4394a229dc5478a43082237722d5c5e90b553b2653c854b14dd142e53f850b09e222b22d5c4cd0a4a179c26586811d921334272824d0b560b643538a989d931a1c35e86c91d8f061c36b4a85950a2a62760c2c506853afe28584f10a0e233a75dceaf1d093ade162802b1d63055c6044eaf9d5e13e42868b5a9d5f234427a88fc858b0b14163802a9d0b2b243504e4f82ee03440cf4d0b84ce08e2564c68f0d222b22126c24d170312a4224815b145715144d4c4790ac91e4e1e08391086909366858e85049a0f043c98ba116d2123460384ef0ae51e4e4d48a2b07820e8c35e8b810c161e4c2a584a709de409c5a64a2b970a13bc61149a987820e8c35e89a914562e0430587938f260f045ce4b8197862e2c2088e4e93530f0435e8c73177a182c5c089a8849b3a1435e824d1d5e2e8461d860b180e30e42488c2f121e13cc2b94eaf9ab23abc7588a2b173a10446148c27240a177460e4eb198e22ef424889a89d5f1af43058bc318e6104458f8c28849b09348394e878bd230ea742ce5b0d4d) (ReplayFast.packedGroup 6 0x6e40df82d9148d0ece35e8ebb17fa0ecc34c808f17e50ece29486850966050c4f58b2917a6129c29b824b037206fc531832305a90086001818f00410c3605b856680431af475d830d0fca0d141af8021166227fc8ca8c38861b3b1c61b85811d8e1fec89d8a788043000c0ad8c09031a008405f84210aba1f32151c3af169509261d98c0480cf160403341fd894a24e2047c61b0be9000e0fe8003188a023c0fe80030d4a306a047c00303fa023c63241fd861a0aa415c841303fa29ec6f28a0483fb0c3434081fd12f2158c209830d057e3a120fec4c1142e0924209830d057e1f540fe89e3138627e434884a5054507f616981fc898309242c08413061a0afc15c82a9144e296434887d522be29c2209c30d0d0220744bc830d0826204c49582bf05521304166492b9026104c0478a19103a0c34340832a9027104c18682b9011e204c548481d88260c3415f82b90492207427e888194be2b044ed89e4903b0c3415f8249082640645744813857e2202408c1bf233114d61548de4882714d42b18581061a0afc3408811195a104c278850713a520462b1830d057e0ae40478ddd102514d629a8563061a0afc4f8881d082514d62b1830d057e0ae40478811125614d23eac7d50619158e04785630b020c3415f8975139627d434b87d51c0627f24bac5630492160418686811959158e18682b912e90c3652d830d0ac5296e047830d18a5285e353824887530eec265430d87520c346f68a5a87530c3452d850709e2285c1d489d309ca06fc547c4e12331296e353830c942f285c40c808f1bb9285e18688191b1128361878a16939b0c3c3fec6d30ff9207627884fd13c10cae0df82cd0cbe2832186c81d011e0cac186882d0286273242bca9910ae2882195c08f103a0cac0a1808f139b45fc61444e187461332195ca8f06850c3640e808f103225d4186814313990c3629484e1065606fc4fa84a70619138632e858109c23082195c52919120caa4e6c08f103220744ba89cd0b02473c0df89cb16b627d24e6cbb9143125d60478a98903b09240478b8118751e660e581d90055104e80c89cc87530ea46e782488753104c124800317f22eec89783a90f31104e12484131b9e2072495c813203225d44e6481d93d6207453181bf14b6405240ecbd9103a050c8bf8bd28f332b1c81488f8882709246e7815b0f3227ac5fc892b158e104c50dc9f114c524ae0ad82dd1295092604780030492319242bc9db15d90926047824914411f563408eee8493023c639808f049219664f88a988493023c1248c528b57183422f43a9857244bc1d485aa8493092415c831b05ad0926124854d85721962209c309167909260478a21011e215c5768c7312562a3c3d08143057205a4444888b167e30ec78187d50826466c2a68a1b069a0b640dc8249048a4664062803b22392a3e1a28a1b86de2cfa495c2b91d8d16ae183864f0b55215e0478bfe908b45dc24c47ff95ce2a423e7c76d0de91a56066864104be429a270c30d0b0245fc61a430d911a0c32169c1bf233212ec16943b39c9a2e7a195cacd061b45fc56942b587620ebc5a4424d861a0b5a047c08f056a000c622408f856a313415a808f1d160cac5b3808f811e0ad41268c2d1e062e9a126c2b51dfa09321d4c0251d61093635e8ebb166a282c1268f128657282c56c89db14fd093653f8c51037e092a0fec9db1575023e0ad82b50d0a000c04786cf24360ecc77786170cfa1a040c5834318120d6c3278021017e10843e6848108fa36e4195408f82b60ad435e8eef16121a0475d8343181209bc0478de7049a10843e6848108fa07f4195c5f510ae314215ac7cf1d16000c15a8b4f0752306c6188c61150e2b8c253854b05561a5462d84e10d3224848f9832b17d90ece0ad8eef0d02302435e83b2856b0ad43e78e8b07521ffc55b8845186e308c5748a25125521162c088451436129c44689f11399286e4fb89db159d21164ff89db15a91ffe74587ff186e308c5fc854b23e51ffe2c087ff0ff6061c42284a523b2241c45f888d8556365a422cbd3158e2a3c47c47ff8b021fec2a589f113ed1fee6038ad517b217c615586970be10ea63e780030d7a056c77786730d0230241d483b39d7622321d4c15b181200841a186850d9e486c30b818b22da10843e685490d9e286c92686b6856b1f3c7458bbd14de28bc15a8a79094e061c42242b594de1a5c54985810ffe1fec294815b1dde128434084a91812298c0d084e7097a3c4c33183b107520ecc15a85f5002a11bc3b88416977b1f3c5b3c2b9063e0b5a5a7c7cf1d16000c83e831f169e2d9c0ad85611862306c57191fd12412d9e8aa811b004a2c961638c08956f0cac3398ef894370dd41a148e98a96137a3e7c7cf00062d9c4748c31176231848f58c1a91d32d9c3e78b251dfa23a477b49df875e2e52474c8e91436277c2f58c7093bf104458f89f114dd23a63428a5511d22e745de89df037e45fc644919902862adc1d182bf0d3630bc2594f0388223c4a77ec2b9227523a65ce88e90a96421a77bcb250f9e3b8e2f58c38964b2d9c3e78b251dc6384477e4ee38f9e3bdc77189fe9def2d9c3e78b2520fa2d9c3e78f031dee3bf64ef8a1b943647ac4fb4ef78c7e3bdc0a18efd0f413c0e603890f174213cc5414b25964a2cb459891eb16753bfe07d88309dfb)))) (q (q (ReplayFast.packedGroup 6 0x182400b4f9981ce464a7cbc0d5033d3e2e0068f87802631fa7c2c39115093e0623a86289eff48d41124f7d885215127b5c30b220e0e0a7b3c0c924ce01b2058c04d0162079a7afc46309353d7602681e69e7303e42614f338cfa15042a2839f15093cbe23c8432849b0adc1264f2d83b63c2a794c4310a7d3c9e18390889e170c1c6ae47a7809a28f2336c25b0f4d0a961a1866d2436181c30a82a49e1308cc1138002850f03341434f0580a646f2781c5cb20551d363be874c9dfb296483b4ad382a22b4c0354ef78302134c5134edf88e248f275fc46509ae48f2758c46b07160f82757c23b046e06dc3004e8b81ce17ea742c03122c9380e1bd86c899c706046714ded870e0fd425d83b49bcf3ddc1708fac85cf0acc1734de5819201b21b6c34906d90c5618a82fa9bbb102c30044358bfe10d26e7c14722fd36e60dc913c9b4f19fc33883009b3f38342dd8e2c9b37458c0364d978c2621b42d7452f834614bc39a480784be201a6c4c0991b3d356e30890c88f1703143c54d158c0e48325ddc69b0d9a0c645dd41ed80ae07b2206c07b081932b602a90ec990b09ac6cd4c3588c6356a602c401006a01aa5e2c04520fd0c964ba8324977b1a242918d7e9777146c35b4bb9823e2e7e15e82d6897f03e425f4b8184d634aa5a7ced51c66048c78b4b499f223d5c74d8c851eed2cf608a83009613033c04f4ae78cfe19c417f4ad3a1b21baa566c4eb16c917562ea868293ab0b144ea4939878e24e255dc4a9095a059a4ead01713aa00aa55bc0b5033d2a96161816693fb27f459f4a958056055c7604a9183ca274a547c9e500e929ee1ee8c2894e30efc534c4ab0995297e67e819e89db056427647f780761fda52dc1a90479296615c82d69483039c08d4a3d872200aa51cc0bd046d289e06e810c94470a6c12b4a1b84de08fa0a5c14b00e928661ce8432942f464c1804a0584ee18f24fecb1b068e2bb24f6c4b102b227b44fcca850a8927b629f8541086a056482849e59bc610da4eacc2b02ae03c40998e4e89ff13fc76f49d392ea0b5a4e5cebf1d5d270e18089c181d61a0a4dec62f046d25d615d82bd005524e61df88fa92570b04161802a9253152c5e948fba40e0b6415d802a919f026422d489d9c6618dc74d44ff89fe3c8244bc347118913fe0918e40817313fc05c488d921e21ce2a5890690af2e242468bc0903b1a6c3524819816e067a352c2c305f906160c280be8cb31ad47db435b891a0d6a276c4b10a81129653986a286b70eac27d8ffa86170d6c05f42a386160a8c28184e9120d0c2e5e988f909ee2d62169c89709d6141447d42a396ca13b446e402180421294446802109ca0a8c25282d3057e0c2c3528a91099a0e8c6d3430b849a0c2c2a6c9291841129601082a3094a153432c8856894b008427282a3094a1a94510465993e22072252c4a5054619644678020894b153415142d38042000c169881918e6062425242d380420a8c439889d05a627ac27589f685a723b427582d314dd23b63968bd2913b0084151889d1442233e27286a4913b0a8c01088191139129625284eb0a0a240a44ec65910e70c2c2608872912f23b427c8bc49033008427286a505451ffe3ff881890e71394001887306161fea439c6cd2289215e84889d885470084151885710e622365c284f5184521e64a384cc903b291c27a8a6e8983130440e85010a1a23aa40ec4c116b2141446744c189d613d45ac44a5979a13e447a42a38546207425284c0903b0084272881d10ae21e4440c673099121e600184e50d9a1adc4fb89d909ee0cb44534857903a008400189eb0312215a40ec2a30042139440e8873099a0e8c93d8a9290e7160427290950999207600182a30042207443981890ffd21ce40e89f1148e13a4537481d943622023ffc81d120613a446b47fb8ffe204c3fd485790ae227c274889c90af140c27689d2903b140c2768b5e90332f3447a84f716a5204e28184ed16c91ffe5e888f709ee2d5a3fdc8db09d22412010c003031e1a9c01045bf82b6151229ac2430c6d00862df8c73004216fc15185351532345454745bf8a6a00842df87e58d0213223eac5450acd16fe00186cd0a6a48642df46a5800617c636692188b7f000c01086cd0a6a252c2bd854902b6159c05e848108fa193c11c84c9099a06dc25083a31b7248546348b852116308a2b1c0b506cd14d601080030a2a0a8c63980030a2a1292260c7ff1431129632c8a2088270e3c1f642a385722062010c6a70041092e3cc82d484930ec415140218042092415f82b910ad09261258413057e0ae444084a50982092444b44c18b7e000a252c2bf05721302124c4a50491130653484a30491104e00182bf05720aa420985bf0be2130429a85628be3160453c86a513da17c44e046a5837e21e40df8c89154916fe35e80170d02056c2a2845302ed158e252858124fa0ebc4e9888d137913062528581191a28f46cb8a228967186c2df44138572286c4f543b3943a06fc54a4249897a0ebc4ea40218042092c5ff83b3049205cc5e143b382b628e2125c0030d7a290400b4021804230a45ff84a310e62e2a010c003031e00841258bf924fa0ebc5c2424b8d7a3aec010824b076632345c4424b8766485c125869913b2023c7088b3884970ecc29486850966050c90b89d9242e129459085370496) (ReplayFast.packedGroup 6 0x1752055c7d50962159a054ce6b04c239c412d8e6d0152007c3fa40a99cd6096c73682611ce2096486282631cfe11ec73b847f1cea0e2c2408e7d003e096c73682611ce202bc05580a901b6009c00c8331058a0cfc733852d0ff21ca43978209083a17bc3b18e6903460054019821ca4cb10f48195263830205f47328e6701ce04c60989192a4c311a41329114a4bf007439e525d8196494a1f1c06b000e0f8a10ec21d1b6d49668e0823ea4af0324929525599e639d2174c2e91ce1494e8dc8db6a4a30e64265524d88e611bc73a8b2b1ced492e1068db6a46f097c91b4207840e39ba924ccf31ce5490e0658f04a47f135c09f8e7aa47b03646a6523988c60e2420c5237841639b2106c20d1cdd07d6736821f1cdd00260bf805505c2002488a913f228e003c0fa40098012002c92b48258c8220924e0c0e91381489e73b91171ce9488e08d8e64a43b136c90e47d58bfe1f528dec641050946be2f7823e842f085c734509da13a39ea098c1311cdd427609c8e6e9b4b4634232846308d239d473b8e7f0edf171488b446d8266464a17ac1a304b60334240847b1cfa39dc03d846500b20bb43b78769222642cc88a81ef030205f416e8e651b4a399a006c2ed00b239b4066803300da1ba486d800d1cd6096c0d18ce103de39fc16e848108f639f473b846d030205f48de8e64801b0bb473680cd006601b4379877d0dd2433c230800d0b62476473f848108f639f473b807b1d62136c2688e651cf604cc84e8f9905ea399c738817b235d003623080cd237639dc23d8e7f0c82003424f522181aa46346db82ed0066483290ec11f1cc9483e00781ee8edf0e2c2358eb107c61dbc73f85bb042239aa3b7d20f243a1dbc732521d89ae136c73d8e7d027a2bc42ba855f21f6147a3b7c12f232600643b7520f890239f426884db1cf6399409e919300324102906c0cb00d9087610e8e6e85db0fec1fc83f31b6e39ec5788e7280bf0bb4737400d87f611cc3cb91bb07ca003473b855100be39f2174c2e91cdd48065958e74a3fb015c3858c7f0412004c20e51f3a2a2399a6b5cce11409340e2dd84732226451c1f1801300a13386066826307f61f5a311c53b20c90cee12d805718fe458485381a10f060904311914920ee17bc19d8c08940b36dc10bc2171cdd1d56000800b1ad5112e2258e7102f605fc7338e651d16063431a444b88f217fc502405f88ca017c3c8878d22261dd41f18287070a004c1c3843d089639ca02fc47900be097c32080cd08ca188c2f7875507c6444c3bc8287093e10f42b48a850c6a009c733817b02f239c4732827305ea02fc1b3819102351d5665a8cb3070a0e1c542904d1ce6113c29d8e6702f605e47388e6504e6380c17a83668897097c320846520522a1429d85ef1cce05ec0bc8e711cca112c73585bb0c461d540f8444b85ea340c737400d801a097c32080cd08ca0164670838b070e112a8f0c2031cdd4766736825f019a0fec3eb91d79cd647461078e6ea393047473791bf826a04e46db83fd1cf546f68aa8e66a373088c7374ffba372392c1fd8ffaa3730fcc1fb8e5ca36f2ce4589834715c946ce5718b37068e2c4244bc8bf112e23228d8c84f11f13bc68d88ef1088639e28d8c445087e39da8d7c25d1e0933160658cc51ebd293607d8a4ca34f0374656511da23a36b28bbc0c323910f4602586870d120e441e84f5f887e3d7a85ac0cb080a127c2ad806a92ef45dc24d4951809642d24a4c01107c1225644a897701f62522427c84f0fba25428d2c3ad2285467e076815ea32f2b1c580834716512c165828acf068e2cb28b9c01b22df00a41e748718c2621c28b5c1231d9945a688b845aa2cb00a401382c88ca7183c3295163878221b46ad515f84ae475c883515d804e12bc8abc15f0a893b06015815d1d8120a630983c7105145162c781cf1ab50ac615880f5059d44ee23d8cd8a26f03548d14d2987f634a2896c6850d12148c894c1930a3944761fd8da0a223032c0648d66a21b4694144410f81ba043a885c65f059943e60ad882ca1df483c2cf50ed84160e0a6c9c403080a364a6b6c26304b635b2873c1a321cb096c0f850e38432323a1e8c45107a136c60638eb1088236c286fc1ff044943260bf8a26980b032c60250c18882203a85dc6850d12142a4c8c99117d542d634386891949427e4be80fb129d427608d802503fd248e53680fb120923ae49180fb151522b6456889101fa23aa6f6c03f1bd922364468916860b1a74182509786361ff284ac3291f9d424e7cc8304a1230c044e191928cb319647fd4cf1803633c2847c0c92341421e06a8198a0ff0f042634b8189022e023e6c4290f9941d624084791b5d1c564958714a0df1a1c36484550c2647126f7c0531bdd419e15782ce9bdf015402c8deea037406c8d04b0980862c222c1c14b072201d213bc48104ed0e9e1218013000e1cec89586df0f1607142c183a70b3d18ae3158daea0c741dc11c8a590fb6079a3ebc4730fad413e061806c8c7309c411f427784ee18e2086c0e1021940f60708150a063470411b502988f248a2813c52902c1408e2d68f5ca043470483b501ba34a0a0a80cc2610f1d40561c5846b07c5404e017806aa00f1a443478aa29ffb006401383cc9ff300a401382c919413e8e2d881a303e13e7e7b882e11f4d3e763af86fe9f37)) (q (ReplayFast.packedGroup 6 0x17c73284d71cf639e40558e7d08de004c73380a901b60094000813502fe39c42ba83331cfe15840ae90c523b100061b98e7507f602ac73e80131cce009c03d80011cee01ac23c853b08661bcc2af843d0efa15a424c413580aa32b4385919d05ba464400381ff0b621e5a055d1d708de0dcc73a81351cfe16ec02f8e650302136c05480aa826b04d4736805f1cca06041b98e7509b6004c73380a901b609ac2378155034e44fc09082dd05c239c41bc80d906c2055c0cb41558026399c013802500f6055473b4135826a494a0e3c5ff0c7104d692b805f1cca06041b98e7509b6004c73380a9004e009405585bb1cfe04d403d8e7704e2055623d85ff047e057421d413580be399405481811cde0dcc73a84db0026399c07680db034e44fc090918f05ba0b8435a8e7106ea385419740ab9c4e3e2c1f3401386e639d402f8e6500aa02a403c817923a239ac0098e6d0156495c2d881351cfa136c238870b2322071a09ac0131cda084c00f9257042e02fc1b98e75026a11948c64135826a39c40098e6d0426007c92b8217017e017c732817900f2015405480db230e436410e82dd06d20cc43818154843b01e48e88e6b00be39940bc80131cda495c05585b1015216ca09ac0131cda4744735805f1cca0b8409a4013802639fc00f826b08de34ac10bc0131cfe017c732817900f20dcc73a80550152118423d84810e1639dc73e8e792322085a055c0131cfe017c732817900f20dcc73a8055015239b492b83530e164644055847b090239dc73e8e79042f0e2c26d82ed07c102ae02f8e650286004c73f8e6d0426085c16e91d11cd60b8473880ab1cfa007c05f925702f202a403c805506a6461c86c80db245a0da42ff8331043902ae00f80bf015648b21a9c213002639fc1b98e75003e118423580bf1cee17fc916421784260dcc73a801f042e39b492b80131cfe017c732817900f20dcc73a80a901b644fc26d84d71cfa39ec199c4810ded04d61099257002639fc8e88e6b00be39940bc807906e639d402a80a9003e00942e7918706660d4c86c83eb09b60cc473e8135047e02fc2f785ff1cee0e2c20e87038a520c322e7c3731cea007c10bc46108ca173a109c5d7002711bc1b98e7508e6474473585bb00be39940bc807900aa02a48b0870b2166464438182131cda085c0288db7002600141f381092145084e02f8e6523a239ac73783731cea11cc0bc80a900f201548b090b30b76084c91d8e688e070dcc73a847300be39940bc80a900f2474473585bb0b650d4e1b98e7500be399403c817901b602a489f84d71cf6136c73e8cad024201548b08667230e43641a9814f02d20dac38143738ff20dcc2e58e6a86e7017c732802706e606046868e7c86e7017c732878305c239c413782dd1cde31ec736837306cd31ee01386f10152495c63d87f90b62017c732878305c239c416e8e7f19f20cec671807906d647ca67cce7f0c8239e2671d25706760a2400592a70e9131ee013846120b51fe601383ec8f07009c1f68d2d08fa39f402f8e6508c2060473c925d015211dc73b807b00aa458485985b10b9607cc735463d8c7a01b23b1cde50c7b00140f745d585c207ba02fc05f0baa175e1388e7e8bab017c2ea82671cd917562ea8e6b04da017a10bd2570b764a1410b45d5a49a495c2ea805701ce399c03c80a9222a017c05e802720b639d42dd8d030b660b748e445d580be02f405a80e71cce03ac0748027003e05f40bd8e7d1ce2344c8dc87f504e639fc6db8e6d1cd6175473a8ce11cf1175665a8cb318f5173673b85b1222d0f8e17687d71b6d081e19887f880bf017c7388cf91cdd04d623080db004a11fc240847b1cea39f473b852d0ff20e2c103405f80be39ac02b80e71cce01e407480a9004a0d140bd813508de1734230847f090211ec3858e751cfa39dc104852d07160f8c20e45cd826a11bc0738e6702f60d1402f8e6b00f203ac07480a9004a32d465985d50b62173473a820d0bae17bc2ff8e7d1cee11c429691fc8baf1f5410645d5826a039c1a280e9004a175473b85ff0419175601381350bae48c473a846f01ce399c03c80a902f6017c73580570baa1c2c104838b0c7a17bc6c1841c8baf04d423780e71cce01e4054817b00be39ac02b802701d203ac2ea870b04120d140128e7d0ec639dc296820d0bde10741c585d68ec717fc2a0843a8baf48c473a45d5a46239d42e8c4651cf1173e8c680be826b04d4237d25d1cf10f8e2f7820c826b39fc2e88134838f3e1c1f3413581ce399c03c80a902f6017c735805708de45843c18027026a39f40e385bb07da39d20e3c0a91f0217bc2e7413588de009c68c8e751cde017c73585bb00ae039c7338079015205ec88a86ed2226071c08e8121026a46fc1f18db6838f017c73585bb01ce399c03c80a902f6071a237c47308de489a2e8ce7f00be39ac02b80e70b9e49342f785b11cfe399c0bd8079015245843c186288b9f039c1a280e9004a08361a1823e80bf017c10645c784220ba46db420d81d603a40128cb5196607fc1068e750ba2175c341420d996632d407580e9004a07fc0578e7f041a36dc73c82e984164762103c41d066246ba054c2590b9e39fc01280a9040e171c0ff411399c6044c73e84d70aca15d473d42078152081c736825d05d1173e91b80a8843b1fe473b40af8b9e) (q (ReplayFast.packedGroup 6 0xad615a8b55075a2e42372cd6f20b519b605a81968c7b225431e80f901fa22c231ec8f301ee297231cc0d1014118be06a916c8baf0d1c59045d181be3a122e7c32109921a0425584ad0495173630483388b8f183c58a45b3a0d607840fa412b81ee04aa297cd6f07d912166298519122d11be36883528897181c947441d805208dc11e82710b790f8e19082da86e70d6441680e7061e0bfa1a9c6b922450cee3178d36860f185412b4201856e3c2c18382010705077e0ef90f086672874504849113b90c3623c80be85eb1b141c142f39e2a3b4c0918e3085db152c61342e989961482142c2bf154909b65a7826d1d5604a46f4426d824e04946e9421d8ce61a0417f421785360e0a109c7fd0bd9080e36790ed149d07d630985ae83e31b4c8e641ef8e2204020f6c525099106c611a802a82ab077c16c41318c0e185400140af8d7a40ea053c615119d01be22889a280cb0374170852e80bb119c06384410a5a0544397872b04121bec20b8007010500360728ed48017108c002c6071b5d00068eb8e6f0002096c10f8e6c800300146d291d7000239bc1ba91b91b6e019473481a3000a030400080a70dd2436c0f782dd001607c40378e65001a45440f681791ccd002e0328e690346029c37490db03de39bc0008005018246e46db805300ba1e3c1ba800a814f019473491b91b6e00cc00280b7231a053407792551ce5019610c8e6e801701e40058e67090a07ba006c06f1cca001406091b91b6e01e40538e67090a42fa000c005001a001406091b91b6e014c0378e651ce205fc0009115228e1e3c37480b7036239cc0578e6b05c242dc2d98763026216c403280ef205639d2057c06f1cca39c40bf91b91b6e014c00280c100021e3c37481b11ce639bc10180af1cd10006738806f1cca0014059800100f6002c73b81551cd206a43d38e7303621ba486d85d523c239aa0d8c005237236dc0a6918c82ab01ec73b806f1cca39c400291d11cd60b8439a90db0dd2488490041358aea18d2057c005016e02ba098d18d000902be9108f031ce9003606c8e6c800b003473a8135000a11f49318e7c800b003473a8135000a39940bf8e7100c245b2002ce790262003473a806103ea4744735825b237236dc000811f05ba055437490db03de07cc00285b1222e40ac05f8e771ce609c40578e7e82ab39e40068e75237236dc0a69248826b39e4098800d1cea07d48e88e6b04b646e46db9257026a39cc01a84011e0a1d5403d85cc826b003473a838f001a39d482d8e790262003473a81f523a239ac92b847f08ee39fc73b864100f60fb42d88135067639c20a6c0350802483209ac13103ea4744735825b237236dc92b8053000231fc2d9800505ba0b8485180ab1cc904c69268e7f001a39d4082c5c5235901be000813080bb0b740008121020a488a006ce7907aa07d48e88e6b04b646e46db925719c200341fd84651cfe1b942d88271017e017473281350f46014c3c791151e0a05343749147000a01bc08481ee826b05fc7388cb51966060473e8d1d0227193483c410784820a12077c3fb241902be2008ef1198a0e24906861b0dd21db420c40ab8242046a009c46507e63302006ce751cd6004c734800d1cfe3384929401384b6016492e8461000235ac73f847b090239dc73e807b07160bb400991610f1e445485986e922260f8490e82dd0c7a2812009c001030239948dc80131b6e3ac43b4919121661bcc037863d0242354a006c279017a0bd40068db6815306c417981fe80bf162c2d7401f871e1bc2009c00109a242748c940098c12095a000c3731cea174400f80ab1cfa00240578e7f090202fc8c68009015e39fc0aa80ab1cfa11bc00980011cd60dcc73a805f1cca0154054801f23722e041768db71cda05340778769232242cc3798763020a01ba077c3731cea000473582ed003e02bc73f80ab1cfa2e0473691b91b6e19b42d8805f1cca02a402a8013001211bc0aa814d090202fc758844b1ced02be73c83731cea0004735846f015246e41f140098026000473583731cea017c73280a908de09c473f85bb001209bc738401388de0dcc73a805f1cca135c73d80011cd602ac73e801f002605fc73891b90aea0ccc6db8e7f015e39e46708e6d1a560de440c923f1cdd02be05e86f6802702bc738826f01de017c732810702120b740578e7106e639d402a80a9222a1bb408980011cd6004c733805f1cca0154054802518fe068c19f914922a239a48d5824106d642a4736411387ba01bc929410786e639d402f8e6509ae39ec0558e7d020e0ccc73f40af86e639d402f8e65000239ac02a80a905c202bc0838e7f02aa4454376914702260f7439a863d140a39a2089c0a9000216cc7354107815e000473583731cea02a42dd85b301df02ac73e80131cce007c03d8e7708f214ec18680be815f02ac73e80131cce02f4057807b1cee14ec2b340af800239ac02f8e6500aa02a488a91470bae0dcc73a80a90b7607ca000c26d015639f40098e6701de03b402f8e650152036c00f8025196a32cc2378001020e39fc0578155090207fc05f82dd227e05fc738830d0aca05740ca8364820f39e41088db706e60ba473a40019cf20dcc73a80010b8e39fa000c05f1cca00040838109015639f423783731cea015405480db02aa120439390590225000692583731cea) (ReplayFast.packedGroup 6 0x1e52756c7251d1f1c4c8a94e7f9d9229fa50cca191d3203347474a19818a031c7c74539871e02dc82d44738a7211e450c43e588e60f92640c68f190139f680b84ca9cf739ec26d84d31fcd39ee7f484d71fe112c625884af005539de01b816b230539d62348641093d0dde1bb8cfc9ce745ac7144e7182460e9a38fc7af215a0bf221ac47b086917560bf82e10e3e175264cc07919312ea619e919e971b2d145c683af17511f5e06187d69b7f152c5b245f3887e17ca317c0230ed5016e0a1862f1ce609bc02d41af9656176202dc12f229e035402d8e71033a0de473a80bf085e0da42a284b1095e1e940d787af20a218240218dbe9ceb016c1858e77096212bc11a8e749cef10bc2a24e7580e24142738c0d500b639c405f4e738c5e035402d81430332065c738830b1a260d7405f4e71885e39c2689c26f06d118be0a1862e904b11a4412462f81aa016c317842f0a861514689867d08961804304876110f539c62ae854299cf086c71840ab94b20b6c73882db03a60b5c0558fab0cea1a0452c8d7b1afa4082055c2d7057a0b6c8448ed3015629646738da31e86037c03c82cb04ba05ec9018e731d3200dc0b580c50f5e46a47ba827100ae046c7ea812101fe1c3438881490f1e386c37c815108e63f24041852924ca3f02673cce705b6074c7394ce785b6074c52c8e711da63a6401b8f1501562964165827903521ebc8d490771eea02d47d582e11cee3d0c0b58ce7024239d40cc8e798daa0e0a673c0dd19ce31e273bc0ab1b320b5a73ac121229a0bca739c0ab0e1f01243f440ab85b6086c16d816914b23b4c1658e31006202ac78a82f301ba03fc1ef86ef090e39c2055d08922aa0b5c15e90890156296416d870f019239c68d58f8e8e1f3b4c165803102d23d0c06f870f01fd278e4e58b6f09e6236a003cfd91eae3f447e180071eed1c9e39389e29cdf1a0425584ad0f320b62736c9cb120a2d8c2848c0e9cd713442698f1e9ccf116c0f584569ccb11ec9144e4980e60892372c6e50bb1356e83f867d1ab5375627784a70a96422a609c493182536f63c590f5223116262c481f48db7031c36d4d3f9baa049c756426986ca09a46de484f909e46c44bf80f714c52f5e3198dae9793087413987a4974b01342d68ca4916707240ea802a8db7110423186da9133226484f80f901ee298244cc8f7113203f4459486790ce2ffa4c3c48d09f615ca474c2ad23d118ae0d181c30ba91216074811e82cb03b40b243d589ca1212030c58117ad0016595905b016e02f41f686f10a32145c272867f0cea19ec340868907aa2f2403086010c5618240028e4920620d042658177057e0e8c24288e916de313c5048ba5132a40348a148e9930e129c73488e8930f2d8c61289f51736261c2499142890b411c64086a080c32f2428b8519024212149518c1109ca1a041ea806121321a445678b651256132c5ea83a31cca2e7226fc6891a7d1216639848500c230a425384e507aa152c26f86811cd224ac5ea8e669cd31a5c5764e67a3d62f0a732c48d080d39268e284ca9793416c595847d0ed6146461d8bc921311c5608a871498f71cac63d437385860dca2eac2610ba93916212915c850f11a414349ed804a27b2010c59b0041389e235927e9c2b10fc91c4cb38cd232ca2e3c6d30b8d173635c85cc8c5f016c3174de58642480a6dbc6b91f35369606190129b2300bc8274d6b825e3e5a6a9c1251ded34de2688ede9447183c511462b8c0618aa5e2c05b1789270e16189c28d2b11a434a4cb9818a456a61ac461186927b600c89ec8ff7006465c44c189821fea14bc60d052d34b61c7925090fb2cac22d48398c0211fc8e5479781a236d213fd2251072200a086c0d104fd041e0bc810c81df43cc8a3920f1b2100e602a817f22c1001e01c80071d3500e60d1805121b61ba401c80ef1c66070c1108f90800f068c0288743232216ec0098fb9228e1d2413181b903d21e5c7e58451000e3e4411280cd0c82041c5844797834601443a191910b7621f439d8059071646ec7198797246921f60d180510e8646442dd807700f621f474d8fcb0bbe3f440098fb91a3b012c1c8845107991e5e0978ed51e2e00f406e86dc800f16ec91d90db0dd21e5c00380ef1a391e5e2dd923b0e8646443cb8d1d844238ca681c53b209933e613885ff206d1e9633987a499c7338c7fd83fd07f20fd47244ce39f06338c20183ff1ca1338e7fb84051c8933169398fc09983145465ac6cd0af532ce338867f0cee14ba32bc6a10cae484a322c27b0c3e191263fc60f20750b9e1a382e698f728140014bc78a323b6a5a7c68723d92c8628a84c8962b464c5dd811e954b14544578bbb232603ac26448af915e1322527c5891ab528760fd8b2e940b185490d49e18d0e49b2477c4a3097d0b9e34b810905cd233e30a903a9163183c81648958d12433210bc6d3042d209e8b781e68aaf31b463a861b18e50e9e03b805301864a6a0e1c1a300ae090c01c80770e760e9c89586df0dba155c15881c28b2b16442ca823e8ff318043d1c2710c751e0e36a91cc817302e44138b5111de13dc5e3476981b2067a3b1d1651add04ae084812a8eab089439ac27303fd1cbe16a86750d6d1cae303921a80bf181402f472793b213ec27789e08e17119424d470380760ed47ce80828df73d2c7a782e11df5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x458c1e0861114e2117c024882f228a026c05b843b20e5246648e84b31231224625488910722151284ac3072512029c0d4804d07221e9c54a84ed13150f168f383c50d4d41be8b183c1228a078c4175063819601aa148c2910ca916ce862845883c307842d990f714e20f1c4ba4b278a7643424fccb2705ad224625489f90e3913ae44784eb1121406e4cd83bf1521269e8268022924f4a2451e80a681f3249c07c89a69eff2fbc5c7880d16a539de1be8fd89283149c6bf48a98532183c56d42d191520b444a041d183b6074256dc25715363dfa2d9d2070b6607d433f815495972b7c56d8add09662b2a593c681164d310e35e8c429ceb031c73b4e69819a39d249cc68f1cd1074649c81d08f071ae43c14e858d9e42524f6c02713d912161788484875312ac1d443e98d820fa412b43138352418a101c3130405019602b80649b37014c6cd47d589021f52412c25f1049174609485d080bb05f402e4ba38192406a5cfc0d120dd2be60948e8489671a4c2594a9195220b6a461c6d1174502ce18d90d7016523065cf811a8a0b230427585051185230646084f915f1446633986e4a20f183c44a507b9656115a807c21f060d32061d68b8e8517095c145823e963b048c44b4af5875e0eb446f45078bbe141a566ce6f07524332350c3af075a2bd22e7c095009d14362e78acc8a0f141c15b869d061207ec84d82fc8a0f401c2868c81163a141c05986a0963b41ec350c6a10b9f13d42808bd28a0f320435084f50a02141c2e78bd28a1b401c35384f50a1a241a581c1d905b5141e58e900f09ea141c8088b028f331e6416d4b2797aa25d2580cbcd021223d2190c32113a5092e18d8681095a12ac1254ac999021a8a0f2cb0120222ca20e8cac9099607940e84ab9823612b426444fd864229621e2c3c509fa13c455c4afb82ae00aa55ecafb157a404459350f581f622fa1d3c18108ea0e9a592c15d1649433616d81d913a5431600e809a81e3055c54a817701e202342bc837b245e212a0e8c1d11f0d0f8e0ed83e2a17f0eac5d850ab895a42aa85bc4b10a7d42ae0ee81cd0055428e5428022a13f02dc0ce509d8dc2399a4e6c3591399426e1758300a1333e1c3414d4d9342284403f8bb08b2b09bc2ca435f85fa0c041af8d4c85d70adc17582d6a11713247c383c30999022e22d853f011612c27a7c2bf1e9e0d0a83cc50d16c937f615f83591bfa20b259ec2c316790c167cc83048bef0d6418785f6954f3f445538b40a0d7426c0cc50619cde1322827c2951efe347a7f4cfe901323a5a823c31b240540868038b8a959b2b345ac4a9f8c6218cc05f45d7a042175c54f4aef86c62ab47d685d7a042175c577502195e60d1c55641af835e36ba80bd1c10479310e63f86891885173e28b85ce89e713cc0954d5987463562803d0070d45404e05a819c9ff702dc0cb4e97a1fe132425688468887110c74b8441087e3a4a74bcfb5088a3a5a221ce991f92110c7db4fe9a1fe132426684ad0956059c7f445718a9615c27fcc52509993fde7fc83cc9fd329441e64fcb9f32393a372c67d0d021b92168c8a905a10a3e14f828e9cfb034c050482f905e39f23e5c82f0f9512c641784b09cdf20bc73748b3905e22ca38ac82f0e2920e64178838852320bc14845cf905e173a2d9c82f0b650c36417830c867720bc19d47a7905e1e9a65bc82f196d3b064178ec0851f20bc1474325905e0c927b5c82f1ed5274e41789d2970320bc5c04a95905e2a520c2c82f0309275641789d4947b20bc51e4a91905e2a42185c82f061530ae4178c2a92eb20bc4ba4939905e24e247dc82f11f524ae417892a8f3320bc3cc42c5905e0b127cec82f220d34ae4178d2a8feb20bc3fa428d905e0a327cdc82f23a53e2e4179060852720bc14940bf905e02fa015c82f00553e1e41790169f0718348e648a981fa03e44544f7d8762232a7a7cf9905fd2bf657e83069e53281439580209b17362c2a14f238c2a0ce25a8c68b203d264e4c98dcc954f2a9c5a84f218a161a8278fc6850bd906c61e181b09e0712042b24b7996ae09245bc4e6d905e12c4794802a836320bc1e68f7d02ba06c2125c82f0495278e4f18e6c9def18243644e7b905e42ac11584b09c1f0eec2634dff867e058a6f3c69d07e13766012822b02cd27064e091928967161425947d784c61f5a6ebc38707691e0e303878294e729cc35047e58fca0b5a6ccc6d32075310e1a9800285b31f9416c43e188ca0f825e2c52908652b2616c868109952ac6309903a954739ec791430781320c1a507c613002d26fe052806a933f379c78b499b89961a0416b48758afe0ebc2cf48598d321ada415c60f23992006225867d215d1a4673d8f208aa312a4606427f8d060d0481840b3864e048434484b5225e43ac77881d92112480c340867b0cea0af40dc84e50a2e14643488799178a001405981871bae026c6cc8801105621d442c85730ade16941f984010aa2152c6ff8dd904fe3712348c327240644bc34083a9030e3bc428c85170d2226fc6218baf141e2de44cf899b1c1d26fe778851921d644bc34083a9037226fc88f8bc2937f3bc428c8b8a8d230c9c901912f0d020ea40c38ef10a2e422477b868f0d222b245658aa3156226fc4aa848d23493bde84c8ef18fca44ba76fc2051b753b6e05e8368978f1a6c5e34ec98882) (ReplayFast.packedGroup 6 0xb6c82380ab03961b543eb445f88be383242cc1231e211d363a6849c856f07ec15b47d7847208f405a80bd1ed51e4e4cd80a28a0f17b410282b681570b6c0559097208e41a2055c0ab0f262d52055c5070fae1cd45c585070155092e12589e28faf028c05985250f2723cc0514783891a124c47347358d9e2162125c9cb120902ae1b5824b0155028e18d82db0436028a189c427064107c61859076814707c434580a305fb1b4c1a940a386360b6c4968a7d06361e4c17e81f10372076c0ec81cb03a60c4c5a18b4516a61e0c05188d516ba1b3c56083830e6a2afc221913b0fae2d7c7188e2d1c5604b46e04b5f9c96372c2228e5c96bb24b45aac1db0bd9235646a913d11a51e0e5a981db03a607c418d879303b2072c5a18b450f0641c405c831d8ac20c725a9c31b0f2629f429186cf15820e0c13783688faf2d4c5aa81271e223a043eb8f1a96ab3a6c7e187d71fb12d4e7bb81271e012d0e1e483cf0b7a09c45a14b4583e20c6c53e892d03b2074c1898b4519c50c4e59583ef235a32cc05e860106260bd25a2ca7d0f260c6c0f886b90d16148c3678ac107061aac5a2890307da0ae46b74b45863626521b4ca5906d124b618d892d05b52cee3048d1e925b1e4c2f284c103e23c9c2ef831b03b2072c0e98b451676401c4964b4587920f3c1c8860717ae2d0e52c82369677074c0e587930bca148c0f88a7d0636338c59585c51b5e3bf417a4a7d863629f255fcb45227a2d0a3c9d0eb0636064c3c9821503a61b3c18d8383039641f483b4967a01a2efc5fd835b189d246e7e18f4d1c65117e7b883fb1ee90c765548fd6840309c411b41f188be0c7489b831b12ce0c7410081d30bd6130417e820503e21834324863904da246a0f8c201063a13044cc81f092cf0c7410085eb0a450c7618e84bf063a08040c985eb0f2714743c9491b854218fc1b58b528f2742243c949039db60fba42dcfaf1e320b847bc47ff8ffe240c47a896712350806100845f86360b6a100c36b059608040ed845e8f272ee40a0445f957e216a1e2c45f086d0806100869f078a130455f85071e5a1e4a580c0b503312b1630883bd22010f161008ac503260c746ae83c4958b076c1008abf8d3e141c2f642fda112230215bc2b70d3a0bf415b869d21352aa65b48dbf16e105ce5ac8b7b169a05cc5b449f9806200bc00048618eaa0e0a125c20111e60c6c125485590c621541f98860935b468c16d424b849612fe10d82da849712fc36a84d9239a411c4d6824b099526b62d489150c2d26566628b0124b638c248ac3bb13f112fe05984bf120b245428484ef1209245648a84f7181d261612584c892d725ac71883f91c5925ae1fe92ae897f0c6c059852501f216c405984bf1f863d347199235043608441108e9b1eae3ddc7c889698346070c87244bfa08e36042e4868b097e092c34182b9202d23ce4b488f28ecb1d945c449698a2a29c2479cb67063e2b0436788f307060c7c53e48f3816641aa176c2ed18a123be33f83a0897f19fc16b420196760a8c25f892d063623bc25f85230daa03e42ef88f3056e1a7410081fb213523ce4608f1711e625a45e88109158923ce47988f692d325a40848b5e92d3485c57044bf8bca12fc4b4831f1e4e23041be87651e361d942f4896b130a04242fa8b5c930b17d4554496b91aa023c46944bf897e25a2479d217124112fe2f2837d0bd20c7c79388c111e625ac25f9217183512fe2f484a3130a485c25f8956930b17a40848f1b0c36485c62d496b932a26b2479c31f0bca3c9c46088f3157e2614084896a957f0df44218f1a935b29dc4804995a42e24624c2c5e514ee2f2a4b5c4b3157d23ce2f28a7711e525a64b588d912d22d848fd8b5492d72ff44b585e9242e305a4b5c9af17fa47ec2f49217123923be18d80b9130a23bc496c96b16c523be49689850a3e02e47e88493122a26545f088ef181d24b64c2892d135a30948fd8bfa930b147c4c2496b92d62d5c47788da9677064c59d4b5fa42e306259dcb3b16be2e2c2ef8bff242e31925b6c48d177d2d7e18e851d0a1603e25a9cfd91c663e447bb8e9b04c603248868d4485db0bb461c4b3ba0fa1b3c18e9167063a480c8564b01a4e20fcc7154add9db6159242dc0ab152503e62ab8e7681572cec07c80b3015602cc0c9885b16be2d4c2738b6c90b7216c67d84e91815216e42d8bdc81570c7456e80ab03262e0c6378c4b09263f4256ec0ab2251153668b8c20815702ac28c8ef0815702ac18e85b3223502ae5c285e90a360c742f282db037202ac2a68c6718ba21d45fa454d892630fa07ccb3b01f215342728a7081f32cec6398c7101f22e12560c69b056e3c2c367831f0402081484d40f981f221a46264aab875e197625e865d0b3d03e6367831f01f2235a538c31f130b1b3c46bc6b70b6719d416b40f98a2a16cc5fa8c1f01f242322d9c31f0a2a3c9c46085e90b660f2446b8ac116a62c045f38b8f075a3c3a2d9c5e5063e145479388c10d9e235c5608b53179a2c045f78cf707ba2d447888b2b07da104c0ca85b291af17941be85e9063e3c9c46088d7130a2d7c4818a711829235e53e8bab1556042446b8d1712352aae5558d1715b92eae78d8f150c823c1a53ec21505b526365d58c1514fa2dd24b3c4a312ce23bc25e83af11ad259e4b38c8d131929c61d78f388877)) (q (ReplayFast.packedGroup 6 0x28c5648557144231d45838b3e8397179405187ff0492072c564816513fa0acc19a8ac920420b6c0dc91cf0a9a2fda0e5cb030626164416d81cb0401092686b87ff02ca2c0c12485170a362a440e583370d9a1a2c887835b0c2d0cde05191b315c6268458883371861145e1248c6523ce2b8a1eac1b90f3d0d6e47f8320849309241ea816506b62a440dc86a08a0328c416d43d58ffe059428d835b849217b219ac5170fc909261ad87e50bca408416d81b9066a0f5428082490b490f5656391e717fd0d6e3ff81650a36408428b84e505b606e419ac3d50f3216920b2c60b0bd6182c2f4816516f6182c2f4833502ca318c2f28c4503b3124c321891318c1059619a81650c16028c1ad85e506fa0d8c16d81b903b2195c2b085f30bae1cde55487651fe917ce89e8bf3242e31a20f2c1e5158d0d6e30585e9066a0594051836307920b6c0dc85f30bd617941be892d0e6e318c6228abd17620d6c24887651fdd1cde39b91cf17091cde2d0913d0b02311c7bf8987176517ce30585eb0c16139419a82db18b206e42f4816501460d8c4e9873706fa17cc6318abd18b6263430d8d4d1d4117ce1be89d307920d8c4c88765170a3fbc7f185810be62d324e9c5d7236626462d085810b4a2aac640492d955e175a39bc5e50c150cd63ff833506a724b416d43358c160cd42f2835307da0b6c0dc860b0bca17a40b283c90d4228ac5bd46a18b4a44f439b4353814600a48098236866b433430587ff06a617a40b283c901461a2c0148597066a17944c286a1086212bc1d046a186c61394350813d04991a865c48b71155247d45a6435382ca182c2f480a30bae46cc2f286a0866b1b2c1a942b3961e2b84159833491ff009c21884b122ad195e72289d28c170b6c0e5823d0cae0b6c0ec81cb0ffe182c18988ff1379182e30580a313fa059432b82db03b20d8c47f89908c17195c2f1860b02ca3c824c8c1db0792178c81081cb137a445c10d824c8caf0b6c0e5823d01462b244fe82db03b640840b283630ffe24b41e4865712ce3fb47ef8799132124b60ec81cb0626080447fc59713a5080630382010c0123d61d583af175d1e661d683af1725195e0b2851c866b0cd4587442ba01a19421eac65715562e520b2c0a306c61ffc16d82d70d020af41ea8ef913fa1e641d4842b18b2059446b85611e923b8474f816b136110ae1d4892d22ae10ac3f043d587aa1f923ffc1f10ffd23ce3b28fb09183086c16a47ff94b21ffc53882d70cea230446ac6cd0d6d230605188f30ffe0d8c2608ac913fa3eb23ffd20309ca23cc051836314e23fec33685750af20b6c16b81b90396076c0ec8681057a057c2a087e91182148c2f285eb07de18ec46a83a316862b741b18a7d0b061ffc47a88fe91ab17ac2f2868b05b6076c0dc80a306c62354560899515bb175c3b288dd1ce63c9246ac363132a175c5a688d51ce60bcc74184451e39246656489fc91ff246447f4ac18d7232f2557d1b30d4346dc2bf859f101a0ebc3508aaf068e2c8a55fc9fd0aae3ec2548c6cd0e5d23ce47987e4951f3fb472083fb1fcd23ce53880a309ca145416d82d7133606e40ed82bd0746046c1b186a713fa160c47948f59556473c47a4a7d8b4a46ca539c5eb0a4929c6051819a86370c6c7204a398d1626b491a80d7016a1e4a4bac2b9083a25d2515c21b19c526f630189bd0c0124b6013892c93c70a9c86f498594720fba4b5c5571fb51e7e8e785a50f3e44f41d88bee925b10c48ab48bd84da22f248fc09f108d240e2b089029237158453989029227186c62d490594561502481cfd711af314c61d854b185120ae2a58b9c8f27095c30492588b0739cc78643c58d761b0435c80750b060f12383cf151f560b847ba431f87f63c4218dcfed08023f8215bc6bb151d093612680ab81560fdc2008fe4849b3f7c71c83fb1fb902ce01383ce81470c6c05980a305b6061c89b40b381460adc059831f030e09345668902849b028c0c780a301661b3c0c3831f056e147c126899b05b6406c52c82d71ffa19ec3c991cd03163274423876b042a2b741c140b3856e028c0c7851d0166149215bca71056d0b6679b8f2b1be90ade383831b10560b6405187070636061c0c7824b0bda0adc5818985194a246c810482b8b5a0b6a3ebd06107911c1e383831b152216343eb86c503b616ba3ebc7070636491c548802903b6017c3eb4707814613340c384c105b217b418d82b70e0e4082328cb87169612445b742d98146061c16c85eb10550b6616c86d3063e235a16cc6510da6179c48982d9120a1322489c0a30bce1944369818709820f244cc8f828ca31944051818710560c7c4cd8903831e147a415c0a3031e1492328c9130da60c6c051899b030e063c05c8999239a19441c1868b06a620ac00190890bc6240a489c5eb19c63c9c81040a38636028a482c6790956013446cc4df0799232e46c88cb09222342055ce3b07e638fa051c0a3016602ac0f8c0d5135902ae34580ab05fa07c2479c5a5123d1e4e581839113a5141e416835906d33e6417d41f185b61e4c58180a306d207c40ed850713a60e3c471902083e302cc29286d5032a0b6c793904714b2072c10a83831db607c21b4c2db01461b3c059821515820e0c1b488d691c725ac48d43698a2a2c041b447838f06244c24788e291cf2cac8d687da8157) (q (ReplayFast.packedGroup 6 0x6e4340867b246a2c8400b82050c2e0acc229845506b634440b38583117e3cf416f885b0a5a242489e890a83cb02ac0ed837d01462b241b18abe83b70b5c0b280ab219a007415d868100be0b6c0e981db03ca25d421881f1164226141e485f283e302ac5aa82da83cb074c15e897502ce21ea055ca5905ae059402f8189219a179415e80a306c6046c055838f0b96266c2608523133e07665648aec81570af408d85e50bbe19fc33a80a306c6017c0b2920305b6086c1028edf03b22b2405581e5159a1304291899f117907963458617221e15e428b40ab8146059456489fd24060af408d801d20420d8c0b3887b159a02ac2c184c111ee49f448641d98c6218cc7c541d1817a0d9a02fca59219a017c0b2802903b207c411e801d004e00a42de85a1086207420ecc5e30649074611b80b5123d05ce40c86f680bf017c0f885bd02e607441de81d903a20e8c28041d180be07c42de817303a217a40f281d998c631140ec8b7a83cb092405183631f4a09341cc820103e205cc02f85bd1336092405183631a2214fc0f283af0e6d0936126835b05ad09360f8817300be16f4124842503e2028c1b18561049a1cda124c17301462b244fe85e904920e8c19a424981462b244fe85d70bd246cc0b9899b06a6465a0b9c05f02ca05cc100838f1b1210720b9c0a300be2b242f289fd0dae0d8c3458173072201d480f841c82e717942c9801d0052266c0b983a1096209220b9c5e5084a092202fc1f100be08041c7899b02e6028c1b1839905aa07442f48313125a0a2c10080751bca074c89c8675147217a44cd851f16f60c6c5f6850312410a2e051805f07320e3c4cd81f1040205cc16a81d10bd20c4c6f2836300ea074c89c8675147200a4190872f0d8a2b6c127828a864324b41b184e511e60d8c1908aab07a90c4e0f8805f04020e3c4cd817305aa0c4c051836303e207442f4899b125a0b6c0dc821b0f3e2dec6228abd09f60c6a189c1f100be08041c7899b02e6028c16a81d10bd2185c1b1807506250b561cd80290c0218244c24173871e028c1b185e50a1614748108ac913fa259c7f6405f81460d8c16a807500be07c4345817303a217a419b87d70d5e480c5ef433785aa0d6c89c833686b71a04477433780be00a411e41d181462b241b189fd0bda155c0e883e30a4e03947f941738b2605cc10282da85ab07c416a85e50722266c1ce805f01460d8c19b913903a6379433d8675147202e428f8ce30bae1d947f9433783e20b542f285e90722266c205805f01460d8c19b835b073e093625f824c873f0d8c3b28b5916f642c47f183b1168d0d6e05185d7097e338a19bc2d50bd2017c30b80290bca0e444cd80a306c61a2c357910f086e24b425f80bd016e09344f181b9066e2dea16ac391073e07c402f80a3159227f41b182d50aae3fac7f78fe307e6194202fc01d004e00a40f881650b2e017c3008609046e02d405e809f108e159473641738b66176202fc4fd0bca0e4402f8173097e266c67182db03720d6a0b9c4bf0722017c27e84e50bca266c21880a306c624b4126817289fb0e4402f81f10bda0e442cb82d59336177c16a8edf05b50b5633a82d50a3a145a0f8c1f121990c960e98de5115107c60f8832508fe17941f7432583e20e3c4cd83990402028c1b18ac913fa0c94124405f83b6017a100c397219907c6051836303e213f403a82010c1a1532100c4fd03e2059430582010bca0df2100c5e90c9a2c0c48a83cf0052009c1ca8927040119366c4841d2199182e051836309fa01d40f8868b0dae2d44560902489fb07c427e868b05ae19ec089454d8c9a473227ec165219a109c5648425004e0df42a685e501460d8c4fe86d709fa47322a6c453108d13f633d88c10ea107c62a685eb03e10c96781853e83e315342f481f109fa2c0c16b86810cfe3be41e483a106490d1e5868b35068e2b6227ed2030a9a17a40f88165014613f458183c90fae3ff4737860b10f513f62a685e90bca195c4d681f10be613f416a8ce303721a845bd4657816a02dc31d460b9032059c37b853e8be71a0433f85f28a9b028c0f8854d06c601d434581128a2f1f5c28b45f3874243322a6c1650a9a028c36b8de507c60d8c0f880750d1617b436486170c6218cc0c245a18b2e26f2135c26b054d1536051852520c2039457784bf01460d8c48c8a8e83e315340f881651bca17ac866801d004e11ec2f2863b06fa02d4218891e8a9b0b6c86683910a2e43341c8899b0a39145e515902083e3433428b83911336028c05c8aef03e2338a28bd0cd072213f64cd851e87ab2ff44218bf886b72d645bd85a5227a0ec45c6416582ca13f43ff4165a40605921a9c3af066b46cc90591b68643390c7f184011fdd0c4e35791cc856746cc8cb85d710ea46da124c51d0a16158446b8ff083971e6447a8bea82cb072c2f585e70396059405183630ffe2c0c34582491b1e0d4c30683210d7601d4564841f1b6627f48a987508493028c3ff8165066a0acc81083c906c60c4c564824913fa0f543cc8d870d160b543408675202d0c4e0b281cb0d1611ba159c5e30395092656489fd0565072e3ff8b030492072c0ed8ac50641072e3ff816504920d4c19a80a303960c4c28d8a9103720cdc1ad8b7316ea29dc5bb435b95962cdc8088b10866f473c2d285a1170a0ebc2bf8bee8627) (ReplayFast.packedGroup 6 0x43fc48d435d83863ba2192c5611fae223473f80fb17b224a45f142978ce623ea141c4a50aad084e1be856111ae25aa0f9cf171c660b741368ed5090e037485e41af850607ec1098359035e1404187836b031e06541bc81f3246a44dc39e80e30032464c0af87a50996148c260839c83e70c3c109837905061a7416081fb035e065428085b1044a07cc42388be83e70c3c0c783590e1e079c81180192326057c3d284cb0a4613048e381f28507084c1ae81af0a020c3c0c7819506f202fc14185ed0d4248d439e804700320a5c8c9864f0f4a132c29184c106491a860d7821306ba065405f8501061e0de414185ed044a1a843a487bb090229d23a4c379061e08941ae835923511a862f686d50a4644b426f88b10d161a843d284ca8d431fec2364283842606bc1ac8501061e17b414186a122e10a0e10983590f5d084e18788a90a02084c15085ec842706bc36a9102835f1404292824b035e05a410987d50bda16c40fd81f3861e3ddc1ac835d06d60b741bc8f9104b607cc8a38749050648d489b8b4885073ddc7c8825b1c6608940648283048246a23eac30f05421b4c6bf92a90da60d6448f90ac84270c3c4968212835f421c280824b0a4a0c3c0d78525049641741f7841d21fe16564278ed4835f0c3c6bf869d03f617dc160892d06ba41dc2ca823f0c1242440d78681175217fc3ea85c50a8e1072496c30f11511406187869b058226b4280892c935b0c3c34d82c1040624b42e690768ecb15841be876515523f6a4d0c0e3099524b6187892c9337147436b8ab093273e6c12b48298cfa20a47c3490d8d763c8a10ecbc9043921c65b583dd18791f5e1e08d968963184c0eb8687209e45e4816415983ae13f430985df10e2413c486809303ee07e487c84b1120a08fc0ac858b0fae00aa1cccd11222e0fb41cc853e9323445c2098456931b1a6c3df48378782458c41b81dd105d17ce2f98d5b215641fa4c3c477107126162d3886c92fb318c4348b7a92eb268454380fd17d925be51e845a8faf182421882490fad259e25089aa927b27a407e893c8f7f1b343df4297852e116248fc38303160d7448f494394862912101c2bf06b2080a496c6cf21da10e248fc603017e0cec6f18eae922b2944265490d8ac2235c215824b0a4a402240ec18b017d10e640e843892173e644824909920e237468b88f891ff1a6c34288fb8cfa1a0484848f782ca482a47ac30b13bd09ae32b826a91e7183405f82971ccd10ae2158c4f16da2e1a477c22b0055112e8578f03089523b61898c6c8b3b23bc47688ef227a16744ee83ad13ad23be477920b142516760df859d14a6484c52245cf8786173a478c607215e10a412448efa4f6482c54548ed96fa0eb45da48e588463aba469ca6311972aac52348c18d723bda281c0930a051176038845c917f17dc50d88a8917b088410d8306915307ec34e8a1d0d4a464a423c609153e06ba22ec0970786013a213c3bb084e094422e4843a39e2a4a10ec36504390b0601282c103ee285a3ffd17104491f9602383ce812b025468347dfa32e3e9a124c2490c011cde8c08d908e5f1cdc33e872e8faf13b473647cd835208923cfc6070846115a3ccc0cd019238c239bc4290b7d1cbe2258f030f991b9611a8a94858f290408d82c7068506c60d890708d431eec10b862d032a32da345ccf11eb9194627e8c1a8c9f13f4327872d1835193e327805f0ca243bc34586a11b9a03f45ca46a1949247c4525468b9286264c4b74651a1de0e8c3ef90ef076223b2327d0ef1ab21a9a319c63308761a9a326c8e511e20eac469416595ea0592319c19309ea1a9a305c3ed132903be17080ee8be712ac70745d992f2142a2ebc05f199909fe893827e80cb00f403242eb85d60472077c26101dd16ce90a920b18d1168601388fa8b271b4c621430b87620eb45ac429385260c2c1c1454d947a42da27cc2bf21260d0a181d1f9060618646ee44f58a9a13e427a88dc8a9b41e44834517817a0d9227ec5df09490c4618884fc8877396c21d8b708a07006442342bd857e0d6432782bc83e31a74327823b204a07c480b450186b2286a27ec225097f04bc597443b89ea304220ec5611fae3f0c7e88e3307f62aa2078c2c518563e1c078802a87c70a5486a40d781ae095a1dec19506750e86249839f96e2123c5d3439da38e2d221cdc429089608bc3fc84811b150da658285d707ba46da1adc11f02810d4e214844b0cae399a19bc1a30386014219ac7db046e02f491441ad994206b2192c1cb1f7106be2c881ae8647303460441ad835a35e2190c67d0c010c6e4fd843a862729ec5c5430997a22fc41ee8b568397072c5bc40ab83ee07e411b405f8156422402f42df93d22e4c03f897c85b71e0c46542d59d523a446e58ea71d4a338474642bd86d20d0a15dce49017d0ace27a8c06849312043fc40ab8612017c19182491592028c055428b93961a9a126d0bf16f5092602f821921e1080605e81fe83cb2b2461481e5126107c605e86e483cb042457641db805216820e9c76b111905964668f7d11a502ae58d8b3f20222bb202fca5900be1a2c055846f05b6074c52d40ab94b243340ed805f0d1607942f486cd015612bc887920305ae185c33a84250d6e15d429f40ab80be05940c4805f03ca17a401381db01460d8c05581650236480c16d82d7108e)))) (q (q (ReplayFast.packedGroup 6 0x3da412f87b28f831e743ddc0d11d111dbe3a88f751cd21dbc7bd479d9eea3de42338751018202dc03b87bb1e0201540c0878f0eea1264222879c8f773dd47bc84670ea2030405b80b501aa48f47068f69005e01b440786f3088a1df47b78e690f67007c7bd47af9c1a00bc7ba84670ea243023c9ccf31ee11d463a880b70f261e766798f6e8f273dd4200876b81aa38323a8c0d508bd1d2679d87e31e011d160c3873c8e5f10a40534677861a029a1f1c3e31d0912e625c81768c271cbc00142d185a223344b280f7147516767fd866d017d01be30986790d7219bc33b867b0d76075c2ce83e900ea01bc12b8221043e13621f4c3e322690bde1f487450bce1a1c56082f710691d161f486871582026490482291f150fa62f48745117a0fa23a2c1d7201d0fa61f481890bce048417b809902d209043a287d709b2266c285889c8e8b16b494443e987d200a4013801d124d0fa60eb876b004a0264309845b0e9220543a8847708f64a241e08687060e0fa43a28a0f0af2130410f820b000d1dae04c861308b61d2440a8751084241446ec81768ea3063430986871b66443c2bb84ed1cf6073c8af47498bce0bdc40c80990d0e17a436b8c7b203e297c1e245a183be207c12885a08d233e6c5114633809e28322cec6870b5e1b04341444b959222621b9c5ad07910d4e2258690866714ec79742d9864a104c1f6802702360b6215dc4c5079d0a7e2948560851f0a3c15d400d8a4e00320c8c05f0d720642027c6b900be013c0c8c19301f1013e3c985f7094a0d64187819105ea0a7c4168203139a013c2fb805f02860d4c32b87cb06661dac46b842b1fa50d4e101830f06b2064417a805f009e20b40a186010cfa19c4573837308da1324199429f809e08bc22d80d10a790646101804f061e08bc416835906a618cc14f81911f9a39f474e8bc308823f4a14fc22f0406017c319829f139a013c2fb90350fb614f42ce8c648a7b181c73343538a9220b41ac83530c9e06463a4804f061e17dc4e6819086a720b42a4804f00be050c10188d70ed60cca0c8c19106a5141e49e89b8866726c44338a98832319f4338853f1bf9013e3ce87930ea220b428386d50c6a0c3c4e6805f046608bc1ac82030d7214f4597804f032202fc211842f014218cc46b8f591fa63e4c74e824306651e761c085068ea31d443c9c05f0d72061c07c475186b214f41028b2e8a7b141c36a8233105a37dc29e842f1216064405f45078ea20c3c1ac8383030e082c283475186b20c3c4168383051e10bc3a4cdf704162cba387c6a30d1e2d9227cc14509f1176628585d90d12133425586c900962e7c3e0468d87f61a820f1c6a30d1a2dfa0e7c1e3039e00aa385c0dd0f651a864fc806a8b9f016403d846b2229166612d8ee88477000c11d45959c5e38d42968dfa873706a402f81e686a7181c1cd83528acf118c21f879c85930cf4164450187e61c2a27fc719219e136c238894905c912c632b819e890f3b1c2b3444b9cd62a8a20ec4d71be50e8635e836300ea102c3a88369172d0e767fd83ee873313fc69f8129024a37aa185cb7b06162d32059c01901650d760918f30864b0fbc1f680b724bd0c2634d88d485db34b41f6428b9d2a37041fd8e98850b1b343428db71582027a0f9cbdb1d8907c614580aa83bb3e447ab81cd84b60d720acc8dd124a0f7448340ab815603e40e681dd1f2e179412589031afe0a5c87f8ed511323bbc34e82c10bc617946bf81590dae407c0f987f11eba34540f841f38ed208920eec1cd015603e40ee824b03e6240a0eec8ff1f2e132405c8ed5064a0a147e581dd1dde0bec8be8f90850b02e42ca41cd8a4a17940e680ab01f2149428f88ff0d360b0434284cb008e1cf4357843919fa0afc4b88a17194216645608ffc839b03e405585250a3e073434d82c111fe1a142658fcb05f6369c18089711386393c842917d050a1dac3d38224815702ac34f85251396084410581fb01f207347c881dd21fe1334209841c815702ac2f5824b0a4a240c0fd81f387323f0c87f83091daa250c47583dd124502ae05581f303f617b40fc80f90422082c102819b05da147c05c81dd1f210bb634d86851f960bb425490ff21f63bbc3578793118205d444842ed8ac20e74179924f15520e8417641f381f2082c1028307033502ae07c8211041602ac28f80b91f22066c0eeced51f960c9478b81f302f205fc7a28fad02b6297a055c1fb0bda1a6c10282110d1207dc07c80ab0d023e1c29781cd0b9e0774727833f1e9d0776254839d0ac22aec52b899515523f2c92740ab83f617b407c80ab12e215f426484cb09ca0e8c0ee439d8ac20b6c4468fd283bb167c4be8b331882384450041cd833603e60d784fd061e06bc343804f052e03e42f481cd0a4613040c788991da9073618781af0d0e013c14b80f9039a06544d040f98bd20c3c292824b0bbe179c0ac890301f2162c22541cd835e013c1ce81cd03ba16b4417439d861e08943438297099616a46b4404f8422013a0acc42b1fa1013e0d785e9061e013c29184c11daa1a9c2f484c10a4607e40fb830f1132063c2f3832521f208dc0ac82f7852a075c183404f835e0e740c7830f035e0e7425881f70416121c17782f70d0e08148b18639009e169c1e39098809f013c4174487861e06bc73c839d83f617a418785250496) (ReplayFast.packedGroup 6 0x380c6b48f6d1ed2097492140af815a02ba040c02f1d7a017470681291eee02b46a08d430af21b240408f6f015f012c22a8253013d020601781751e763af402e8e0d02523ddc2ba8f7902fa15a4018803b08be037c03c8f71070e032c232806d1e0a203c6cd86f304b210fc39c877d1f363dcc24f847b0c3e3dea02eccc3005d00ee0178121246a3af4706803b1ede04840918f011f323cec6a0811d1a860a5c2008b2b1a623dcc23e8f790a8e14b45b4403b824235046a18ebd024604a47808f770306047414b9055082500be01d8f6f005e3c0409080ad01c610d4706402f805e00ec7b78e89018e04840568d411a8604748c98f991d7a009406d80e91e7600dc067816b025a3dc402c81b51c1a04a47bb81c70a4614942ba85791ef201740be8f73046e0be47b68267041a02042fe80ae846f1a941bc8cd0838f464c0138019023a1aac21c89c3100a169c55283ce836b048405680e2825b3af474481211f323cec0b5919301b600ec7b78d0f16563de402e8f7281a710f41e4402f80763dbc09080ad01c600ba022c0c712ee020a017ce0d0ed600ec7b782250b5a013470680451d1204840568d411a863af40918f0101a63dc4232802f087a110416283cc805f00bc90686eb2256031c041880f02d22bda069c38f03060aec0694045824202b46a08d4301c6383422f8225080a0e3c5d28f77098a3af40918f010306034a01dce89018e0484056844500760fcc2008f711c1a086c39e82211e9600747b482430f161bc437e8f7b0e96097c8de403b9d1201140968e0d088a00ec09080cf029a203c375856922561fdc0b485b8825b01147068f691d121ddc22286f90ee21de43ca878b050e09047a58f7b035233e413882391ee617bc91c40d3a0aa0fb2022ce8901a60074022812d1e9506ae2368f00825b111401d80c7024208847b4878b0df21bfc3ad877d050e3dec3788f7108ca04b46eb84991eee12d42b4851e81a70484056873c819f11a42338f7b17023de2060c4450e05020603b8237038e09047bd808104ca4622056c1ab1ef2033c05b80b51f363a2475e80d30e5202b4120827f1e7605f40da823702d6037c66740ad81a61be405a80b71f363a2406a8e0d005e02b47ba80c11b1a3b240428f6f1ee610f491440d39d7a02d405b8f9b1d12035470680cf0ea21bb46d2812302523c040c18f76815b06ac06786810a52150406780ad02d203b41a0815e815b3dd40d58f79019e1d440688e8901aa3834056856b1eee034c0c18f01082a40f41788f3a882b1ddc39442f181aa38343a8827f086a1e6a0c1c0e908d9034e0d58f79019e05f40c081831e763c047b682f122a902b606a80d11d1206ac7bc80d3015a1e743d78f710a723dca069c0c11eea1d440d58f7908ce034474480d51c1a03647b48625082a3dbc06785550bfe3c042428f6d04ba034a312c7770f0d17fe0d58f79016e136c3c94415888a21143fb42c587223dca0d5c0cf0cfe19d46a08d4301aa38342ff84151ede02dc05a8d2b1ed23e6c74480d51c1a1d447ba8625087a11047b9839106663cec0d587370f3506ae06780b50482090c7a581ab009a0b1411b46258ea23694375912b005e03048bb808304fe1cdc79d4415816e02d47cd8e8901aa38347ba84151e7618943f6873782d63af2312c0d51c1a033c33f86751a82350c2ffc12113823c0421ac1231d79105605a80b71f363a247ba844501aa38343a8827f0f2a45dc37a876b0eda15d482f86350a52105213fc0cf0cfe19d434080b51a82090413f44158e023dca069ce0d005e01dc3a880c11e09033e3dd80d51c1a10547bb873701a63dbc06780b7016a34ac7b480d51c1a10547bb87511eea36948bb86e90de60904121876d0efa3d2c64890371ef617bc2ff8e151ee5034e06780b7016a34ac7b480d51c1a1d443b780d322ed033e05b80cf016a34ac7b480d51c1a1d447ba843d088211147b98f6f1f0a17bc21a8f7b08d2097c320876f1b4a1ba43c686248edf035470684150ed73ddc39bc1291d7910d67ba8441086a3dca20ac0cf016e1bda067c0b71a82350c06784151ee204141f7911920a9105605a80b71eea3de47cd8e8901aa383401780d91ed21d443b78f73082a12443b58f7b04be3d9c7ba84451ede3da4069c24104863d2c02680d2882b1dbc7b980b5016e3dd47cd8e8901aa383406c8f6908ce1cdc12082431e9633e481b8f7b0bde097c320841519aa1dea39bc0b5016e3e6c74480d51c1a1d4439b87948edf3dd406c8f69016a02dc7cd8e8901aa38342338751071611043b78ec90df21bd4889876d1d62152c20b476f9eea11043a880b50482090c7a590370bde10643bb8770819f3de40678f7101a23a2406a85390f5e3dca29cc0d51c1a00bc29c8f7508ce1d44407876b9eea10d621e8445086a0e447b745399ef61f5c03b80591eea119c3a880c104be39a43bc87750dda1e3c64c80d503023cec7068f011b4a04847cc40d38b5a0e6a067cf751ef21f0429c8f73072e1dac74480cf01a638347b4825f0ede3dec3bc84350dda11443ea476b9ef21f043b585391ee61f5c3a8876f0ef21dde3768d908a733dd423387b30eee0fac89585390faf03647b445399eea09747b680d11d121f5c29c8f6e8faf1c043fb85290a5a05a46ff8f3a8fab05347b747b38ea23dd40608499088210fc7448f6f01a6)) (q (ReplayFast.packedGroup 6 0x38342028467005e3af4018806b0de61df424c843d0dde1d6491490ff07922cac7b884fd09a21442022c0c3252900160588e0d008a016c0268ebd000a037c79d80dd1e0200bc2d680c10f3609041cd40c19c1a01347ba8d411a86117c202838f174a3ddc1f68f9922aa131438a405b80b602c675e800501ba3c0402280ad025e038a02dc4391c1a3af400280dd1e02004406d8f75018e00dc01780ad1f3a01a437486eb219e44ac8c28f73058a11dc23c8f711ef20f84268846d1eed001602280051eea3af401b802f015a03047bb80e902a6016c706827f1b4a1e6c21e86eb048242e408080ff096a0b2c058843904ce0a9c1e484fd0bd210ac0c988da816316b4058405b81d22cac02d41ef87221224819405b9eea01140608f7701d2054c75e8037005e3dc40f7843d05d20404386871702921e1402d8f7909a215ac287405b87223af41999029150a3cec294922502f6016c7b642e983de10f4022804701d20e4425a83ca83df3dd47b8846501823ddc0748153018e3af401b802f01061be437f87110efa040462f849882a70fe40a7cb2b1ee103a60608f77008a3dd40638ebd006e00bc7b9844101061be437f87110efa04040748e0d029e0fe427d8f71208a088400f8f690c823dea0a7c045005e3af401b8f751eee3dcc22080e91c1a011c25a80c701061bfc3be846300fa12642738db11ee20e3c68240e9880a09fa060cf75018e3af401b802f018238340748f7322ea4612074c0c11c1a01140028f75018e3af401b807d005e2cac7b8845f0d1a09fc3cd86e90dd610f41208719029242e408084b501d2054c7bc82e51e0204cc2368f99004a14ac0758f3b02fa053c2a08331066a268a0a9c02f018e01f45958f710d1a1bcc3be8465072215d41748635090903a62488b8881832bc4022c0051eea3af401b807d005e3dbc3f687f71c1a1be4388804507e60ffc7b88f7701d22cac0808459096a04b409e8782808b3dd47b787f70df21c4401787ed1c1a3af401b80451eee030425a80e901fe054c7b8812d027a147a0a9c7f70df21d6c88986f5088a01dc02c838700260edc36c81bd227903a675e80dd01be1d22060c7f70df21c4406380370182004408040458fee1be438880c70976337c00880c0800b3dd40638ebd006e00bc0028f77008a3dbc1ff84bb0fee030437c801103dd01160028f770c7e3dd40638ebd006e01141c780e91ee6110423180830dfe1df424e85e30ad634647bc40e9808a178c88b4045800a3ddc31f8f75018e3af401b807d005e3dc41fc8465008a10f42208f73072203a4199847320523cec264852902a6383421a868c82a70e4402383ca81d33dd47b88f7707f203a47bc4005800a18fc7ba80c71d7a00dc03e81531ee22cac7b9844108c6020c37a86ff0eda1df424e8af10ad22cac7b98f75005e3dbc22c87010a5215847bc854b027a23820a9c63f1eea3af401b846502a63dbc22283f30089054e57880058c7e3dd40638ebd006e00bc70687ed1ede00146d2827f0dd21bcc21e84410efa3dcc5958f7108ca127c2b481531ef218d481484859e7614a421a4153818e119424f802f09fe3c0423680e702a500167ba802f1c1a1fb47b7863f018e35046a1845f16560e3c7b98c35230a110437f877d093a15a420985c90b8617841c7851d0a4a13140028682887338347a5802f0a6a3da219ace65066910d675e816b01be1ba40a48151015a05f40bd8f791eda11e44254153888210f40638ebd1e7605ac06f8037005e350c2b4848d086a38343cd806b04821ba437581492172200c07f843902663ddc25b856b0a6205440a9817b19fd10e605691930332006443d4435825e02046b5441581ba136c2ac82e4825b04b41c78415008e0f3c2ef8412882b3dd4096838f16563dcc1a88e0d01963af40188569005e10548228ca90ef110560968f75071e2cac7b98351036a1bc47bd841320b602f4056863f0c823da420a8435079213f42ee8bc2886b21f430a82a70bca28d220ac38f0096377a1a8c43d08820f2c0258e88836b0e3c82d847d1ef211845958f7308263dd470680cb1d7a00c42b4802f015a35046a18f77080a01ac5b286f309a61df478085c90b8612644e0843d088206246da8e88825b06d47b785691eea04b4706813d0a46179419242f1980a156c2b341b59ede3dd42b482f106a206247b78f751eee0ffc75e84bb16563dcc21f81b516810d467b78f751eee0ffc75e84bb005e233217ccf6f1eea15a4178c12d1c190bae7bb83ff1d7a12ec017818911990ba623c8f2f245610f474480c709310b16595845e850f05e4017871902921e3c63c917b04b20d4416e833106c23db213fcda50186355211cc481017d08de2b08529005e383460286e90eda1c044d48f72838f134c6868f78825b00bc60286f30efa159c09641b59d1e1162096cb2b1ee503a62688b64819f00bc2b0888d1ef1020602f80f9023901767fc85268077359439e402f9eea00ec0178121015a35046a1805d1c1a02043f48ebd0032048c8c98f008103350c6a080ad024200bc01d8253205d0176392870922a500ee01d8f7108ca00bc09080ad1a82350c0ba8ebd1e760174706845f024604a40188f011eee02040cf80cf015e03a408e829708720ba2074c121023a0bac07c40cf824205f47bc846d01d6242c2b040af9c1a01e46a08d43015e) (q (ReplayFast.packedGroup 6 0x198a041c03b007b3dc40568f01013e00f426d84d71ef23ddc09e870502d248d40028e88807b027c04d8ebd1e0203740078f731ee20e2c235805900f602c475880a50e360fac8958e27083214a42f7803d1ef214b479d80c102d205d474480370106031404486dd1ed209040d08d0a8183058400c904101fd00f605687cb1ee2003c7b9838b08d63c0404d80b107ce029438d83eb0832161471387210cce3ac404f8ebd01ba016403d8f7b0c4216dc10d8f4b007a1b740d280c105c63cea060c059001e3dcc03d8ebd01ba0e2c01e86dd034211ac1f584190bde389c29480ad01823db40bf80e701d206742ba80ff9eea0fe47bb40e99d7a00f485c912b005e05a40ba80ff1d1206ec04440e786d60d54198816702c600643a240c1867e286a052cf011d7a00bc05240b19d7a00bc3b39059014b043c08390c905ba3cec7598f6c813f3c047b8800f1ee63af40178e0d0062029422f809f1d610296706809b1e023dc426d84d71ef23ddc22f85751d7a00c40078f731ee20e2c235802f1eea032c03586e90de6433c3b6877d202a389c20c80a5093502be0078f7308d600bc60280cb0dd21bcc6d4876d0efa38543808f5f014b186c29491591ef5026e780809b1ee9027e3b3919120b21bcc4df8a26813710f40078f73015a110421f8e891ede012c3cb91c5021a05a479d824f02f23af406e8f71001e3dcc04d871b21e643642e7815104b214b47bc8f9b09023dec12f80e8813705e475e800f1ee63dc4235805900f600bc51384d71eee2bc4706845f006201ac05782870dd101260b48eac80871f3c20b401387d60a7c380400f9eea053c017800f1ede010c7068c050de61df437490cf0dda032c029809b1d120124009809f1e0211b402d80191e7601e4052817d1ef211e437b40a588ca003c7b780ad222a096405f847b1ef6187c12f85011ed210f48da409f88ca012404e802f001e3dbc0218e0d180a1ba438c86ed0196014c05682e51ef215d431a830d1e76096403c81792229027675e80db01ba06aa021c09b1d1201240568043207d026e75e80c10092016c78081351ef23af406e800f1ede00bc7ba814f07e6119417284db0e46464469d400f80923af4017800f1d122cac7b88f75000a031c0b58f3b15e2383422f86a10dd2016c78084ff026a3de202dc0e708d9003e7ba80ad08a24714025809d07220f2c68e859b096a3af402d8e0d006205a45958f71048200bc1fd80cb00d61bac85c86df0202036c00781cf038a3d2a02dcaf1009302c4744805b0086026c0248f6f08a207ba024c09f00923de475e8f77074612ec2668f750ad60bac5f1409f813602c4744805b008601247bc8f771d7a00bc056809d08a213347ba8f6f07fe15ac25d809f0a1e134c09690431e01027e2b5846707fe010c056809d087a3af43bf87810e321de46a984991e0203346a88f68813701247bc8f771ee213447ba815316c9016e0248f790816016c7ba40499d7a02c47448f77005e027c21e84511eea3dbc0248e0d180a1bac3998ded1ee20be411b4049813e02c47448049013211447b78f75087a3ddc75e8d4301363dc46f68757219e3afc780812f0102412204dc09f01623a24024809908a2114c1198f3b072e3dbc7bb8f7507fe10f403c80ad1a82350c817812f1e0201540bc82210de23da44128f7a809302c4744809f08a213347b780ad1d7a08cc79d80df087a3dd4024809b02d200bc7bb8cdf0e2e1d7c6f6814e80933af47bb84bb007e0ffc0178043009238347a58c050dd61ccc85c83b90f5206fc4e8409f88f23af41198f3b01be02c47448f77005e02b41338f6f022e028404f8b0902d200747068cdf0ba210cc38680a50a52342208bc0ad022e007413f8a84822f099c7b7847308f23af41198f3b01be02c47448f77005e02b46a08d43013a05a466f870d02920b1421b89ed1e6614a40a880a502f205ec57c8f011eda383468d8116858b02b413fc2290619099e23c80b11d1202b46a091c51f0a23042bb8564846702c474480ad04ce3de429d823302d217ec0b18019004e026c1178d0284673dd47bb80b11d12099c7bc84790a7648ac7b78ebd015a02fc017827f1e02037466f870d219e3afc7b88623046605d40b1427f81623a241338f7902ea3a2a133c0b11d1205d413380b11d12102c7ba805b1eee3af439284511ede133425d83ff12c9099e0588e8908163dd402d80431eee15ac2338ebd005e02b40b48725087a11447b7803f09760ffc13384990ef2444c879875b0f0234dc6a983b50a263dc47808385159211dc6d18de712560d7a133cf7501623a240b4840b00b6454c127c0cd01d3093c7b4405b9c1a032c02d40c382ea3a22058cebd0162030679d816b000902c620580c101623de429d8b2b1ee211e47ba800502d23a2c2af80e91e01030659580c0807702b4097803a81833dc47bb8ebd005e3dd4002816902d63cec0608f0101d218d47bc856b018503a675e802f1a8215a40618f790a7615dc2fd80271e5e2b0482640c388ca060420a40c19d164124869904281633834061805b9eee3dcc75e8e0d006200bc0568f75080a15ac233806b0dd21bbc37990cf0f1a1d643be8499087a02c402d8f6f1a6e3dc470e91170bde16c42e28f7b017e09647c040b1a19e15ac7b9802f08ee11ec7b88f7b09a20f942db86a30a21016e7bb8f750ad6) (ReplayFast.packedGroup 6 0x2e636785eb00d61adc33886730e6a051c05c84c917c62d64096cbfd18262fe46ea88f117b102e62f4806b0172053c5ac40b98bd6420436787350d6e19cc096806b0bd2051c05c818721fe131c2b084131ffa0d6c821815107ba2aa418e84d71e3105467e18fc509a63c4205cc0b921fe131c2098ffd023605441ee85611f863f1427b888c82a3158446e8aa923ed02e605c8aa7029f2fb44068b9482932e444068be8828f1b3c35b86730992063c33a82d70326213a035c14701fa03ec0358989030e241a035c4b5028e03ec07e86cf0d6e19d416b85e90292061c0354149896a25b468b8974828f1b3c35b867505ae29bc2f48a471a2e2a1a09ac6cf11021ada096c6cf0d6e19d416b9081145e19cc096895d01fa1324563412d8d9e1adc33a82d7210228bc33984c9030e43d45634117945203f44ab41158e5a13f428684e5184621e460d411380be2a5a083c04d0bad0096012908b016502ae34d869f062e17a405586bf0d6d029630480a48207017c1974101862e03fe02f81f0812f025c85140ed87260aea074c0ed0591039e02782bc81bf1854213400b8c62002a06dc0332339033e3408322818b047478640c3815e2dea060cafb181102be2f480ae81631c3c5c540af9716177c0f140ad861e3f3a052d213075a15f4181409f852a0dac101882d0bee27341ac830f05ea0e0c68f86d502ea03440cc8311094a0484117837d0482155c7ad8f951f6209745d182111c6d027676986b51de9026e66d8112812f00644d34091937227a4283881a81170b4431e83dd115902268ef926b07562d9201dc58d0b5d006602f801920e2183404584568033006401d86d101120eec25483c10362184c306805f0c5e022c84e4089803200ec3688613012210a404486e10a79024630680970136025c01d86d1003202442f386130c1a399c1e780b7005215942a6409b8096116a04bc05f011502460128b24811700ec3688661004502263068429100208d4045833a807700ec21484210c1a20f4148403b8c1a1aec364860d08b619ac2df80190c1a034473340198c1a022401d82990032095c04887cb0ca9006600c860d04a2116a01dc0190da2026c04c86d30122067200cc2990032109430688b3012e095a00cc089084a1084306802500323b04425828d0122095c2d5803b0da2159201dc0190d762d3c01d40898112358c29f84af0136025e04b88ee8137183422d4089845e017c011408380be28b2035c9091241016e44c80008093026425c403f805200740f3403d95d62b9430d8ae880772364424402f9b3e38da009c1210171003e7118842800b3dd40078f73000a3dbc01e8e0d005e100460282f10dd21bac2b4876d00261c046df8f78800b3af401e8e0d006200ec0078f73005e02b46a1838f0826416c3788f75017a118423e8f7b01963de401f8f77036a10142b5806b014a42d446886f302d218fc32081870efa00147b484991d120a9c2f285df06a2012c7f4822b01e2176201fc03b071e416c37884131a82350c04e803f030604cc08e829720a900fe01d847d1ef200f47068f7501963dec2308ebd0062003c7b9807b005e3c040c0803f1ed2097c8ce403f807611f47bc8f01030200f470680cb1ef602f4029800f1ee601ec75e802f007e1ba43768719029249843858f6d05ba0de47598361040e3cea01fc03d1c1a032c75e8031005e01a201ec03d1eee00ec01f838f015a011c39e812f1e02071c75e80dd001e3dcc7ba846300f600bc00f82211ef63da412f80cd034e06040bf8f791eda11f4425403f9d7a3dbc01f800f1ee60e247ba843f007a3ddc25d83ff076a1d741ef802f00b623345a0812f08b23c0406e804919bd016e266803d801e3af401780ad027a2bc491a8e890886116402f8005115605a40b580fd1e76237c2a889a08077016c7b8800f1ee63af40178f7500763ac48c886f3010638340189062807700f401d845e80b73dd47b8809b1eee00f402d809f208638341fe8ebd0062133c26a800f1ee60e2c235805900f600bc06580a500d6139c37486eb219e42e480a80af023e036c36c8089020502be7b8809b1eee00f402d809f208638341fe800f1ee600bc75e8031019601ac37490cf202a16c4375912b0eda11ac05284f109a23de40578f6f015a06640ce838b1a82350c08a908101623a243cb804b087a11543f48e270832380c10b85290bde084a058cf71001e3dcc75e8e7508823cec8138e26813f3dc404d8f7700b600f40078f7308d635046a185691eea0fe40528e0d025e047414b809e814b003c7b98ebd005e00c406582f100d63dbc379877d093210f422087971d11027e2648f77001e3af401780ad032e04747cc882d21023c9c79d8545113213ac16981470a09026e02d803d015a350c09980810b39016e01e800f1ee63af4017816901063834018809f08da04cc04e805b01d63cec04d85751ef23dd422f817d0a5a032c569409f810638340b4803d1ee23ddc1fe84d11ef2027c00c919303123dc40028e891eea012c0578f6e813f3dc47bb84d11ef2020c706803d1a82350c04f8189023a0a5c18484c90981027e7b88f7707fa027c01e80eb1d7a00c40b4800f1ee63dc41c5805900f600bc0028e8902ea3cec7ba80df019602bc0358f6f0dd20e4c36c81a10055027e0b48561000a030c482409b920a033a044c587055e))))) (q (q (q (ReplayFast.packedGroup 6 0x30b42778c06812b0254272803d166217940428c3317b2026e270920a812b2b2461d4085810a30ec8f88c06810b17ac02f8095187612d453c80850fa648444ff81b921de0ec457e8ba0812b025402f8a78812b30e45b483af0b4a06e40df89ff013602545d09217014a30da04dce59131d02561838279220a30b46db9217186d02165ec898f14f203f46e68c3a8103017c0d7407ba216168a00bc0170d461a3c42e4079860209cc17f407783ae027a00bcf350fa2222c040801700f2205c3f380770bd6415c4434079810a01ec03c4085810a05dc19f822b02ae021403d809b0d7a3aec050868518f604c403b9289124e02540238307045e0d043b49065065a033c0a2828b0ec9033e19686af06b50286098845a81371af404d407b81420bdc397807b10ee3c4c44140a18d76026e329809a80f3219403c807b0a6e42844054085810a1b2c04c809b90de20ec7d48886810b1a1446080a1010a1b2200bc09b1b6e005c050c07b00ee1af435d87b70142137466440a1a1ba1eda04dc017224e1eda00bc05f002d0206040818f0102222c05180a102a2026c3d683388137054404d803d0146146c27286d502e23c8c08d80ce82e301e403b90530f85054686187b682371a14123910f011242943dc408981f60222067c07900ee414c3e340a18102222c01e851b0a2a028c03c80770fde02843da409b807a028c28a851b00f201dc04d87ef0f6a063c050c9c70f91026e01e80a30a36026c050818f0f89028601e851b0146026c050818f0f55028603b83d30141005e1238016814300f427280fb214a1a1436a808923be213442988330c22443a04dc07900ee414c3ee81708103026c040888b00be028403d8b1f10b9028642687f3019e1fcc05087b90fb2210436786bd048e40ea050c0a110c9033e3de8808814300f428c807900f63bcc58f883e8137020442f8851094e01e403d853681030204445408580be091a040c05f048e1aec19c405d895a12a4255822d045e140c015403f817a2392006c12100ba17ac29285eb024200fc02e85e7139a1af4369808103324174843800d01a2137c0428ffd023609b2042c5eb246644943f5843311c6110c04240818bd606842f389cd0da6164c63d83c901ca3ee456481ca80bb17ac090803f0d7a273402e8195031e179c2b482a10da60dac31f85e30102183430786490142026c369812105da0474067826d0aea008c2418292819f038c39e89a121f6006c067409b9432112c1e48ec51da63b640008ecf100e11a4222874c8103225432a844b013501760c786d30c0622542f5844b02a100fe150805d007e180c36983bd0ca900fe02e803f0d72048407c403f824217ac040800d007e03540718ff8801b112c00640818bd61b4c02e86b90c06063c09081a10d910176090818300ba136407c405d824217ac02e80810d12112c66d408180ba17ac2f390210242060c26c85e305421b4c1b5863f034e0654040826d034a15d43cc88b105e6493c233817b05da26540f5828b00ee06ac12c82890e96487c18f8de883570a844798cf10d16437a0bdc44b11364adc1e4902b08fe05ea040c4d90101069e090818309b2069c040826c834f048453941a59d8a3c1c0918e1880bb04842f5818309b2178c2f382a10da6063c08e826d0a4e017426f816119e21a2c430403f807e068634481a0807f179c81087fd09b2178c15086d31c061834307803f10c200a4678860a807f00fc345860a8343142c4a041838436048491a8a2301aa1cf400d823c82fb145455c82d91e6105ee3068654810b2b245a54043818e1104021808482f32bc417941678bea31ca0b1c1a904ad05863698c7e81af48d406b873c82a708ac001415199b63374364414f899a011c6154149927230a201ec329007904b602b9018817316b4691406b87da104c919403d8bd6017c01e9081145e00f403588b50bd202e401e86cf14de291c09686b70ce219cc39a8a87032629fc24984ef101a304c52a8a9311e239fc2b0900880d700f405c806b0e6a42045378a47024204241ee84f705b23bb2096c05f152e00f62f5803d00d602e40a7812d17122f3c2f48c17075e15fc6e18885180647bc4f9890d173104b601e85eb0d9e2e242f4814f02a202e435b86710ce61cd40a9819317c604b40a44153817200f42f58b890bd221d42f5803d18c5053e0a786cf0f6105460a786cf0d6e19cc26382a300d63b520a7c5eb029e00f42f48c62829f00f40359081029e17ac0a88885139105462cd86cf0d6e19bc79186cf0d6e19cc26483c8807b053c01e4025804a3ff201ec5e9210200f41d180b924162b8a01ec6cf0d6e19cc840814f159e00f45718aad1a2e054201ec14f0d9e4204567863f01721adc3398735155a0f7401e84e902a3131c563403d9f8646b4473803d1fb1053e03591e4828f0fb41f78029040102e605c87350bd630746248c6b16fe04d6277886881731b3c35b8673099202e439a8c1d17e61f640c989248173017c39a8a8c80d71b3c35b867505ae01ac39a8147147e01ac36786b70cea0b5c39a8135028e297405c84e90bd22aac5404147826a01ac39a8147030e269407e8bf2828f04d40358735124a03ec5f940b980d61b3c35b86730e6a02e42648bca81731b3c35b867505ae1cd40358a6701fa03ec4c18187120101ae36780b900d61adc33984c917a5) (ReplayFast.packedGroup 6 0x13a404742e38c1a1b4c10942d98cf61ae438f40f1878603c20d7c2bf0d7a06bc41042d79f763ed42968f3e85a717941f642d199c6023a164c3c9009a02cc30a896e858b26044aa89db1265041e90588a2803f007c08342bd803e3fda05cc01f017106b600f81ac8577007c3b14297803e0a5a159c01f11810abe00f82fc8543007c2974293803e2b02148c01f11850a3600f8f288517007c92c4289803e1caa143c01f18f509fe00f8d8e84ef007c2374273803e40c2133c01f203d094600f8e16849f007c94e4247803e40b211ec01f243506ce00f81b2846f007c8e04233803e33d2116c01f1ad1084e00f86c8840f007c341420191ea023a0f7c01f12e6175a0f5c995011d079e36089911aed078e284808e832b07ec34e82bf09f105361d6808e80cf259c033413f891e023a09cc3af011d04b6302883681f3007c50240cf8a3e00f2060c58b10da16342c783c70181007e0678d7b011e007c1fc83ff1aea05346b9401f803e088c07c801f044604f46bf40cf8446007a057c3ff011d00e61fc808e803f04b4057808f003e0ff42028d9c803f02bc0478039019e1b0c363865519460fe41ff8c9b003e325a057c13f015e04b601c80cf0d861b1c0828654815f04b46d086890d0a14742ba80ae825b023c05783fb1b5a15d4344808f07f616d46d640af825a00e406786c30d8e19543428689011e04140ca80af027244720cac12d027f1a143448ca7191e04e609f8522825b1b0c272857b217501b649780fb17f900e6047806d03c6033c34386650d0a1a240f58ca3190e033412d8195192e0f2421e81e7044a320c2f681a30b6243944b4873b0e86451c8598c7707d646444a883d1193604b464f846507f20e2c2e78e2708320f9c65385530bde32ac29182770272324c01c8c7c83cf07ac871419583d6438c0f58ca307e6326c34386850bda171465784690b620ffc653806d019a078c64380cf0d12089464181e7032a31f40c08cab0aea412a0f5c06d03c6033c3438685222207ac6a781ef1b2636b42f685b11af608640f38d2f1a02439c86d86e92342048c67241ef83d607bc6ce83fd1b5a080410c8d7a84031a1c34285ed0b62078c6a780cf222201b43448d2f21ce436c37491a10242148a0f7c6870d120f240f18d4f00da1b1c1c78951109245a46658d2f0b6225a20f5c06d03c61a1c344840107f607ac6a38d49079225445d2801f087a32fc6908d5704be19046de41eb87f610040f582191ae61a245d28d7483d701b412d84050802078c06786870d0a08942f681eb0402349c6998951003e343c0f38cbb1a7234d46778cd308d2060473841eb8b620fec2028401019e4444342868921ce436c37491a1024207ac2918d9483d704843428689029a148c6d0414d8d121a1c1e486c703d501b60f180cf0d0e1a143448d67191634f4888806d0dd2436c047840107f6357c6b08ba5003e17b46928d6d1f4501b6067814d00da00c466b414d819e05346af86870d121b1c1fd83c91ac207ae4a8887c83c7078c0f585cb041e07ba100cd291a5d07be057808e83d7083c64741e78d0a1a2409c852283c71a1c78f41cf87ee023a067c0cf039e1b1c59581e310fa254422b41e38d0e1a241e4821f1ae6023c10f84011af5073e10f8d75043e023c1fd8d7a81f31a145de40cf843e088464740c398c2186c63140b198aa244c62b40af9af60fec6ba409580be03e2047c1cf16fe030c04a8b85016217ac0478b88812b078c117805f148e02bc5bd81e315e60ab490583a3019e012404a830a819f017c52380b112da033c8ee88dd185e2d620f1c0af16f6078c02f8a4683c72b444ec41cf8bca02c20e5cb2b1072164465941c7862e07c204bc019012e008c20f855e838b458c28e41bb865200320dac319167900ee1df803a836312ac3a0414583f6051418241af845620a208ac6a70a1a017c351868f14de06bc4fb86a7022a139427a843b0312193c116908a835f1a8c34787d30ca106ae67e83c48307060c325412d8cd21a1c6dd4017802e04b20d3c017234d036e00b80da8073005c01c4065802e01920d2c0172339068600b90ca8333005c34a4195802e4a120c8c0171959060e00b86dc82fb005c88a4015802e00520bdc017227d05c600b90a68237005c85440cf92da03dc3a3822f15e502961e18f868143145401e409580ba132a042cb69019e30ec05280cf1876179461980a1019e30ec196809502362cc40428bd90a32301c1ee815180d63f0a08dc0cf1876028401e8519180e345c5ec40a1814230ec067c0950d4d028602f890f180e02845ec84a3019e2cc4194803d0bca003428f8c3318721a4c1ee809509c612cc0848c3703222b52067cbd9010a02962f48c30814302840528c2d180e017c48783290bca00346198c391826124c61b86b901f22b54084811d1e2902860508ee2814b145406740a19662017c53c80a50a2a30b405085e90bca040461986b9182630da050c515185a124c598890f180e1a1456a810905ce13cc585898f023a028463d86b31e2902860508c2c814b18fc02f8a79180e1a144878095019e30b40558ad5014a042417384f30be62c2c4c78c311e5204743588f16819f17942f88c0718660f74487809515aa04240be40a5985a30e4050c09515062e8204ac09518620acc7434095812a243c27b8c06812b02541598c3b1776)) (q (ReplayFast.packedGroup 6 0x8c47c541858d7a091c128808d07d202143408343068a0bf41aa919506bd030e35e8213011a000c78480c307f2077c20a84810641030e40e86d7011a000c40e81fd030a0bfc11a838100561594061438194a21d843f5823c85ff0f9c1fb841483fb056c1748415046a24541fb89d4814f050c8bf815a812f1604789841107562d6c1c6408d814e02340ad83c3022a08bc182858101e2025a053c22f07860454046815b03fa0c140a1901d0b0217e420580a706a1089e33184a706810236046809902ed02361e1808d022a08bc1828581012f476c1a8408d82ee025c049808d044e0fa417f4227818602141f388ee812f0e04113809706a20cec1a08485082a26a404244858786045425082e9066a139c7234381812e0cec11783810609112e1a081491c010e061a88411163e0d02113c22f02b6025c1a88305086a1b9c1a04097845e025c14386d7050e089c0c5838106f619dc84a4445860a10ee1dd8283198d0f0e1e1822f0bce16c41418cc706090d661aa849106750c3621d8fc883bf056c20b4097845e054c04b85a103be249a185c0b7130d039e0c980ad861a112c0c7830b015a0ef41ac80e723c607621acc30d08961212186c44b06e90c2e056844b00be0c342228359063a039c1854359888a1d1a056c44b0daa122c05683590911121622284848917112c02f848b05f112362f1840689171114241448980be111417c84858e8e0d32241d1e503b10a6e14d82ce8617479418544739f7a073c7e3416582ca1932231cdd3039e3b42225c03d09ca1794194844508963b3c04e83f308023b441928dd288970ca422285e5007a13942098ed1013a0fec5788dd2888b063c225844508c6017c427446f827241b2236c2f901fa0c62231c51b0079117e08a84539d6e0be2228d2150229112e0508445831e017c17c8193088a0ef2224c2f9088b03dc18c443f9d323e3c1218f5488773f4c2968f428873050c20a443785d2132221ac33b0a960d021efc05f07be0e4e1c98eb7072d10ce1c985e70863053408a442f829a1132215c2e904ad10a61ff8416880f482c1dd408f880e023a204c409011d0f661ec808e87af0f5c04743db87b6023a1f9c3f3011d109e24a808e87f70fec04743fd87fa023a200c401011d100e201808e874b0e9404744258926023a1fac3f5011d1016202808e884313dc04743dd87ba023a20fc4ef011d02162a08084882f150c04244158a8a02121ffc42901090fe6217808487ef10c404243e98aba02120aec15d0109056e0ad808487cf12bc04243bf8d760212021c46300850b6635e82d8807f181c01f41bb80be06ea0d8c3bf036106d634d81b4801b017c00641658b3605921e9cdb902290ec64b181d886ef26ac1de437580be0be2191c08f160a0da48cb886b23650abe406808e853b17d408a429b855a0aac191421780be00620a5c48d011d043690a8304817702ec086814b02ce44c205dc10d0296059c05d86d106ee067a086c291021a017c11783d2821b0a440b3860f0219052e0b391330296059c3078217021b404c84f810d045e06e418285e704d3473c08a4217845e052c52c83d2812f08bc04b80a68297059c14886d10177183c13440758b8e028c14d86d30c1e02ec883827703260ef4006837500ea27946f183a9029502ee05d86d30c1e085a0b3c2af05361b4c30786550c32179c0b38114842f0fa410940bb8176085c1938b01042e0c9c14e905d0d21008e19d85e7060a045400c83b10b02023c01184ef0add0ec62a4862f0761008e909838c8033179c18281150032158401189470e250f4e30783d301320f9c00c85610046116a1f3c3d307cb0d341f0c04905f10f7e909808e87a7179c18283d1822a0d440a69214879f112404243cb8bbe04521e2ceb702290f0e2ef83ba822b045463242df822a0b7a1dec1151261052608a814882cf04540b3405b822a016a048c11501210eee08a8c6c8773045447643b3822a0eca1dbc11519d50c4e08a8312876b045421543b1822a235a0fec11503f90ebe08a8888875b045453643ab822a2ad21cbc11513b90e4e08a8a52871b04545cd4383822a29821b6c11513d10d8608a8a0886bf045459f4355822a31d21a8c11517850d3608a8b1a86830454614433b822a314a19ac11517fd0cce08a89ce865f045458b4323822a2a7218fc11515fd0c7608a8960863304544d84311822a27d2186c115129d0c2e08a895a804304540108be518c90c1608a8c72826b04d404740f58d2e0aac644836f059e06f40e0834f069a03d41b88281060a021487f84e506050c162538571163e198c245838d03410c0e434808e85ff089c05f42fd822a288217cc11515310bc608a842b1fa90bae19f9132818713b404240b1818602c2174c4a901090a5e35e82bf040d039e18780e6835702dc35e81aa847b14841684161a1f6021205dc0bb02c103c630a823d04564a241dd80f084f719e414b42578a7e0212073c19301cd058e38e8084823709ec1b6410d8fea264a06bc3ab011d02ee0c381630d820a5412b809301ae058c360829522f2095c049830704821e2426c877300ae096c35d86b906d60dd408680750ea610dc05d90e90e62046a0b1c21b09b21aec35c81d706ea01d4832808f02c6347442a4163852a01d435d86c10d721af40b18627131602f43d39289086d046e230811a85cb) (q (ReplayFast.packedGroup 6 0x2061878080815b177c01d4081886a0a7c7e9400f8076177c007407b9c663ee40e78fc2801f0c3c00780810a4a092c6c0400f801a00ec0fd830f00ea1a7459e807b00be0a5417c8115001e06e43ff84bf068a33fc1a6407b801608a414780df116501d608a82fd00be114a02dc5e30077003401d807505fa016c2f3803a80b7017c08a83bb15a20be201dc0e7007601ec02d837d05060ed4292824b2015016e292805a80f70c9c01d807b0bda00341e091630c2241ec10d81b280f7039c01d828306fa0c9c178405b80f6003201dc03b0c0a016a01dc00d00761ae46cc40a78aca019a03dc5f30bd900ee01d800d025a17b2033c3ff085500ee01d83ed00ce01ec0c98067076a00ec1f6807b064e0eec1a083dd1f8101ee056852504960ed41dc8ffe80cf179c08a83bb0afe003403a83de807700342cb803b00ce06c403d8601014e1fe403a824f03b5029e31685ec80f7003401d859700ce06c402d406791ce0fbc185805b8c0617b201dc39114d2003601d80e7001a0cec212833519da15ca006c03b06aa059c033805b00060dd4006836d01860c7a006c375001a016c01d80fb05fd003602f82f9001a00ec187806700b6000c14d405b80be00ec006807b00760034193805b00760d54033852101ca33a4171407b864e213a02dc03b06aa059c31c805f001a0be4193805f00760d540b38067109e016c072883105bd019e0068251007500361aa85e3045a0eec1e9803b06aa00341de819300760d542f3811500be019c1c1816706da06fc285851d1ead019e03d850b00cd01ee1aa803b001a064c1de406786aa179c0ae8114807701ec0538113028600ec03d80a7076e1d1c033832e82d733b40aec1390cb9029e1af803b066a029c1ba831910fe0d320aac28106e1029e03d806701e900ee01d80a706be01ec19a835101ea00641a6805f05f223a41de8155060a0acc0c486d682ab395c08a85df03e9029e053814380760d7c07ace1105f900860538115004206fc17e4021a2960082053c05f07c20086010834c807701ec1aa4021804200ea048c3ff0c0e10a420a867d049101ee07a807b066a0cec2f38ced0cba045203dc33501ea017c03d80a7075901ee07a807b1cb21d1c18c80fb03120ef203dc5e7022a03d403d82c70286024419941438bce045436882b3021902462f3814280f703d402f8e5900f60c740df80190121050e93d81148187179c06140f5866a179c09c811481830ffc3fc40bb87f610047768d0f1dcd01062488a830ae20102046c41f0ae5000e060808d0005027e7028efb02463ae204bc3fb10b23b4203bc4551a3a012c0ba8415079a0a7c1c7804c809f0b5c2008594809b0c342ca83fb1f8a3d042968fbe808716b4021804d00be1b1430a8bc7104d010e2d68043009a0e6a021c205036a07243d3845a806f17dc1018167009e0a0c18280770539008e00c80e700be08bc17c8019013e00640b38355060a023418c833b06d609040ec824523c60ef40118037022a16241d184250c86191c8ee82cd0c3a2e8c19a840900830ba44bc4037860a1604115859f0746053409c8351066a1174417402382ce111200cc06700320a440208115045e0c142c080bb011a090418c833b02d60ba401182b90f420554115814302ba00ac2fc816d02de0e142058037008647fc12b401980ce1af400c827f045e085a00cc019028608bc182882306a10066117830500ce02ec02081150d7a1e8492082f901ea441c00c809681eb019c04680bb0f420be41a182a9048e0b3a033c22f030605240b58355060a076402f8341011a0ebc1af83190082045417c91e3077a019c07a833a8307010408a835f060a17d41418cb1032905ae02f8041022a023417c8335048e04e440d404186ea010425a85e702d5010604683190bce08bc18281af066a0d5416e80fd23ba2edc72c82b120ce197c32d81b900820e8c2c4835f075e0eec14192050b8219141c48182835f0b2c1bd833482d70cd402f82f9045e0d5418282cb02d606bc0faca77077505ae1bd808d05f20c6419a81d905560d0411783050906322422481b920de0ef41a8837f0896129c208857d203a07d40b590fc86ff1af417489e113561b5a1bdc08d05f20ec418c4251864e02b2123c46d0669091615581d88463466418241b387760df4141820508e600ba0c2c1851b8a1014751418580720ff46e4415783660892070cfb71c62073c7e040c3881e0452060c2c70c0a00ee35e80c1048e030c01d833501c2050c0c240c1818208c41af8e1106a903062f382c6814f0b94836403b858e029c0dc808d018216bc1e3916310f6023416380a7037200ec06085af078e055c12883050bce177c21d40c18cfe0302053c05f0d7a091412380e10286030c21a853314fe029c1d64245858e179c118835f048a0d52190c1bf06e90bfe0c383bc858f017c163424584fa0912163c45f0461094611a802a847b0fa42bd40218d8a023430380208463023417e422d8bce0d520c2c4352335030e0ad80c281c3061404686bd042608c4416836b00063c2411a80c302d20cc41bd8187045a0dfc1a182c70cfe1804318848103fe10d478c8f931f5e3d1c42d80e104ba462a118c08d000610b423b837b030e0d0c372868114a21d8448a823c830b3c2440e40c38d7a084c061818504621a041a1826f1f1508c62bb808483fb) (ReplayFast.packedGroup 6 0x7e00f8003007a146402c83a3014622d41e0927b1241019e93d891c803f000c01e8519006e179402c84c501422c04578800b05b6218c35585e9003e33c40ff85b9044901862f4800280b3000c01e851900b200dc050908680b3000c2f2803d0d6a016201dc3ef03d500de00186cf007a1ad401d903b0a32062c01b89a104421cf417a8761067e2aea02ecfbd1faa0fcc7e34037800600f401b86b50bca016617681ea808334440f5403b806e19e42654037800600f428c803706721ad40c580e309b100de00185a90bca00f435586b50d8213141d180a30a32062c04a80e3023a00dc45a803b00b20a541058379008224840df810680831bec45c913d117500ee001803d0a321b0404a85a90bca1aac35a84c501461b3c0f781d504aa17344678fcf057a05dc19e81ac806f000c01e85190d6a1b3c3608095023a062c07180a10b52179420986ab098a028c01d803705e601dc0208dc11ba638b4063846500ba027c0f781c90b9a3f3c07481ac80bb000c06e803d0d561ad40dc805906f2082c739800500ca05fc13082e107ae05ea02cc0030d9e055c4304041800600f426286cf09b240ec0bb8b9f00ed00ee6f4803b1e1e100478a403b9bd200de00185e50826025c179402382b60d0a010c873122d00667158fbb1e1e3a4c1d38fbc802b38a47d683fd08063e9c2098fa4801f1794001400da00240241fe8e5e801717ac001c0150676017c005800f0006006418c834d05f2003403f8a3305d1002e00a800f00160f0c17b8351069a0cec2f38355001a002c007813f03c20be41e191d51b2e01bc1d18ab1089a01f42bc8e96802b15a4005800f001a00541a89145105241fc0eb81c4802b052c0468340801f020403085e70017002c010800f086a005408a859f06820cec20f91c28017002c020400f80be003c00581150726053401d85a4801f002c08a800f0bc60eec1578350801f00840058115001a0ed41a8814d055e485422383bb060a102c304800e8043008c0068021006e002c36883450c1e016414c82b7220d01660068021006e1ae48834037804209dc17e830506ea002c08a8351029a2042011c0210bc6008402f8023001610cc2038114804733fc1a6805f05f20f1400180190016008408a8397029a1232010c0030042006403080808043017c17c802303120ef40058015022a0d041a883550842053401040238016020408a800d06320ac41d78351069a0d540a6914b06de01fc09f811b02aa06f40e0834b05d210342234021827e023a005c07500420d0418c8003003200dc005833b1b9e0d32005c05f00060034005801905f20ba4011811480170dd4001835f06de0d0401b833b083e000c1a683af06be0164120800b0c7e0d2c1a4856f06e215cc2a7842702e1016608a800d05d2008e19582fc801700341df8037022a0164011800b0609016600180370dae233c006403786ea00dc01080750006006418c8a33069900de03a800d00be0be4001802100320ba41a6807f0631008601083748047019c0538481007d005601b82c706ea01d400a82cb07c900561dc85e30006005403a81150dae0acc182834106a20cec8f58022802b003401b82c700ea0624001835f00ba0ee402c801501320dbc5ea83a902ee0d14495814480b3000c48c836303ca040c0624015801a00dc0c4805d077204541a884cb07460d041eb83db0626000c1af83bd06ea02b402c85e306aa04fc8a581bd03821d1c07980150f220dbc90a8643069218a202ec00d006e0b1c03a8fe9098a4a240068075006e04541a8805d029a0432056c037058e0d32040c00306bd01fe00682ad059e03dc1bb406181ea0d5202dc25d019a173a020c43106a100ee17e8321022900de03a803700060dbc1af40378006016402f82f9006e0d7c1a083b906320f6c1eb85e306920d2c08a83551c4606f40e081550562068201bc00300320d32011c00d00170ba4030400381ce0d04001843500b60cec1aa84250101000e01d800d0006002c182802307460f04228402382c20032001c023000600ec2ef807e80470034174818703d9003e21590750ac9000e01d83cb00b6000c1a883b5029a11342d2807d242a06e459d8304800700ec00680030017002c053400380be0be4001800d05d20c142c085f9069a102c21c91088007003c01d805f001a00dc17c8041045e02b40018023037241cc3898115074608c2001c305001a05240018a4f022a1604122822680070c1400181b904d20c6c00640ad8816003401d8037008208bc18280ad0186293c7898114818700340dc81a91f0e4384182800d136a0452056c6151801010602d834106760d541a88041001900de02f805b007600340568115006e0cec17c834106aa0bf420f842513e20c14005856d086a029a01bc0ad022a000c01b407f822a00de02d835105fa0d6418c807f085d003e01d869d001e00dc319400f801e030c30483050c2a00ec2ef83d0818700ec02d85df022a017c0618a970766452c19740c3801e017c01d85df022a037c1d680c314fd037e06f80c31d6e0c4206fcb0d081e0d82061c00d084a107c54180810a9210d421582e906a2113c2654081883e15b2007c05b001e0ed401d869d001a02041df82e9018610ac841856520ea0a2a061c00d00760c3c040869d018607ec59e80df1352058a06fc18702bd030e04083bf0129)))) (q (q (ReplayFast.packedGroup 6 0x2dc03940338006007c01581e900a601447aa8e3100660894045851b0a3207ac06c8045033901ce7db82a7013e18240e5405380a204f4045402b800a08440018f550116014428c80851c62014c355820b0bca17a47c78799211e1ba4375876d225601cc7e081eb01660f248b9843d0f163a640258d1d005603b47e48385072a11ac20c8a9b0bde07e414b823e80e735f48d68b2b028e0a847ea8fc903f202a4177825f1c363c540bf8faa80a3000c2f28fd100a201cc04a8e3080e7007c0288211000a086c7aa807305ba0fbc1f681d1004e047c38340738006014403585eb0146029c7ea82631dd2104c7db85e90442027c7c7807303863a62053c47f0c7501ce045807307da16f40e582531611028e05e83ee813f02c409c83d480a3000c7e8808b1f820ff41fa8e311f6e01442f48211043634740028f551f92028c04f826f1f55028e00f8fd107fa38c404580a305ba04bc1b3870681473f441fe8e3104423e3c002808b0b321cfc82c8085025e3c5476984d7021d027e1c5812f1e2a0194769405180063f441fe8e310bd6088474c8f8f0116086c7aa8211000a096c0d181c31dd201447ea8271003e0b7431d81d1025e1c1a045c00301163f44007809f1f820ff41fa8e311f6e48d407182211d3217ac108821b0cae3e3c0028f55066e3f5204fc00f013e0c94718409f801e022c7e880958806104c7db408b803e021402f8ed3012a027c7fd800f07de022c7e0409f800617a40018085012a028c7db81650bca027c0f5821b014d027e88b8d11013e1162053c0a3010a02547db8165251248d4110843f114d028e04a8ed315e238c4018804580062bc471881691afa021435785e9079210f405080451d31028622a8212813f05d404f40958006003c04a8fc10a2a139404280a107ba15cc48840a1810a15cc47e409580062cac28a80851a22074c7e94085812a0214179409f861a105a042c003012a38c46be81211f32464c08e8ed301d60b0c34d8129040e3f440428515130a0402042c0030d3635f41618207012a048428f8575010a0c3459580e10b4e02ca04ac09505ba048489b9235042208847aa8e99000a07347c74095800603540908095023a44dc91a873d01c63c547aa8ed3003a00b47db8055024a03747e885751fa6060404f82d31f81027e1c38471042208840028f8f1432068c12d81a0813308440024095803e04847cb4093884a215a024c3fb1ec5002600185eb00be29fc0308c451c46026405083a300c231146288a7f013e01241cf927b141606e404a80930c8e09e400480a2812b02841d18061188a29fc93d8a0b012a2c3411780a3a42a313204ac003013e0264050806114fe3114628804919e23e1c77c83a3073e007c0018917012a304459a82e708122b6404381c680930e8c2d281bf141603c40248b0c8143007c6288b350142384450540a1800631440308c450132027c617809525120e7c5d3814d0cb1027e0308be3188a04e400185e52416312204cca7f132e026404080fd10620b9460840998132026e00f819a8133000c2f28c490bd2000c28c809b1889025604a8907083e245a04ac42103c63042047c01f146d023600f80030a2a33047fd924481071efc001408197a6019c5f1807f800604d42f58bfc80cf019c5e9800300be298c563807f0bd20cb45f685e517e60f744ed89eb01020abc5ca40818006007c36680f90c2a26441b187de80ff23e4210812a80cf000c02f807f1776179418b85eb17fa298c03388f880ff000c5f185eb17a604d45fe4067803e03dc3368ffb0c760fbc76981f3044200da01ec3170005007e001801f01ce019c5f1803d09ca0c0c00f800b17fa019e001803d01ce1394030807f20da04e40338c4480ff039c608816b1835019e00f806700be01844ba9141183501f62098ecf08023b4a03bcf511c0a10047aa40759da63b5c688803680df04e490540678006063c0c3801f019d016609c84c2809b2b4449040379ba60fec768401f80060ca4001803d00b2003c20980370a320284367801f0b9a019c46789e11ffa417457886e30fc210ac813804c80cf0f8c001401f800600dc01e80a30a32007c033806f0bd601fc45289b701ee24ea037c003007a146403785eb114901be0018037014602840dd89c913e6281c4db84f31275019e001801f0bca019c2f4800300b20e8c01e85190142139403788a3113e22841ee8425011d01be001803d00b200dc0518519014201bc50089b3138a24d427989ee80df0e8c037920b140501be212811d02f1019e001801f006e00f428c807f114e01f407b893e803f000c02c83a3006e00f40518519003e080c2f485eb00fe019c03a88b5118a103c490406780ee01bc03388b480ff000c01e851919ba025203bc99d129a103c4af4075800617a401e80590bca104c01b80a30142139403a8077084a265a03bc003007a146403b407d800600f40518519014229fc21280779afa025200fc0030bd2000c00f81bb007a028c02c85e5082600dc28c80a100ee01f403f8083151229ac1ee8109023a3c4203fc07f15be26742798c1680ff276c44280f712b101f653f8ad713b6310203bc003007a007c35580a300b2179420984c5006e02842728075132e10946be8fc103de3d5449b83dd058a251203ac07501ee3b4c7688885084a21c46084075860629fa037c0f7152d) (q (ReplayFast.packedGroup 6 0x3a6c7388e330442086c0ee4015800e05b400d806100be062400a81410046086c1088005004a3eb476a8f171eae267c0328095074a045a012c0af005500560c48061001e04bc08f8027004a005403d402383120484003816d0036050410d8211000a008c7dc8f0f1ea23e9417081a30baa0b9404a402381f2032433a800702da006c05e8061016645cc1e487e50af600a424085bd0419006e011801b02e613240158071042204d43d2407180720fec719401b800e22bc00d84c9028219cc04181268037001c0b68023001e01ac0a784c90ce6020c0b1801b033e0534015402380e2008c0158405015e003c035800708c202dc7d98e2d01c608841088121025e3b442648f8d000a1e9478880dd019a096c0b6819102fe3e9a038c02300561014007806b000e0b740b688af1e2238b41088f9e8047003c0a840158312041c0aa8025002a38b42018fb2802b0fd41fe8e2a800f003c01580230436084400a83ef001e002c3d18006802b00ac007800b0f4600e4057800f00460844002821b04420054097807101aa0484030884b011a01ac65283f11d9e3e947878f51070a0192046c14d04c205347888fc71da23e34170817f08d205ea011c0231c6610041fd8fb920563f0a011c0af080a00e4715902b1c59007e18082fb057e039a00ac00f07de005400f8565032e026c030800f00be014c0b7812d00060b4400680ab03fe02cc08e822504da06a43d3802103bd007e00a800f07de018407c81730192047433a808d031a15ec6c180350046007c07181a104da0512046c00f07de00540b980d102a607fc030805f01ca3e6c06c80d5044a0b441649022802b03dc02f80ab011a064c007811d017e035400a40bf832e02fa046c0610016017c35e808d02b607c408e81ad0252014a0d6c02b035a422c16d812d04d9056e0ab81730106360c33a815b023506b60fe801a811b023404d41a99a26003c00ac26d028a00520d3cb2b1a22095a0bdc0cd034d05367d380391f59009e0b9817b07da009c1ad40d181a205320d0c1a90342101401c8e3a835338fc7f283fd1fd9068672083fb1fcd0536168821b00c2053411a8d13003d0536168822300560844005837d00e6001c01c8fb280e70df41f980af013e4012014c0f9204e08f200dc029003601ca079c2e5083e2f8a00fc01f01e63f9c7f683f31fc103ce0798fe507ea3f7a079c0af00723f72068c06122e5003600680d11caa00e473040d1880a0fec80140b58a960022001c0d5005202dc82d82d10036003c03083cd01b2034405a810101e605340fb82c1000608920a6c0d501b22a6c3e640b581aa00a405b814d20b60b4400d8061079a044c05a40f7a48a055a05ac129115e002c007865701aa03440d080d9016e02d454d81a9036e089407b80a3046e0ba46c181570136099c143823b0c0e180420581ad02d62c7c0b341ad87320d4c483414d81aa02dc014806122e6416c16840ed805206b4076814d00c245cc00d818d03121cf416841ad81f201848b980290192003c11182d1029b03e40a641ab9eca0ff47b0414d9a3215ea0a1c14302720532021c47d07e240ac91940038086000a00fc01f0645068600f81aa833f007c1b4419d803e145a0cdc01f05d5065e00f8ab6815702ac0014195996a000a0c9c01f14bd063e00f84b08317007c10e4187850a000a0c1c98d000505ee00f839c82f3007c1d041738612000a0b8c01f04d505be00f876882db007c0e8416b803e0d1a0b3c01f1609058e00f909e82c3007c7fd415f803e40e20abccc10005055658a800282a7007c336414d803e46ca0a4c01f236d051600f88968287007c8cb413f9b6e000a09ac01f1ad504b600f8f968257007c67e4129803e158a093c01f1031046e00f894a822b25c40014113a432000a087c01f1909043600f9084820f007c82441038a36000a080c6b1000503e6366800281ef1ab400140f58d56000a079c6a9000503c634d800281db1a6400140eb803e2cb2074c01f1651039e00f836481cb007c0cb40e1803e231a06fc01f1191033e35a800281931adc00140c5803e2a82061c01f166d030600f8b388173007c59a40ad8d5e000a054c5190005029e28a8002813b00ac111800300561ad4001801f014e3b2c6ed80c900560c5c1968ef5023a3ad4093820f0bca3b0c04e849703a23b72053c21f00550276001809d08060ff4772902b1dd50206040897a81470cb400140958102254a045c081111d021600f817280e71b940a940458006007c01586b5013a01147f68b1d1e6d015e7f68fa11f123bd472e82751e6d014e00f819e80a304a46f94045800600ac35a8e5c806b007c1b181d1090d00ce30380c08057000c6be805f0116014428c802b00ae00cc02980e10d5e17a41b991731eba08cc02140338056339c00180951f1e0114019800504b600ac04580510a3202142f28ba507de34447db84611fa600d40d280510116060403940578056086c001809500ae00ac04580510a3235f402f86af0d5617942f483ef03d60dcc05c917310923d7407c9164812b08540154057803e11847c7805703a23eaa02bc0450066001412d805700a2022c042809502fa03bc039409580a2022c0bf807382663c52022c051011604f43cc4033840a00ae00185eb0006007c04580510a3200ac0f48053044a17942f48033020a0fbc2098fd5017a) (ReplayFast.packedGroup 6 0x2c00f8061005200ac1fd80cb0076104c1e48f11087a00c47e3801b06fa3f1401b85ef08ce060403481a50dd2096438c876d0c76042c23d801108323efa018c017003e018c014803b082601042a4804f006201d2027c017003e00240038061005200ec2098041053e00ac23480a9079210f41fd8f1101961004005812105ba01a464a86e91e821db431a8fbf083617bc90a80b0808300ac00483fb1e22032c09082dd1f8a06040208037192a066c7a040378056018c0188036808300ac23480cb07f6048400483151f4e081413280db1ea500ee01580cb080200240318087024203c40f58f0f07de04141508d1108c23ef415f8fbb033a060418a8fa5040a099406d80768053001c0998016803f001c00b80a900760a7c8418d11077e013c23c80291c5a01047178061079210f471382090dfe04cc003800900c202a41e4843d015a03c400f80a1040a082c6e08e050f163862014c03b002e001c00480f1026e00a4032810c8053001c00b813700520022027c6f7000d00ee00380170076013c71a8133000e46b40048e2d08e20184005837d0bde02a409082dd1bd2060426d8111183a1c6c87983d907d6015489d8e2f03d6034c20c40558012002c714831503f2082c31d8e19005611ec02d8e2e809f0024078800b002e001c09b82111b4e1e9417d8297008f067466c403b808e086c0238017024238d471b8061042a38640398de9009e015405e803a80e704cc0034047800e005c023820b026600240788da70f4a0bec14b90c6808f0024003801702420b740238e371f2a3f6c7ad81371e363b6438587212166166404c404780c2001c00b8009008e38d41128e1903f204cc027c00909b203c40058007002e02a40908de900aa38ac04f81eb07de0a84659830b057e182402740558302015412f847500120b742098e2d09b60444879879902f9019615f82110601013e00480f105b2062c1394047802e04f4003402984220c5200cc00901e201e200bc0070a3e006400b859b01fe002200cc67909b203544d0401780c2316c004805f18360f7400581f103ce01ca004c007001204cc08e800980c200640078017008e013c014800b00120194575404f802e002c02740738012024c015404f8012001c2728303184d011e00380471836139448380a902ba2f4a023c0170012001c02380a9001601944974047802e002403f8047002e0064004914101fa002c0278065884a00aa027c4a30d26001c2728c63135e15fc08c8e4d163202b41438bc0808f00640078017000e139402f8a87145e011c45a80a911a5011e02f8a6f005304841ee81091e22049c1f740198032003c00384e518b624940548bf308de307200cc019001e005c5728029183900be09c926a8053002402f8a8d0242001c08482e709e6147c58989a5010a3c6405a83ce803303ac00384e50032030c06f80a908de03a200cc0c5001e005c02f8109018202e40478a250fb203a417483dd034e3c4200bc00f000e040c053805f002e213c00c80070206005c766812901c9006602f8007014e005c081884f1d5600646e9807d00be001c08180a7002e213c7558019003b00dc0154019a46a000410d822104223ae4762862b0009005e0078a9b00be03e400381030056018400b800f0032104c0bc80a722e60f241338f5d005200740c68225021e011c0a28149012e00ba023c0f9000e040c015800b00c2005c00780190826029c1e4828d0512248405880971c6d00a60b687f50ea900767d383fb1c51006600c8007001e005c053810300c200740148b2b07de11640b6858302ca3e92014c01703d500760058061000e03d40c6800f002e05e407c805f02ea084c0f580f907da0fbc00e82bb017a05b40c382a504a6185a00cc007005615d400b801902ea07ac595804f082d0066003802b0aea005c007806103d62cac082814708b2110c0028bb104c200a4200807d1e1e048c00c4017800e040c0078325002e00940c6802b008e05b4425402595e2001a00bc00715e2001c081800f064a48d40b48575226e0634015802507e63c4474a8fc502fe031c3fb846704221bd400b8004804b018c00381031e1e3b3c7a8802500e230741ec821100ca0012038c00702063c3c7dd84db0049011e7d283f31f4d00a600380a7040238aa013cfc7013e3eca011c16d1b05006e8419120802b011c91a896e800f003c00380bd002a044c0b986c50046006c014802b00e2009c20289911f85006e00380bd002a05cc011801b00c20f24014c02b005202bc2028e2a80533ee42008e32804703c41088135003d0056003800f0016008c1d1801506fa1e7c03d802a802b008c003801502c605b400d8061001e002c01580af00f600a488b842300e501ee00d8015004601ec0308201176101ee06b814b17c500a61d184570262181c0a1809f1fe5008e00a801b004603cc0048ced17a5009e2098e2c80473ee4003816d1f5a02f40078061003645cc0ff800504c202cc00a81270242104c08f8fc31e2e267c0cf817f01de0cc43a78356802b001c0b6801b016e02f4030800f001603e4064866f002a058408e80ed03fe008c0138fb90792038c133815f0bb5009e00d82a2804b3ecc0718e2c8047005400d82a3000e02f4007801b002a058407681ff000a047407c80c90cea05b403084611f5a3c5c4cf814304c205fc1a181751daa))) (q (ReplayFast.packedGroup 5 0x1c0b38d13028a108401e804500870d7405d40419a26010c6088d130082010e053800f005215ec021803a8083344c012800f115e1334035835303421b84000c00101c500fe0d58405009100f61ee84211ca500ee01581a0806f003c32b8271031e08e40ca403390562e9a018cde11bf20494731400182760002015c223000100a60808000804f08640004025819e000200ece211c1238f47098dc70c5637c200dc21f000100661078000802f37d47128e6302fe066200ac18505a9004600880391c0e090c70f40119c4a090c70540099cba1074728400781460002002c03d0003002c00280090022018400080070306006c081805f002a005c07d800709ca017c32e84bd0946299200bc01b0012001c00880610306000402f8103002a139432e8920802b059409c80d714990016008800900c2060c00083c90076006a000c05f000e004408180090306003c030801b002a005c0008004802f224c037863c800b374c03e801c8003017c0038011020600240c192350442086c1088005109e000200ac0090022003c0038103002a0844012801700520bec6d38115008e00640134029800e040c91a8f9902ed009e00480110306003c0038103064a01840138211002e001403182fb1b4e04540958575005601741f985bb00e2307200cc01101f20a4a00ac011003603e400a813905260184007837d016238dc200802a802b0054030800f00be00646358c63143e352c54b4019802a006c0088061001e001c081801902e20414018802901f6249402688a68053003c0188061005228549058a108053018400788851836316c01480c28063017c0478a8d137629bc014c27d07ba3e3200cc0150036004400780070206017c00c80291f7a104c7e38ed902b203ec0478e111375006600d801101f2001c272828924fa005401f86070022003c003810307fe00cc0488eaf0cfe3e6400c402980c2003c0204015802203e400a8029117a00c2014c011001e04fc1be801b00c200dc01480418b6602c200ac01b001200440308183000e040c02f884f002a0f2401dcecf006f04e41264015801200440c180070206017c427801b01e20b04030800f0c2a264401b8ecf0166005400e403780be001c08180090306018409c889308c648d4110821b04220004002403189b2099a014c009030603e46c28fbd04ce0f2200dc0090022060c02f8a630036002400880f900c2003c0c18bd317da2fcc1ee813f06fa0f546c28fc704ce104c1008fbc803f019c4bf401b801200440c18061001e2fb44f58ad117e5005e13d80088023003c008400180120b747628001039a3ae2008c00905ba001c00b81210152) (q (ReplayFast.packedGroup 4 0x2b44000806117da009c00d8007001a004c3938003060e23da006c001003e27ac183820124150026000800700c222d45438a631026232a001c08b0003009421b84cd0992000405b8003185602940048d83032900260128437016e13242558bc5099a012c007806b000e001455c80270032006c005802b0ba6003400481290cae00cc020804508820052004c02b004a003c035800d000e0082000c00700a600f400b815700be001c45a800102d2009426484ab0d0210dc266800f00d6001455c80270032006c0058061005600a4011834302ea2c9c01b80150076248414683cd005a00740088009120d007601f81bf0c6d00466f7801d002236ac22086db01c20d3c45b4017800200f4014802509921a0421b8007000a2ae4015800f00d637bc01380190036046c0ba857b006a2c9c6c18481073200540208045008600c400880171b56374401c86411972381a021c40507f6010a022c0251ae20072020c09d00ae0494028403d800e0392000c005000215a400381270aca047401e800f1a260fbc020802506a5010601e836f01d500f6000856902ce003c0cf841f008202a40358437053e00f2020c00102ce15a420f800f033e049c2b283ef004a10dc01ec0b520050006007804102d6029c035819f029222bc014857b086e13346c180b70002) (ReplayFast.packedGroup 3 0x5f00c2003c00280030001001600380090006316c0028924800300045f9400581f6204c02c4003800201840028009004a00a4005802b00062664006801115be2b0c2bf813923de352c559826713910046008800d0006009c00d800b00c200240098c6313b600bc0008081060e279a009c001001200440068003001601840098be901122eb2009c0010012002c00682b50006001c5fe806d09850046006800b002100360018027003600240068001001201845f68eff00250036000800500de00341818be2801b000400689db158d000e0048003102601bc009c061000e2482008c007125d000e000806117da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36040 : (runProg 6 (evenMask 217) (s36040,get4 s36040 0) p36040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u52 := (R u116 Z2666 116)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u100 100),(R Z7824 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),Z5292,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,(R Z5792 u107 107),Z1831,Z1831⟩,⟨Z2766,(R Z6774 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z268,(R (R Z4718 u63 63) u127 127),Z268,Z268⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z5968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z6907 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,(R Z4871 u107 107),Z462,Z462⟩,⟨Z1391,(R (R Z5550 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2256,(R Z6214 u104 104),Z2256,Z2256⟩,⟨Z3382,(R Z7217 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1652 80),(R Z5702 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2512 57),(R Z6556 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3727,Z7612,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4482 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5312 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1899,(R Z5812 u107 107),Z1899,Z1899⟩,⟨Z2838,Z6833,Z2838,Z2838⟩⟩,⟨⟨(R Z297 u69 69),Z4777,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1226 84),(R (R Z5442 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7008,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z546,(R (R Z4893 u63 63) u127 127),Z546,Z546⟩,⟨(R u84 Z1434 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2291 u107 107),Z6350,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3428,Z7261,Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R Z5046 u63 63) u127 127),Z811,Z811⟩,⟨Z1706,(R (R Z5731 u63 63) u127 127),Z1706,Z1706⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6638,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3915,(R Z7723 u104 104),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5359 u100 100),Z1076,Z1076⟩,⟨Z1928,Z5840,Z1928,Z1928⟩,⟨Z2888,Z6852,Z2888,Z2888⟩⟩,⟨⟨Z334,Z4816,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5469,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6052,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3197 126),(R Z7100 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z596 u74 74),(R Z4940 u100 100),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u85 Z1490 85),(R Z5653 u100 100),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2344 u110 110),(R Z6410 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3505,(R Z7355 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z884,Z5214,Z884,Z884⟩,⟨Z1755,(R (R Z5751 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6721 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4042,(R (R Z7749 u28 28) u104 104),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4645 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R (R Z5859 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4850 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R Z2212 u171 171),(R Z6144 u74 74),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3322,(R Z7142 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4977,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1600 u79 79),(R (R Z5677 u100 100) u107 107),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6506,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3642,(R Z7547 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z908,(R Z5268 u107 107),Z908,Z908⟩,⟨Z1787,Z5772,Z1787,Z1787⟩,⟨(R u116 Z2697 116),(R Z6747 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4239,Z7772,Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4391,(R Z7843 u104 104),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),Z5296,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z5796 u107 107),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u126 Z2807 126),Z6800,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z272,(R (R Z4729 u63 63) u127 127),Z272,Z272⟩,⟨(R Z1207 u20 20),Z5409,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2036,Z5980,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,Z4877,Z503,Z503⟩,⟨(R u84 Z1422 84),Z5562,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2260,Z6240,Z2260,Z2260⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z797 80),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6576,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,(R Z7623 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4499 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1053 85),Z5321,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1905,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1905,Z1905⟩,⟨(R Z2851 u63 63),(R Z6839 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4787 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5448 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3102 116),Z7033,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z561,Z4899,Z561,Z561⟩,⟨(R u84 Z1438 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨Z3445,(R Z7267 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5052,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1720,Z5738,Z1720,Z1720⟩,⟨(R u116 Z2598 116),Z6664,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3967,(R Z7735 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4586 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5363,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5846 u63 63) u127 127),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R Z6858 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4837 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1282,(R Z5474 u107 107),Z1282,Z1282⟩,⟨(R (R Z2185 u74 74) u110 110),Z6080,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7121 u74 74),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z612,Z4947,Z612,Z612⟩,⟨Z1555,(R Z5660 u100 100),Z1555,Z1555⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3547,Z7367,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z891 84),Z5219,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1759 u100 100),(R Z5755 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2647 116),(R Z6726 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4083,(R (R Z7754 u28 28) u104 104),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4659,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5386 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6887 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4858 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5505 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2244,(R Z6156 u74 74),Z2244,Z2244⟩,⟨Z3351,(R Z7152 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4999 u100 100),Z652,Z652⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2454,(R Z6516 u104 104),Z2454,Z2454⟩,⟨Z3649,(R Z7578 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z917,Z5275,Z917,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),Z5776,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4266 u100 100),Z7779,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5302 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1879,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6811,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,(R Z4742 u107 107),Z289,Z289⟩,⟨(R u84 Z1215 84),Z5413,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,(R Z5992 u28 28),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z518,Z4884,Z518,Z518⟩,⟨Z1426,(R (R Z5576 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2267,Z6260,Z2267,Z2267⟩,⟨Z3415,(R Z7250 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z801 80),Z5036,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1692 65),Z5714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6600,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3821,(R Z7693 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4518 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1060 85),Z5334,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1914,(R (R Z5827 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2863,(R (R Z6843 u28 28) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),Z4794,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5455 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3115 116),(R Z7046 u74 74),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4903 u63 63) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1447,(R (R Z5631 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6384 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3488,Z7274,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5056 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R (R Z5742 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2613,(R Z6680 u104 104),Z2613,Z2613⟩,⟨(R Z4002 u100 100),(R Z7740 u28 28),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R Z4595 u107 107),Z88,Z88⟩,⟨(R u85 Z1108 85),Z5370,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1957,(R (R Z5851 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u116 Z2917 116),(R Z6864 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4842 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5484,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2194,Z6100,Z2194,Z2194⟩,⟨(R u126 Z3304 126),(R (R Z7130 u28 28) u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z621,(R (R Z4951 u63 63) u127 127),Z621,Z621⟩,⟨Z1564,(R Z5665 u100 100),Z1564,Z1564⟩,⟨Z2408,(R Z6432 u104 104),Z2408,Z2408⟩,⟨Z3610,(R Z7523 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z899,(R Z5248 u100 100),Z899,Z899⟩,⟨Z1763,(R Z5759 u107 107),Z1763,Z1763⟩,⟨Z2655,(R Z6737 u74 74),Z2655,Z2655⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4679,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5390,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u7 Z1995 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z6892 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4862,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1379,Z5517,Z1379,Z1379⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨Z3357,(R (R Z7158 u74 74) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5008,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R Z5692 u63 63) u100 100) u127 127),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z6536 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3665,(R Z7590 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z940 u20 20),(R Z5281 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1817 u107 107),Z5781,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z6758,Z2731,Z2731⟩,⟨(R Z4278 u107 107),Z7791,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4470 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5308,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,(R Z5805 u107 107),Z1894,Z1894⟩,⟨Z2825,(R Z6829 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z293,Z4749,Z293,Z293⟩,⟨(R u84 Z1221 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2052,Z6000,Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4889,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1430,(R (R Z5585 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2284,(R Z6276 u104 104),Z2284,Z2284⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5042,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1700 65),(R Z5722 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6628,Z2556,Z2556⟩,⟨Z3854,(R Z7707 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4542,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5352 u100 100),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1922 u69 69),(R (R Z5836 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2875 u127 127),Z6848,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4807,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z5464 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z6040,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7085 u28 28) u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z582,Z4933,Z582,Z582⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5646 u63 63) u127 127),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3498,Z7313,Z3498,Z3498⟩⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨Z1738,Z5747,Z1738,Z1738⟩,⟨Z2631,Z6714,Z2631,Z2631⟩,⟨Z4019,(R Z7744 u28 28),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5375,Z1129,Z1129⟩,⟨(R (R Z1972 u104 104) u110 110),Z5855,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R Z6869 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4846 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5493 u63 63) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2202,(R Z6128 u74 74),Z2202,Z2202⟩,⟨Z3317,(R (R Z7136 u28 28) u74 74),Z3317,Z3317⟩⟩,⟨⟨Z632,Z4963,Z632,Z632⟩,⟨Z1580,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1580,Z1580⟩,⟨(R Z2426 u63 63),Z6448,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3633,(R Z7528 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R (R Z5767 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2665,(R Z6741 u74 74),Z2665,Z2665⟩,⟨(R Z4218 u107 107),(R Z7765 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4698,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5396 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R (R Z6896 u74 74) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z453,(R (R Z4867 u63 63) u127 127),Z453,Z453⟩,⟨Z1386,(R Z5542 u107 107),Z1386,Z1386⟩,⟨Z2252,Z6200,Z2252,Z2252⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R Z5696 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2499 80),(R Z6548 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z948 84),Z5285,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,(R (R Z5785 u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6763,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4303,Z7799,Z4303,Z4303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4334 u107 107),Z7827,(R u1 Z5 1)⟩,⟨(R u84 Z998 84),Z5293,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,(R Z5793 u107 107),Z1833,Z1833⟩,⟨(R u126 Z2800 126),Z6775,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z269,(R (R Z4719 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1203 u20 20),Z5404,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u104 104),Z5974,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2964 121),Z6908,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z464,(R Z4872 u107 107),Z464,Z464⟩,⟨Z1392,(R Z5552 u107 107),Z1392,Z1392⟩,⟨Z2257,(R Z6216 u104 104),Z2257,Z2257⟩,⟨Z3384,Z7220,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z5024 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),(R Z5703 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2515 57),(R Z6560 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3729,(R Z7613 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4486 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5315 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1900,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1900,Z1900⟩,⟨Z2848,(R Z6834 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R Z298 u69 69),Z4779,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1227 84),(R (R Z5445 u100 100) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2086 57),(R Z6010 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7017 u104 104),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z548,Z4896,Z548,Z548⟩,⟨(R u84 Z1435 84),Z5598,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6352,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),Z5047,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6644,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z3927 u100 100),(R Z7724 u104 104),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4567,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5360 u100 100),Z1088,Z1088⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6855,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4817 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5470,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6060,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3200 126),(R (R Z7102 u74 74) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4941,Z599,Z599⟩,⟨(R Z1496 u94 94),(R Z5657 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2345 u110 110),(R Z6412 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3506,(R (R Z7357 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z885 u20 20),Z5215,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R (R Z5752 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z6723,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4055,(R Z7750 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4646 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6880,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z401 1),Z4852,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,(R (R Z5498 u63 63) u127 127),Z1359,Z1359⟩,⟨(R Z2213 u171 171),(R Z6148 u74 74),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3325,(R Z7145 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4978 u63 63) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5678 u100 100) u107 107),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6508,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3644,Z7548,Z3644,Z3644⟩⟩,⟨⟨Z909,Z5270,Z909,Z909⟩,⟨Z1788,(R (R Z5773 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6750,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4243,Z7775,Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4419 u63 63) u127 127),(R Z7845 u104 104),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5297 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,(R Z5798 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6802,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z286,(R (R Z4731 u63 63) u127 127),Z286,Z286⟩,⟨(R u84 Z1209 84),Z5410,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,Z5986,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6964,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z514,Z4878,Z514,Z514⟩,⟨Z1423,(R (R Z5565 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2261,Z6244,Z2261,Z2261⟩,⟨Z3390,(R Z7243 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z798 80),Z5030,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6580,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3756,(R Z7624 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4506 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1054 85),Z5323,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1908,Z5819,Z1908,Z1908⟩,⟨Z2852,(R Z6840 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z312 7),Z4788,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),(R Z5450 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3105 116),(R (R Z7043 u28 28) u74 74),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z4900 u63 63) u127 127),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1439,(R Z5618 u107 107),Z1439,Z1439⟩,⟨Z2308,Z6376,Z2308,Z2308⟩,⟨Z3446,Z7268,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5053 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5739,Z1723,Z1723⟩,⟨(R u116 Z2599 116),Z6672,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3975,(R (R Z7736 u28 28) u104 104),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4590 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5364 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5848,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2908,Z6859,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z341 7),(R Z4838 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5475 u107 107),Z1288,Z1288⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6082 u104 104),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3301 126),(R (R Z7123 u74 74) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z615,Z4948,Z615,Z615⟩,⟨Z1556,(R Z5661 u100 100),Z1556,Z1556⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1760 u100 100),(R Z5756 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2649 116),Z6727,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4086 u107 107),(R Z7755 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z163,Z4662,Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z5387 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6888 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4859 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5507 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2245,(R Z6168 u74 74),Z2245,Z2245⟩,⟨Z3352,(R (R Z7153 u74 74) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z5000 u100 100),Z657,Z657⟩,⟨Z1606,(R Z5687 u100 100),Z1606,Z1606⟩,⟨Z2459,Z6524,Z2459,Z2459⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨Z932,(R (R Z5276 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1814 u100 100),Z5777,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6755,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4267 u100 100),Z7781,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4455,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5305,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,(R Z5802 u107 107),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6812,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,Z4745,Z290,Z290⟩,⟨Z1217,(R (R Z5414 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2047,Z5994,Z2047,Z2047⟩,⟨(R u57 Z3032 57),(R Z6993 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4886,Z519,Z519⟩,⟨Z1427,(R (R Z5580 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2268,Z6264,Z2268,Z2268⟩,⟨Z3417,(R Z7251 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z803 80),Z5038,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6610 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z7694 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4519 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1064 85),Z5336,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1919 u69 69),(R (R Z5831 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2864,(R Z6844 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z319 71),Z4797,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5461,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u107 107),(R Z6030 u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3116,(R Z7047 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u80 Z579 80),(R Z4928 u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1459,Z5632,Z1459,Z1459⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6386,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),Z5202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,Z5743,Z1732,Z1732⟩,⟨Z2626,(R Z6688 u104 104),Z2626,Z2626⟩,⟨Z4006,(R Z7741 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4599 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1112 85),Z5371,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1960,(R (R Z5852 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u116 Z2922 116),Z6865,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4843 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5486,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2196,(R Z6114 u74 74),Z2196,Z2196⟩,⟨(R u126 Z3305 126),(R (R (R Z7132 u28 28) u74 74) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z624,Z4956,Z624,Z624⟩,⟨Z1574,(R Z5668 u100 100),Z1574,Z1574⟩,⟨Z2414,Z6436,Z2414,Z2414⟩,⟨Z3611,(R Z7524 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5249 u100 100) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u100 100),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2656,(R (R Z6738 u28 28) u74 74),Z2656,Z2656⟩,⟨Z4203,(R (R Z7760 u28 28) u104 104),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4683,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1172 71),Z5391,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z6893 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z443,Z4863,Z443,Z443⟩,⟨Z1381,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1381,Z1381⟩,⟨Z2249,Z6184,Z2249,Z2249⟩,⟨Z3359,(R Z7159 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5011 u63 63) u127 127),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z5693 u100 100),Z1637,Z1637⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z6538 u28 28),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3670,(R Z7591 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z942 u20 20),(R Z5282 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,(R (R Z5782 u63 63) u127 127),Z1819,Z1819⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6759 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4283,Z7793,Z4283,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4474 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5309 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1895,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1895,Z1895⟩,⟨Z2826,Z6830,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4750 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1223,Z5427,Z1223,Z1223⟩,⟨Z2053,Z6002,Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R Z6997 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4890,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1431 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2287,Z6280,Z2287,Z2287⟩,⟨Z3424,(R Z7256 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5043,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1701 65),(R Z5723 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3866,(R Z7713 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4551 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5353 u100 100),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1923 u69 69),(R (R Z5837 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2876 u127 127),Z6849,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4808,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),Z5466,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7088 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4934,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u85 Z1484 85),(R (R Z5649 u63 63) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2336,Z6400,Z2336,Z2336⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z869,(R (R Z5207 u63 63) u127 127),Z869,Z869⟩,⟨Z1743,Z5748,Z1743,Z1743⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,⟨Z4022,(R Z7745 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5856 u63 63) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),Z6870,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4847 u100 100),Z387,Z387⟩,⟨(R (R Z1340 u74 74) u94 94),Z5494,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2207,(R (R Z6130 u28 28) u74 74),Z2207,Z2207⟩,⟨Z3318,(R Z7138 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z635,Z4964,Z635,Z635⟩,⟨Z1581,(R (R Z5673 u100 100) u107 107),Z1581,Z1581⟩,⟨(R Z2427 u63 63),(R Z6496 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3635,(R Z7530 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z905 84),Z5264,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨(R u116 Z2693 116),(R (R Z6743 u74 74) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4223,(R Z7767 u28 28),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4706 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨(R u71 Z2019 71),(R Z5960 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6897 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z456,(R Z4868 u107 107),Z456,Z456⟩,⟨Z1388,Z5545,Z1388,Z1388⟩,⟨Z2253,Z6202,Z2253,Z2253⟩,⟨Z3376,(R Z7205 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z5018,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6550 u28 28) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3694,(R Z7596 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u84 Z952 84),Z5288,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,Z5786,Z1825,Z1825⟩,⟨(R u85 Z2749 85),(R Z6769 u28 28),(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨(R (R Z4309 u63 63) u127 127),(R Z7808 u104 104),(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4342,Z7829,(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5294,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1836,(R Z5794 u107 107),Z1836,Z1836⟩,⟨(R u126 Z2803 126),(R Z6796 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z270,Z4722,Z270,Z270⟩,⟨(R Z1205 u20 20),Z5406,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2031,Z5976,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6910,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,(R Z4874 u107 107),Z499,Z499⟩,⟨Z1393,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1393,Z1393⟩,⟨Z2258,Z6224,Z2258,Z2258⟩,⟨Z3385,(R Z7222 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z795 80),(R Z5025 u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1659,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3732,Z7614,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4491 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z5317,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,(R Z5814 u107 107),Z1902,Z1902⟩,⟨(R Z2849 u63 63),Z6835,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4781,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1228,(R Z5446 u100 100),Z1228,Z1228⟩,⟨(R u57 Z2089 57),(R Z6012 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7018,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z550,(R (R Z4897 u63 63) u127 127),Z550,Z550⟩,⟨Z1436,(R (R Z5607 u63 63) u127 127),Z1436,Z1436⟩,⟨(R (R Z2293 u100 100) u107 107),Z6358,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3441,Z7264,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5050 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1715,Z5736,Z1715,Z1715⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6652,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3931,(R Z7733 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R Z5361 u100 100),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1937,(R (R Z5842 u63 63) u127 127),Z1937,Z1937⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6856,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4825 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5471,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z6068,Z2164,Z2164⟩,⟨(R u126 Z3201 126),(R (R Z7118 u28 28) u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,(R Z4943 u107 107),Z606,Z606⟩,⟨Z1553,(R Z5658 u100 100),Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z6416,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3545,(R Z7358 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z887 u20 20),Z5216,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z5753 u107 107),Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z6724,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4059,(R Z7751 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4647 u63 63) u127 127),Z156,Z156⟩,⟨(R u7 Z1149 7),(R Z5384 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6884 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4853,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R (R Z5502 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2242,(R (R Z6150 u74 74) u104 104),Z2242,Z2242⟩,⟨Z3326,(R (R Z7147 u74 74) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z650 u69 69),(R Z4992 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6512,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3645,(R Z7557 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z910,Z5273,Z910,Z910⟩,⟨Z1790,Z5774,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6751,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4246,(R Z7777 u104 104),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),Z5299,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,(R Z5799 u107 107),Z1873,Z1873⟩,⟨(R u126 Z2812 126),(R Z6808 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z287,(R Z4739 u100 100),Z287,Z287⟩,⟨Z1212,(R (R Z5411 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6967,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z515,Z4881,Z515,Z515⟩,⟨Z1424,(R (R Z5571 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2262,Z6252,Z2262,Z2262⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z799 80),Z5032,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1678 1),Z5712,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z6584 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,(R Z7690 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R Z4507 u100 100),Z35,Z35⟩,⟨(R u85 Z1056 85),Z5324,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1909,(R (R Z5822 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2854,(R Z6841 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z314 7),(R Z4790 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3106 116),(R Z7044 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z4901,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨(R u84 Z1440 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z6380,Z2310,Z2310⟩,⟨Z3447,Z7272,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5740,Z1724,Z1724⟩,⟨(R u116 Z2602 116),(R Z6674 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3990,(R Z7737 u28 28),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4591 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1103 85),Z5367,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5849 u63 63) u127 127),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),Z6860,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5479 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6084 u104 104),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 Z3302 126),(R (R Z7128 u28 28) u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z618,Z4949,Z618,Z618⟩,⟨Z1558,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1558,Z1558⟩,⟨Z2405,Z6428,Z2405,Z2405⟩,⟨Z3551,Z7494,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5221 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1761 u100 100),(R Z5757 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2651,Z6728,Z2651,Z2651⟩,⟨Z4107,(R Z7756 u28 28),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4666,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5388 u107 107),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u7 Z1992 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6890 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4860,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5508 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2246,Z6172,Z2246,Z2246⟩,⟨Z3353,(R Z7154 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5689 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6530,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3661,(R Z7588 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z935,(R Z5277 u107 107),Z935,Z935⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5778 u63 63) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6756,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4271,(R Z7787 u104 104),Z4271,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5306 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,(R Z5803 u107 107),Z1888,Z1888⟩,⟨(R u126 Z2818 126),(R Z6813 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4746,Z291,Z291⟩,⟨(R u84 Z1219 84),Z5415,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2048,Z5996,Z2048,Z2048⟩,⟨(R u57 Z3033 57),(R Z6994 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,Z4887,Z522,Z522⟩,⟨(R u84 Z1428 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2280,Z6268,Z2280,Z2280⟩,⟨Z3418,(R (R Z7252 u28 28) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u80 Z804 80),Z5040,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1695 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6614,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,(R Z7696 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1067 85),(R (R Z5339 u63 63) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1920 u69 69),Z5833,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2872 u127 127),(R Z6845 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4798 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),Z5462,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,(R Z6032 u74 74),Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R (R Z7048 u74 74) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z580,Z4931,Z580,Z580⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R Z5637 u63 63) u127 127),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6390,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3491,Z7279,Z3491,Z3491⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5204,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨Z2629,Z6708,Z2629,Z2629⟩,⟨Z4011,(R Z7742 u28 28),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5372 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨(R Z2928 u104 104),Z6866,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4844 u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1336 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2197,(R Z6120 u74 74),Z2197,Z2197⟩,⟨(R u126 Z3306 126),(R (R Z7133 u28 28) u74 74),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,(R Z4957 u107 107),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z5669 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2423,Z6440,Z2423,Z2423⟩,⟨Z3613,(R (R Z7526 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z902 84),(R Z5254 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨Z2657,(R Z6739 u74 74),Z2657,Z2657⟩,⟨Z4211,(R (R Z7762 u28 28) u104 104),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4686,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1174 71),Z5393,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z6894 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z446,Z4864,Z446,Z446⟩,⟨Z1384,Z5532,Z1384,Z1384⟩,⟨Z2250,Z6192,Z2250,Z2250⟩,⟨Z3372,(R (R Z7163 u74 74) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z680 80),Z5015,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1638 80),(R Z5694 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2487 80),(R Z6542 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3689,(R (R Z7592 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z943,(R Z5283 u107 107),Z943,Z943⟩,⟨Z1820,Z5783,Z1820,Z1820⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z6760,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4291,Z7795,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4478 u100 100) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z5310,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1897,Z1897⟩,⟨Z2829,Z6831,Z2829,Z2829⟩⟩,⟨⟨(R Z295 u69 69),(R Z4772 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1224,Z5429,Z1224,Z1224⟩,⟨Z2054,Z6004,Z2054,Z2054⟩,⟨(R u121 Z3059 121),(R Z6998 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4891,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1432,(R (R Z5589 u100 100) u107 107),Z1432,Z1432⟩,⟨(R (R Z2289 u100 100) u107 107),Z6284,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3425,Z7257,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5044,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,(R Z6634 u104 104),Z2570,Z2570⟩,⟨Z3868,Z7714,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4554 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5354 u100 100) u107 107),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R Z2877 u127 127),Z6850,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4811,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5467,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6048,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7097 u28 28) u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4935,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1485,(R (R Z5651 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨Z3501,(R Z7353 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z873,(R Z5210 u100 100),Z873,Z873⟩,⟨Z1744,(R (R Z5749 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2633,Z6718,Z2633,Z2633⟩,⟨Z4030,(R Z7747 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5377,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z5857,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6874 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5495,Z1341,Z1341⟩,⟨Z2208,(R (R Z6132 u28 28) u74 74),Z2208,Z2208⟩,⟨Z3319,(R (R Z7140 u74 74) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z644,(R (R Z4965 u63 63) u127 127),Z644,Z644⟩,⟨Z1584,(R (R Z5674 u100 100) u107 107),Z1584,Z1584⟩,⟨Z2429,Z6500,Z2429,Z2429⟩,⟨Z3637,Z7532,Z3637,Z3637⟩⟩,⟨⟨(R u84 Z906 84),Z5266,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5770,Z1773,Z1773⟩,⟨(R u116 Z2694 116),(R Z6744 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4227,Z7769,Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4707 u63 63) u127 127),Z247,Z247⟩,⟨Z1197,Z5401,Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z5962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z6898 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4869 u107 107),Z459,Z459⟩,⟨Z1389,Z5547,Z1389,Z1389⟩,⟨Z2254,Z6208,Z2254,Z2254⟩,⟨Z3378,Z7208,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R Z5700 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2507,(R (R Z6552 u28 28) u104 104),Z2507,Z2507⟩,⟨Z3696,Z7598,Z3696,Z3696⟩⟩,⟨⟨Z958,Z5290,Z958,Z958⟩,⟨Z1827,(R (R Z5787 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u85 Z2755 85),Z6771,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨(R (R Z4310 u63 63) u127 127),(R Z7809 u104 104),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4358,(R Z7834 u104 104),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),Z5295,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1839 u52 52) u164 164),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u126 Z2806 126),Z6799,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z271,(R (R Z4727 u63 63) u127 127),Z271,Z271⟩,⟨Z1206,(R (R Z5407 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z500,(R (R (R Z4875 u63 63) u107 107) u127 127),Z500,Z500⟩,⟨Z1421,Z5560,Z1421,Z1421⟩,⟨Z2259,Z6232,Z2259,Z2259⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z796 80),(R Z5027 u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u1 Z1663 1),(R Z5705 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6572,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3753,Z7615,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4498 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1051 85),Z5320,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1903,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1903,Z1903⟩,⟨(R Z2850 u63 63),Z6838,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4783 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1232,(R Z5447 u100 100),Z1232,Z1232⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7027 u104 104),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z555,Z4898,Z555,Z555⟩,⟨(R u84 Z1437 84),Z5611,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2294 u100 100),Z6370,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3443,Z7265,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),Z5051,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1718,(R (R Z5737 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u116 Z2589 116),(R Z6656 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R Z3939 u107 107),(R Z7734 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5843,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6857,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z338 7),Z4827,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z6076,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7120 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z609,Z4946,Z609,Z609⟩,⟨Z1554,(R Z5659 u100 100),Z1554,Z1554⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z888 u20 20),Z5218,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1758,(R Z5754 u107 107),Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z6725,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4079,(R Z7753 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z159,Z4651,Z159,Z159⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5385 u107 107),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1986 7),Z5863,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R Z6885 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4856,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5504,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2243,(R (R Z6152 u74 74) u104 104),Z2243,Z2243⟩,⟨Z3328,(R Z7148 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4998 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5685 u100 100),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6514 u104 104),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3647,(R Z7558 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z915,Z5274,Z915,Z915⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6753,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7778,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4434 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5301,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1876,(R Z5800 u107 107),Z1876,Z1876⟩,⟨(R u126 Z2813 126),Z6810,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z288,Z4741,Z288,Z288⟩,⟨(R u84 Z1213 84),Z5412,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,(R Z5990 u28 28),Z2042,Z2042⟩,⟨(R u57 Z3021 57),(R Z6982 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z517,(R (R Z4882 u63 63) u127 127),Z517,Z517⟩,⟨(R u84 Z1425 84),Z5575,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2264,(R Z6256 u28 28),Z2264,Z2264⟩,⟨Z3413,(R Z7249 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5035 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1689 65),Z5713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6592,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3818,(R (R Z7692 u28 28) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1058 85),(R (R Z5326 u63 63) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨Z2855,(R Z6842 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z316 7),Z4793,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),Z5454,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3114 116),(R Z7045 u74 74),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4902 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1443,Z5628,Z1443,Z1443⟩,⟨Z2313,(R Z6382 u104 104),Z2313,Z2313⟩,⟨Z3449,(R Z7273 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5055 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1726,Z5741,Z1726,Z1726⟩,⟨Z2611,(R Z6676 u104 104),Z2611,Z2611⟩,⟨Z3998,(R Z7738 u28 28),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4594 u107 107),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1105 85),Z5369,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1956,Z5850,Z1956,Z1956⟩,⟨(R u116 Z2911 116),Z6863,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4840 u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2191,Z6092,Z2191,Z2191⟩,⟨(R u126 Z3303 126),(R (R Z7129 u28 28) u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,Z4950,Z620,Z620⟩,⟨Z1559,(R (R Z5663 u100 100) u107 107),Z1559,Z1559⟩,⟨Z2406,(R Z6430 u104 104),Z2406,Z2406⟩,⟨Z3609,(R Z7522 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z897,Z5233,Z897,Z897⟩,⟨(R Z1762 u100 100),(R Z5758 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R Z6731 u74 74),Z2652,Z2652⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7758 u28 28),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4671 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4861,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5509 u100 100),Z1378,Z1378⟩,⟨Z2247,Z6178,Z2247,Z2247⟩,⟨Z3355,(R Z7155 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5002,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5691 u100 100),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6532,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z938 u20 20),(R Z5279 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5779,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2719,Z6757,Z2719,Z2719⟩,⟨Z4275,(R Z7790 u104 104),Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4467 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5307,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z5804 u107 107),Z1893,Z1893⟩,⟨Z2821,Z6814,Z2821,Z2821⟩⟩,⟨⟨Z292,Z4747,Z292,Z292⟩,⟨(R u84 Z1220 84),(R (R Z5416 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2049,Z5998,Z2049,Z2049⟩,⟨(R u57 Z3034 57),(R Z6995 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4888 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1429 84),Z5584,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2281,Z6272,Z2281,Z2281⟩,⟨Z3420,(R Z7253 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5041 u63 63) u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u65 Z1698 65),(R Z5717 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3825,Z7698,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4539,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5351 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z1921 u69 69),(R (R Z5834 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2873 u127 127),(R Z6847 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4802,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2140,Z6036,Z2140,Z2140⟩,⟨Z3120,(R Z7061 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z581,Z4932,Z581,Z581⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5642 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6392,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R Z7283 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5205,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1735,(R (R Z5746 u63 63) u127 127),Z1735,Z1735⟩,⟨Z2630,(R Z6713 u74 74),Z2630,Z2630⟩,⟨(R Z4014 u107 107),(R (R Z7743 u28 28) u104 104),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5373 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5854,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2939 57),Z6868,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4845 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5491,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2198,(R Z6126 u74 74),Z2198,Z2198⟩,⟨(R Z3315 u127 127),(R (R Z7134 u28 28) u74 74),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z631,Z4960,Z631,Z631⟩,⟨(R Z1579 u63 63),(R Z5670 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z6446,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3632,(R Z7527 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z903 84),(R Z5256 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,Z5764,Z1767,Z1767⟩,⟨Z2659,(R Z6740 u74 74),Z2659,Z2659⟩,⟨Z4215,(R Z7763 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z6895 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z452,Z4866,Z452,Z452⟩,⟨Z1385,(R (R Z5541 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2251,(R Z6196 u28 28),Z2251,Z2251⟩,⟨Z3373,(R (R Z7164 u74 74) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5016,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1639,(R Z5695 u100 100),Z1639,Z1639⟩,⟨(R u80 Z2490 80),(R Z6544 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3690,(R Z7593 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6761,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4299,(R Z7798 u104 104),Z4299,Z4299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4479 u100 100) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5311 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1898,(R Z5811 u107 107),Z1898,Z1898⟩,⟨Z2832,Z6832,Z2832,Z2832⟩⟩,⟨⟨(R Z296 u69 69),(R Z4775 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1225 84),(R Z5431 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2055,Z6006,Z2055,Z2055⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4892,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1433,(R Z5591 u100 100),Z1433,Z1433⟩,⟨(R (R Z2290 u100 100) u107 107),Z6292,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5045,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u65 Z1704 65),Z5730,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6636 u104 104),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3895,Z7715,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4555 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5358 u100 100),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1925,Z5839,Z1925,Z1925⟩,⟨Z2878,(R Z6851 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4812 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u121 Z1274 121),Z5468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6050,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),(R Z7099 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z591 80),(R (R Z4936 u63 63) u127 127),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u85 Z1487 85),(R (R Z5652 u63 63) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2342 u110 110),Z6408,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3503,(R Z7354 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z882,(R Z5213 u107 107),Z882,Z882⟩,⟨Z1746,Z5750,Z1746,Z1746⟩,⟨(R (R Z2634 u52 52) u179 179),Z6720,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4038,(R Z7748 u28 28),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5378,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5858,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6875 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5496,Z1352,Z1352⟩,⟨(R Z2210 u171 171),(R Z6136 u74 74),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3321,(R Z7141 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4976,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1590,(R (R Z5676 u100 100) u107 107),Z1590,Z1590⟩,⟨(R (R Z2449 u79 79) u107 107),Z6502,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3641,(R Z7541 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z907,(R (R Z5267 u63 63) u127 127),Z907,Z907⟩,⟨Z1779,Z5771,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6745 u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4231,(R Z7771 u104 104),Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z267,Z4711,Z267,Z267⟩,⟨Z1198,(R (R Z5402 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z5964,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R Z6900 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R Z4870 u107 107),Z461,Z461⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,⟨Z3380,(R Z7210 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1651 80),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2509 57),(R Z6554 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7607 u104 104),Z3725,Z3725⟩⟩,⟨⟨Z969,(R (R Z5291 u63 63) u127 127),Z969,Z969⟩,⟨Z1829,(R (R Z5788 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u85 Z2761 85),Z6772,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨(R (R Z4311 u63 63) u127 127),(R Z7823 u104 104),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36040 ok36040)
