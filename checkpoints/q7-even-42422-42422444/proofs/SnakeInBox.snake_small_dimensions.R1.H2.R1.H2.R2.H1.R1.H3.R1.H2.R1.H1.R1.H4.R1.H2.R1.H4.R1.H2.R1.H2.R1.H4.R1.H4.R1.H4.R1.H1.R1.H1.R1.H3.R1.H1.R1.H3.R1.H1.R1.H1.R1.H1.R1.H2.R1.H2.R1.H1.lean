import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 44535388921925) (lf 1859763)) (node (node (lf 112711552966797) (lf 1116987273641721900) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1103492969447112726) (lf 26941055082509) (lf 26941055082509)) (lf 14295916739) (lf 3277079)) (node (node (lf 14295670937) (lf 9150620987438333214772) (lf 14295670937) (lf 14295670937)) (node (lf 12550824099) (lf 7453277321781414592534) (lf 12550824099) (lf 12550824099)) (lf 53332689952801) (lf 116557292929078)) (node (node (lf 2147721228) (lf 9150566947541339553850) (lf 2147721228) (lf 2147721228)) (node (lf 4362584096) (lf 7453367402570055188518) (lf 4362584096) (lf 4362584096)) (lf 1071986469458493610) (lf 112160387203096))) (node (node (node (lf 873787397950718084) (lf 9150620974244193681436) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 8855473095452583051340) (lf 125906229502117) (lf 125906229502117)) (lf 936861435992506508) (lf 141303956054201)) (node (node (lf 1433735) (lf 8633913994989921583156) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 828744803935240200) (lf 4228259887) (lf 4228259887)) (lf 14564352151) (lf 3260711)) (node (node (lf 10671546515) (lf 15435874358) (lf 10671546515) (lf 10671546515)) (node (lf 65425170161687) (lf 7453250302382673575962) (lf 65425170161687) (lf 65425170161687)) (lf 15504007363) (lf 15436144742)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 7674755355251759988778) (lf 13356277955) (lf 13356277955)) (lf 62129856929871) (lf 8855392002071987912728))) (node (node (node (lf 13221798021) (lf 1035922479140749356) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 9150621005030519259220) (lf 12416589961) (lf 12416589961)) (lf 16040730831) (lf 17181687998)) (node (node (lf 5436219409) (lf 126455917625396) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 8191264170624869285896) (lf 35737416622125) (lf 35737416622125)) (lf 16711885013) (lf 3277119)) (node (node (lf 12416458905) (lf 1026940568519524406) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 7453250305681208459296) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820014244) (lf 1117024658043895920)) (node (node (lf 53330676293661) (lf 9150639008433912496192) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868503918561476612) (lf 936853188446388286) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040911023) (lf 94568469331996))) (node (node (node (lf 684626317392527492) (lf 128654404042796) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 1080989262411497568) (lf 102816082665643) (lf 102816082665643)) (lf 12396716473473078771728) (lf 3211529)) (node (node (lf 1269907) (lf 8412697181293080428596) (lf 1269907) (lf 1269907)) (node (lf 106114751766673) (lf 936849886958714892) (lf 106114751766673) (lf 106114751766673)) (lf 122060489244874) (lf 3187075)) (node (node (lf 120407194837147) (lf 1117024657037197366) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211759) (lf 972865487422292000) (lf 35738356211759) (lf 35738356211759)) (lf 66528037642341) (lf 8633886957998994522136)) (node (node (lf 864779649745649816) (lf 136353669906516) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035941177349128326) (lf 972881980096708670) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153054011731837104) (lf 85768349859868)))) (node (node (node (node (lf 548883) (lf 8412670146501176623132) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 136355146301546) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 43985633099844) (lf 2007269)) (node (node (lf 918828892453707908) (lf 864790088797044788) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26391299260428) (lf 1103492970520854566) (lf 26391299260428) (lf 26391299260428)) (lf 1728659) (lf 3244315)) (node (node (lf 14295670917) (lf 864793387331960886) (lf 14295670917) (lf 14295670917)) (node (lf 3557179428) (lf 7453367393773962166294) (lf 3557179428) (lf 3557179428)) (lf 53332622835744) (lf 12886007872)) (node (node (lf 10805813389) (lf 8855464078357723643962) (lf 10805813389) (lf 10805813389)) (node (lf 106115691389089) (lf 7969903258232626429990) (lf 106115691389089) (lf 106115691389089)) (lf 15906726117) (lf 125354526933016))) (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 9150566961834990714964) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 136905573990584)) (node (node (lf 1695919) (lf 8043645206227906461748) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 7453205256490795139080) (lf 4228243495) (lf 4228243495)) (lf 14967005383) (lf 3195179)) (node (node (lf 48930482233367) (lf 954875276826345526) (lf 48930482233367) (lf 48930482233367)) (node (lf 531458844581478422) (lf 7453367395972985421850) (lf 531458844581478422) (lf 531458844581478422)) (lf 8634112179769926238370) (lf 16644104312)) (node (node (lf 10671579287) (lf 9150503900445091135552) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8781559999676346351658) (lf 13624729795) (lf 13624729795)) (lf 13503516619794991923246) (lf 8855419023669752184856))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 1026940568519573594) (lf 101166211170440) (lf 101166211170440)) (lf 14966972615) (lf 2105585)) (node (node (lf 14026940557) (lf 8043699249423435006004) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 7453160222693544607756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136354006204568) (lf 3227975)) (node (node (lf 14564139161) (lf 125351037239350) (lf 14564139161) (lf 14564139161)) (node (lf 34088820228122) (lf 7453340377673756033056) (lf 34088820228122) (lf 34088820228122)) (lf 57731273252903) (lf 94568200896536)) (node (node (lf 53330676293649) (lf 13690994764) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 936859785516154954) (lf 125908377247941) (lf 125908377247941)) (lf 62129856913457) (lf 9150359765465805717532))) (node (node (node (lf 614411) (lf 918828888426643500) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 1080992560946430048) (lf 129205167038635) (lf 129205167038635)) (lf 131955422773452) (lf 3178765)) (node (node (lf 12013723795) (lf 9150566944242804670516) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 7674755338759085572108) (lf 16174817457) (lf 16174817457)) (lf 999919527894007962) (lf 954846692946640920)) (node (node (lf 120407194820755) (lf 116560715481146) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417495893935505438) (lf 7453277329477995986980) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 60480320979018) (lf 954846689523843096)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 936856481612562500) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011597390000) (lf 8412553052910864777244)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 9150566957436944203852) (lf 125905692565667) (lf 125905692565667)) (lf 114912724082885) (lf 8121147447)) (node (node (lf 385055) (lf 98962489393204) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1103492972131467326) (lf 130303739076749) (lf 130303739076749)) (lf 48384216547396) (lf 3211553)) (node (node (lf 954862087250788484) (lf 954868679756480566) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 434212) (lf 8191264178321450680342) (lf 434212) (lf 434212)) (lf 7181475939) (lf 14227767303)) (node (node (lf 2214846487) (lf 112163071557696) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 972868785957175334) (lf 106115288670369) (lf 106115288670369)) (lf 16175177933) (lf 136349643374616))) (node (node (node (lf 9463472261) (lf 8633886968994110799916) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1080980466318442580) (lf 15503515811) (lf 15503515811)) (lf 7449731147) (lf 2007277)) (node (node (lf 2214731789) (lf 8633941016587685855284) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 7453277314084833198088) (lf 16040468655) (lf 16040468655)) (lf 118761350283414) (lf 3178801)) (node (node (lf 10268893321) (lf 981901273039798326) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 7969903251635556663322) (lf 16711622837) (lf 16711622837)) (lf 57181383442468) (lf 1053958870097805396)) (node (node (lf 14966579351) (lf 8855392024062220468288) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 882802290967740464) (lf 15235375299) (lf 15235375299)) (lf 16175194343) (lf 1080947480969609240))) (node (node (node (lf 1630343) (lf 8633941012189639344172) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 8486529214475047567450) (lf 32438747504683) (lf 32438747504683)) (lf 53331750412365) (lf 17248952513)) (node (node (lf 11879587985) (lf 9150503893848021368884) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 738667311682322444) (lf 106114751783085) (lf 106114751783085)) (lf 51683154083914) (lf 3342673)) (node (node (lf 50031738724379) (lf 136347495694390) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 7453376406470775062560) (lf 105015911211163) (lf 105015911211163)) (lf 130857387704518) (lf 774702705234247704)) (node (node (lf 87046201075363972919787536) (lf 131955086458956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276964839618) (lf 1071967774337515594) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129789796400) (lf 7822230220953321111580))) (node (node (node (lf 81000833945388945089052676) (lf 954857685445673004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438178) (lf 9150621013826612281444) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 131955422773392) (lf 3326221)) (node (node (lf 12147957907) (lf 1080962874132398132) (lf 12147957907) (lf 12147957907)) (node (lf 1466419) (lf 972854492306014220) (lf 1466419) (lf 1466419)) (lf 14967070927) (lf 11543830572)) (node (node (lf 981871590655615122) (lf 126456320278586) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 7674755351953225105444) (lf 12953575599) (lf 12953575599)) (lf 131407546245323) (lf 837753100017549336)) (node (node (lf 12013838499) (lf 15435874400) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 8191264204709729747014) (lf 129207314800843) (lf 129207314800843)) (lf 811091) (lf 864776896805077020)))) (node (node (node (node (lf 1597575) (lf 8634103132980131954716) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 8486529206778466173004) (lf 15369347237) (lf 15369347237)) (lf 114912724033677) (lf 66528373178456)) (node (node (lf 1302673) (lf 1080962874132054068) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 134703731245130) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564368595) (lf 3227941)) (node (node (lf 84022336846697872777953286) (lf 14227767350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 7453205266386399789082) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15772459235) (lf 1106016)) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119008) (lf 7453340383171314171946) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15906480301) (lf 9150503878454858579992))) (node (node (node (lf 1155205) (lf 954857684640120876) (lf 1155205) (lf 1155205)) (node (lf 12416508041) (lf 8855464092651374805076) (lf 12416508041) (lf 12416508041)) (lf 4058707078566841499718) (lf 17248805055)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 7453367386077380771848) (lf 12819226791) (lf 12819226791)) (lf 66526963769429) (lf 3309873)) (node (node (lf 101715631349911) (lf 1053958868151468086) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184537) (lf 936833391868379162) (lf 136902151184537) (lf 136902151184537)) (lf 1099008066820260036) (lf 119855827910746)) (node (node (lf 53330676293663) (lf 1116998268757999680) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 909823888732012592) (lf 55531042086981) (lf 55531042086981)) (lf 16040943847) (lf 9150620972045170425880))) (node (node (node (lf 9739988966106397196292) (lf 119858310889516) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 9150639022727563657306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62127843418129) (lf 3227907)) (node (node (lf 1204243) (lf 8634031088580233429044) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 7453277316283856453644) (lf 132504104607919) (lf 132504104607919)) (lf 122610245066955) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1117018059967332406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8191264183819008819232) (lf 104466155389082) (lf 104466155389082)) (lf 1071983720075411622) (lf 810731499434704920)) (node (node (lf 106113677893777) (lf 125358553464916) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964839556) (lf 7674755366246876266558) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 141303419363505) (lf 8855247889082935050268))) (node (node (node (lf 112711552868493) (lf 9150566939844758159404) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 9150666050922397696102) (lf 1417261) (lf 1417261)) (lf 6107586627) (lf 3260687)) (node (node (lf 10537345157) (lf 8855464075059188760628) (lf 10537345157) (lf 10537345157)) (node (lf 3691405347) (lf 7453205264187376533526) (lf 3691405347) (lf 3691405347)) (lf 1827023) (lf 1053941277911760948)) (node (node (lf 18143888236557) (lf 9150503897146556252218) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 7453250308979743342630) (lf 864796144299262110) (lf 864796144299262110)) (lf 131407411962027) (lf 7822284261949826400280)) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398221003) (lf 936859780147445834) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2007267) (lf 116558702215196))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 131956831289446) (lf 55528357404707) (lf 55528357404707)) (lf 44535388921869) (lf 1728691)) (node (node (lf 774704907479523460) (lf 9150611975841031946284) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26391299309604) (lf 1103492969715548186) (lf 26391299309604) (lf 26391299309604)) (lf 14295916691) (lf 3293463)) (node (node (lf 12147990661) (lf 8855491096656953032756) (lf 12147990661) (lf 12147990661)) (node (lf 12550824083) (lf 909828289865531414) (lf 12550824083) (lf 12550824083)) (lf 53332287299617) (lf 116553870131211)) (node (node (lf 10805813403) (lf 1053944574500405306) (lf 10805813403) (lf 10805813403)) (node (lf 35738289045536) (lf 882796793409601574) (lf 35738289045536) (lf 35738289045536)) (lf 1062978719843958954) (lf 116558433779736))) (node (node (node (lf 1089541) (lf 9150638988642703196188) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150621000632472748108) (lf 125905692565637) (lf 125905692565637)) (lf 1062963875027697804) (lf 140754200461528)) (node (node (lf 1695879) (lf 105565196386356) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 7453160220494521352200) (lf 3154468903) (lf 3154468903)) (lf 14967054535) (lf 3309863)) (node (node (lf 711652314142883974) (lf 15704342582) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 279253416822489110) (lf 7453277323980437848090) (lf 279253416822489110) (lf 279253416822489110)) (lf 15504007331) (lf 15704580202)) (node (node (lf 10805829783) (lf 7822338327135587500096) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 7969903260431649685546) (lf 13624713411) (lf 13624713411)) (lf 62129856897103) (lf 9150539907251877609496))) (node (node (node (lf 73735) (lf 1053936877918666796) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 8855491114249139077204) (lf 828759099600830600) (lf 828759099600830600)) (lf 13893198023) (lf 140753462083774)) (node (node (lf 9731940489) (lf 128654940913716) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 909801898499457032) (lf 35737416605713) (lf 35737416605713)) (lf 14564368537) (lf 3309887)) (node (node (lf 14563942553) (lf 1053962166686400566) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 7453277327278972731424) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 85772107743256)) (node (node (lf 35736342700049) (lf 9150666030031676768320) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289283) (lf 909834889216999492) (lf 117111747289283) (lf 117111747289283)) (lf 8855513644349823500462) (lf 7527046286976412385308))) (node (node (node (lf 106507) (lf 131952938975276) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 1117018059967332448) (lf 129204361732267) (lf 129204361732267)) (lf 12396716473473078755344) (lf 3227913)) (node (node (lf 1466515) (lf 8486484157588052852788) (lf 1466515) (lf 1466515)) (node (lf 132504104607917) (lf 7453340366678639755276) (lf 132504104607917) (lf 132504104607917)) (lf 122060489244826) (lf 3219847)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211743) (lf 7453232293481722200100) (lf 35738356211743) (lf 35738356211743)) (lf 1925227) (lf 9150395792063801491480)) (node (node (lf 864779649745649808) (lf 14630518874) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 891820485338775620) (lf 1663051) (lf 1663051)) (lf 1085498367919390896) (lf 1053928081825644572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457122796149047324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 136355548954736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 43985633099788) (lf 2007253)) (node (node (lf 253969) (lf 12080037940) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 1103492970789290026) (lf 95119232770189) (lf 95119232770189)) (lf 14698569923) (lf 3277083)) (node (node (lf 810733705035399300) (lf 12482723894) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3557179428) (lf 7453376400973216923670) (lf 3557179428) (lf 3557179428)) (lf 53332220182560) (lf 954868683179196480)) (node (node (lf 87971467575436) (lf 8855473085556978401338) (lf 87971467575436) (lf 87971467575436)) (node (lf 141300197744825) (lf 8191264187117543702566) (lf 141300197744825) (lf 141300197744825)) (lf 15906726093) (lf 126454038577176))) (node (node (node (lf 2483134469) (lf 7527082324569524437036) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1026937269984690260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5436465223) (lf 1153058410180837560)) (node (node (lf 927837191354318982) (lf 864790090944610356) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 7453223270889304653832) (lf 11879702699) (lf 11879702699)) (lf 14966907031) (lf 3244331)) (node (node (lf 48929945346057) (lf 981896874993221686) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 882790196339834906) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 16643981323)) (node (node (lf 12819095707) (lf 8412670166292385923136) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 972870984980430890) (lf 14161600707) (lf 14161600707)) (lf 132507192090855) (lf 9150566928849641881624))) (node (node (node (lf 1122439) (lf 9150422824656682041388) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 1053962166686449754) (lf 101166882275464) (lf 101166882275464)) (lf 16040714439) (lf 2105537)) (node (node (lf 10805715081) (lf 918833286473154612) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 7453178237092054122508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 3293511)) (node (node (lf 101715631349897) (lf 126450683084854) (lf 101715631349897) (lf 101715631349897)) (node (lf 32438948806682) (lf 7453367399271520305184) (lf 32438948806682) (lf 32438948806682)) (lf 61029808136231) (lf 7527046284777389129752)) (node (node (lf 87045020344130017658339344) (lf 125358016593996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 972888582535184458) (lf 117111747289221) (lf 117111747289221)) (lf 62129856716849) (lf 810733698457960476))) (node (node (node (lf 1155085) (lf 8633995055385167888428) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 1117021358502264928) (lf 129204361715875) (lf 129204361715875)) (lf 114912791199888) (lf 3195149)) (node (node (lf 12013756563) (lf 1026919677798645812) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 7969903243938975268876) (lf 16174686353) (lf 16174686353)) (lf 1826911) (lf 10470088732)) (node (node (lf 120409073901723) (lf 119859250413626) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 792723701350400036) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 60480320978986) (lf 1026904284635512856)) (node (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 999906876395864132) (lf 120410282221763) (lf 120410282221763)) (lf 974947) (lf 8633913981795782049820)))) (node (node (node (node (lf 1597573) (lf 1053928081825988636) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 1026932871938179148) (lf 125906229436579) (lf 125906229436579)) (lf 130306155323595) (lf 7986798647)) (node (node (lf 647199) (lf 1026919677798301748) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 134703328591940) (lf 792728653582860428) (lf 792728653582860428)) (lf 5906276434) (lf 3244321)) (node (node (lf 954862087519223940) (lf 105559559241782) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622771) (lf 909809595080851478) (lf 12416622771) (lf 12416622771)) (lf 7181492323) (lf 14228185172)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 7453277332776530870314) (lf 141300197695665) (lf 141300197695665)) (lf 16175177901) (lf 7822338305145354944536))) (node (node (node (lf 1122437) (lf 9150395803058917769260) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 1117009263874277460) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6375989319) (lf 17181868268)) (node (node (lf 3288473613) (lf 8855301945472603127860) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 909828288926007304) (lf 11745452199) (lf 11745452199)) (lf 122060287819926) (lf 3211569)) (node (node (lf 12416393367) (lf 116554675683382) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 8191264180520473935898) (lf 136901614280857) (lf 136901614280857)) (lf 55531914428452) (lf 1117009263874179079)) (node (node (lf 14966841503) (lf 9150539929242110165056) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 7453376415266868084784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192058031) (lf 1116976278525444120))) (node (node (node (lf 1122313) (lf 9150449846254446313516) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8855464095949909688410) (lf 58827831877675) (lf 58827831877675)) (lf 62127843434573) (lf 3162371)) (node (node (lf 14027071633) (lf 954862083492184116) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 7453232280287582666764) (lf 132503030849709) (lf 132503030849709)) (lf 51683154083866) (lf 3277151)) (node (node (lf 50031738740763) (lf 1035953265466703926) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 7969885240535582031904) (lf 102816351084699) (lf 102816351084699)) (lf 130857387704486) (lf 8486276976612030644248)) (node (node (lf 88521357631641) (lf 136353133035596) (lf 88521357631641) (lf 88521357631641)) (node (lf 954875284410613892) (lf 7453367415764194721854) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129789599792) (lf 8412526031313100505116))) (node (node (node (lf 81000834017453136398098442) (lf 8634031084182186917932) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944579064430763) (lf 9150639028225121796196) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 131955422757008) (lf 3162383)) (node (node (lf 12147990675) (lf 1116991671688233012) (lf 12147990675) (lf 12147990675)) (node (lf 3691421747) (lf 7453178242589612261398) (lf 3691421747) (lf 3691421747)) (lf 1827035) (lf 12080701492)) (node (node (lf 981886983952629915) (lf 128655343566906) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 7969903257133114802212) (lf 12953575583) (lf 12953575583)) (lf 131407546245291) (lf 8633913979596758794264)) (node (node (lf 15235063971) (lf 15704342624) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 8781560015069509140550) (lf 129207314768067) (lf 129207314768067)) (lf 811059) (lf 8486367050803601473564)))) (node (node (node (node (lf 1335443) (lf 8855464061865049227292) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 8634103159368411021388) (lf 12148056197) (lf 12148056197)) (lf 130306155323533) (lf 8121139304)) (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 134704133898320) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14564368581) (lf 3162407)) (node (node (lf 10256524826167014998022) (lf 14630469686) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307680279) (lf 7453223280784909303834) (lf 34638307680279) (lf 34638307680279)) (lf 15369789635) (lf 15301640199)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 7453367404769078444074) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8855504637150434525356) (lf 8043735262827291246616))) (node (node (node (lf 11074117765) (lf 981879282806997036) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 9150611997831264501844) (lf 12416589989) (lf 12416589989)) (lf 14027448523) (lf 16040845503)) (node (node (lf 5435957257) (lf 119858847760436) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 7453376393276635529224) (lf 16040452263) (lf 16040452263)) (lf 53332287332377) (lf 3162431)) (node (node (lf 101715094462601) (lf 1080980466318344246) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 7453223284083444187168) (lf 16711622809) (lf 16711622809)) (lf 1099008066820260004) (lf 1117012563415990362)) (node (node (lf 18143888220177) (lf 8634103152771341254720) (lf 18143888220177) (lf 18143888220177)) (node (lf 46734412128261) (lf 8781560002974881234992) (lf 46734412128261) (lf 46734412128261)) (lf 16040943823) (lf 8855491081263790243864))) (node (node (node (lf 1188959098322862084) (lf 11543511084) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 9150666044325327929434) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12396644407632502292496) (lf 3252619)) (node (node (lf 1812127763) (lf 8855392017465150701620) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 792710507210866700) (lf 12953460909) (lf 12953460909)) (lf 122610245066907) (lf 3309935)) (node (node (lf 85232590957989897477251082) (lf 1080990361923141686) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816283967642) (lf 909815092638990368) (lf 102816283967642) (lf 102816283967642)) (lf 62129454243941) (lf 98966247473176)) (node (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (node (lf 1468216364241534982) (lf 7969903271426765963326) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 132507191877809) (lf 9150395794262824747036))) (node (node (node (lf 95118293049477) (lf 1026915279752134700) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 9150666053121420951658) (lf 26941055131685) (lf 26941055131685)) (lf 6107586579) (lf 3293455)) (node (node (lf 12147990681) (lf 9150611980239078457396) (lf 12147990681) (lf 12147990681)) (node (lf 12550840499) (lf 7453223278585886048278) (lf 12550840499) (lf 12550840499)) (lf 1826975) (lf 1080962875676033076)) (node (node (lf 2147721242) (lf 8634031091878768312378) (lf 2147721242) (lf 2147721242)) (node (lf 1581121) (lf 7453277330577507614758) (lf 1581121) (lf 1581121)) (lf 131407411765419) (lf 864774697781821464)) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173263995074) (lf 8191327257303536304202) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2007251) (lf 10469769244))))) (node (node (node (node (node (lf 548869) (lf 8633995046589074866204) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (lf 42336231399437) (lf 134155586912434)) (node (node (lf 918820095555379332) (lf 9150638997438796218412) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26391299309580) (lf 134700510019610) (lf 26391299309580) (lf 26391299309580)) (lf 1794259) (lf 3162395)) (node (node (lf 14295474309) (lf 9150639001836842729524) (lf 14295474309) (lf 14295474309)) (node (lf 837768498751226002) (lf 972878684648833046) (lf 837768498751226002) (lf 837768498751226002)) (lf 53332622901328) (lf 119855827861558)) (node (node (lf 88521223397517) (lf 1116994970223116346) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362469408) (lf 7453376409769309945894) (lf 4362469408) (lf 4362469408)) (lf 1071985919098699946) (lf 119856968712216))) (node (node (node (lf 872488965) (lf 9150666010240467468316) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 9150639015030982262860) (lf 125906229436549) (lf 125906229436549)) (lf 1062962225558880396) (lf 140754200461496)) (node (node (lf 1433759) (lf 7527136372163099492404) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 7453178234893030866952) (lf 4228243499) (lf 4228243499)) (lf 14967054487) (lf 3326247)) (node (node (lf 1253401) (lf 16107044918) (lf 1253401) (lf 1253401)) (node (lf 531458844581576742) (lf 909828290133966874) (lf 531458844581576742) (lf 531458844581576742)) (lf 15772442819) (lf 16107233392)) (node (node (lf 12819112095) (lf 8412634137495366893632) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 8191264189316566958122) (lf 14161584323) (lf 14161584323)) (lf 110620845065368920025317422) (lf 981868288093667352))) (node (node (node (lf 188423) (lf 1080958476085542956) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 9150639019429028773972) (lf 101166882275492) (lf 101166882275492)) (lf 14966972619) (lf 15973728446)) (node (node (lf 10805715085) (lf 131953475846196) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 8781559980984648679432) (lf 62126769446957) (lf 62126769446957)) (lf 16711884953) (lf 3350935)) (node (node (lf 12416393353) (lf 1080983764853276726) (lf 12416393353) (lf 12416393353)) (node (lf 34088820293674) (lf 909828290536620064) (lf 34088820293674) (lf 34088820293674)) (lf 65428391796839) (lf 9150287705672744402968)) (node (node (lf 53328528744465) (lf 116561923440716) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311491) (lf 936856486981271620) (lf 125907840311491) (lf 125907840311491)) (lf 1974385) (lf 8486276978811053899804))) (node (node (node (lf 221195) (lf 136350985551916) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 1053968763756265568) (lf 102815948431523) (lf 102815948431523)) (lf 132505178595533) (lf 3260681)) (node (node (lf 1728659) (lf 8634058110177997701172) (lf 1728659) (lf 1728659)) (node (lf 132503030833297) (lf 7453367388276404027404) (lf 132503030833297) (lf 132503030833297)) (lf 122060489179290) (lf 774702707851493400)) (node (node (lf 120407060603027) (lf 9150449853951027707962) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 7453250307880231714852) (lf 34638576148511) (lf 34638576148511)) (lf 61030076801099) (lf 10200989720)) (node (node (lf 864779649745617040) (lf 125358956118106) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 58829979623499) (lf 7674755369545411149892) (lf 58829979623499) (lf 58829979623499)) (lf 9445818464107209818288) (lf 1116978477548355612)))) (node (node (node (node (lf 1106053) (lf 8634031075386093895708) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 8634031101774372962380) (lf 12148056227) (lf 12148056227)) (lf 42336164282380) (lf 2007221)) (node (node (lf 385041) (lf 918833285130797108) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 1103492971191943216) (lf 97318390243469) (lf 97318390243469)) (lf 14698569875) (lf 3293467)) (node (node (lf 954848893111255172) (lf 1026922976333217846) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 434226) (lf 7674755344256643710998) (lf 434226) (lf 434226)) (lf 1859683) (lf 1026926277217255488)) (node (node (lf 1302559) (lf 9150639005135377612858) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 909818391173873702) (lf 106115691323553) (lf 106115691323553)) (lf 15906726061) (lf 128653061865496))) (node (node (node (lf 4630618117) (lf 8043591158634331406380) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1035944469373648980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6376005711) (lf 2105589)) (node (node (lf 1187857) (lf 8412580087702768582708) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 7453232278088559411208) (lf 11879702695) (lf 11879702695)) (lf 122060287918278) (lf 3260715)) (node (node (lf 48930482233353) (lf 112156629106742) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184565) (lf 7453376403172240179226) (lf 136902151184565) (lf 136902151184565)) (lf 57731139018789) (lf 1117004865827602439)) (node (node (lf 14966579355) (lf 8486457142587358347328) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 909828291610361904) (lf 15235342531) (lf 15235342531)) (lf 16175194347) (lf 1026904284635856920))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (node (lf 101166882259080) (lf 1080983764853325914) (lf 101166882259080) (lf 101166882259080)) (lf 16040845519) (lf 17249018097)) (node (node (lf 11879456905) (lf 8412634130898297126964) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 7453205258689818394636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232909840411) (lf 3178833)) (node (node (lf 7969822190145161576584) (lf 128649974775862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276715) (lf 7969876233336327274528) (lf 105015911276715) (lf 105015911276715)) (lf 131407143526599) (lf 7822194189957278826520)) (node (node (lf 87046200935750735069642768) (lf 126457528238156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 999910180299456586) (lf 125907840311429) (lf 125907840311429)) (lf 62129454063665) (lf 98966515908636))) (node (node (node (lf 42334217805837) (lf 9150503889449974857772) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 1117024657037197408) (lf 129205167022243) (lf 129205167022243)) (lf 1080978823360118928) (lf 3244301)) (node (node (lf 14161240211) (lf 1035926877187604532) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 8191264172823892541452) (lf 132504104607889) (lf 132504104607889)) (lf 53332690034767) (lf 1026906486007955484)) (node (node (lf 120409073868947) (lf 12483035194) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 909828290805055524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 60480320782378) (lf 1116976278525100056)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (node (lf 129206375243971) (lf 1071964470836527172) (lf 129206375243971) (lf 129206375243971)) (lf 974931) (lf 9150422815860589019164)))) (node (node (node (node (lf 1204359) (lf 1116978477548699676) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 1053954470105055308) (lf 12148121765) (lf 12148121765)) (lf 114912724082829) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 1035926877187260468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 1103496271471706186) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5704925252) (lf 3277089)) (node (node (lf 954862087519273092) (lf 1026926274868150326) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12148170917) (lf 8781559988681230073878) (lf 12148170917) (lf 12148170917)) (lf 7181459523) (lf 14227767307)) (node (node (lf 2080595991) (lf 119859653066816) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 792726999885283370) (lf 141300197630113) (lf 141300197630113)) (lf 15906676941) (lf 918817893310365720))) (node (node (node (lf 11074084997) (lf 864785690750533676) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 8486529211176512684116) (lf 12416508069) (lf 12416508069)) (lf 7449731143) (lf 17248936159)) (node (node (lf 5435957261) (lf 9150449850652492824628) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 972878683709308936) (lf 12819226795) (lf 12819226795)) (lf 122059885166742) (lf 3244337)) (node (node (lf 14563877015) (lf 1026937269984591926) (lf 14563877015) (lf 14563877015)) (node (lf 12953526425) (lf 909811794104107034) (lf 12953526425) (lf 12953526425)) (lf 125909316706469) (lf 1117009264881107028)) (node (node (lf 8191210140627843104918) (lf 9150566950839874437184) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7969903263730184568880) (lf 1613893) (lf 1613893)) (lf 16175194319) (lf 8634103130781108699160))) (node (node (node (lf 13745036271621) (lf 112161729380396) (lf 13745036271621) (lf 13745036271621)) (node (lf 58827831894059) (lf 9150612001129799385178) (lf 58827831894059) (lf 58827831894059)) (lf 62128917192783) (lf 3187075)) (node (node (lf 14027202705) (lf 8412670159695316156468) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 7453250294686092181516) (lf 12953460911) (lf 12953460911)) (lf 51683154018330) (lf 3318163)) (node (node (lf 50031738707987) (lf 1053967664244621366) (lf 50031738707987) (lf 50031738707987)) (node (lf 104466155454634) (lf 7674755349754201849888) (lf 104466155454634) (lf 104466155454634)) (lf 127008761233574) (lf 8633850929201975492632)) (node (node (lf 106113677910173) (lf 119860995244116) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878448541828) (lf 882809987549134910) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129386946608) (lf 8486313007608072929308))) (node (node (node (lf 95118293082253) (lf 9150539918246993887276) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944578930204834) (lf 9150666049822886068324) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728595) (lf 3211535)) (node (node (lf 14295474323) (lf 8486529193584326639668) (lf 14295474323) (lf 14295474323)) (node (lf 3959857203) (lf 6051252714582900473878) (lf 3959857203) (lf 3959857203)) (lf 14967070879) (lf 981883683873701940)) (node (node (lf 981886983952621714) (lf 131953878499386) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 8191264186018032074788) (lf 12819325103) (lf 12819325103)) (lf 130307900334251) (lf 9150422813661565763608)) (node (node (lf 11476983971) (lf 16107044960) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 7969930299621600002122) (lf 981897982156300482) (lf 981897982156300482)) (lf 679987) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597587) (lf 9150611967044938924060) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 8855464088253328293964) (lf 15369412773) (lf 15369412773)) (lf 130305886822541) (lf 8121139288)) (node (node (lf 1695889) (lf 837768493180338228) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 134705073422430) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109380) (lf 3211559)) (node (node (lf 10256632915856606773254) (lf 786486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 7453232287984164061210) (lf 30239992635415) (lf 30239992635415)) (lf 15369789603) (lf 15301927012)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 882798992432857130) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1957999) (lf 8412670144302153367576))) (node (node (node (lf 1351813) (lf 94564442882092) (lf 1351813) (lf 1351813)) (node (lf 11879620745) (lf 8634112170965712289876) (lf 11879620745) (lf 11879620745)) (lf 14027448519) (lf 17181819102)) (node (node (lf 3288604689) (lf 12080382004) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 7674755336560062316552) (lf 16040583343) (lf 16040583343)) (lf 66526426865689) (lf 3211583)) (node (node (lf 119309428007063) (lf 1117009263874179126) (lf 119309428007063) (lf 119309428007063)) (node (lf 1116998273120764056) (lf 7453232291282698944544) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1099004218327990436) (lf 125353386082400)) (node (node (lf 35736342732825) (lf 9150611986836148224064) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150469) (lf 972874283515314224) (lf 55530505150469) (lf 55530505150469)) (lf 16040943791) (lf 9150638986443679940632))) (node (node (node (lf 1188963496369373188) (lf 125355869110316) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532267570048622602) (lf 1035953265466703968) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 12396716465226540220432) (lf 3318163)) (node (node (lf 5570256915) (lf 9150539922645040398388) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 882806691430170636) (lf 11879686289) (lf 11879686289)) (lf 122610245001371) (lf 3342703)) (node (node (lf 85232590957989897410068490) (lf 1080992560946430006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8781559994178788212768) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 7527082313574408159256)) (node (node (lf 7084274890716363292816) (lf 128657088397396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736546106338197510) (lf 8191264200311683235902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419117745) (lf 10469425180))) (node (node (node (lf 112710479093893) (lf 1053936877919010860) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 1103492968507588616) (lf 26941055131661) (lf 26941055131661)) (lf 1745107) (lf 3162391)) (node (node (lf 14295474329) (lf 8634112153373526245428) (lf 14295474329) (lf 14295474329)) (node (lf 12148170915) (lf 7453232285785140805654) (lf 12148170915) (lf 12148170915)) (lf 53332690018385) (lf 1105974)) (node (node (lf 17594132414476) (lf 9150539925943575281722) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 909828290939273254) (lf 35738356162593) (lf 35738356162593)) (lf 1071986469458690250) (lf 8633941001194523066392)) (node (node (lf 15235113123) (lf 131956697071716) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398212802) (lf 972888577166475338) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2007219) (lf 125354795368476))))) (node (node (node (node (node (lf 286739) (lf 9150503880653881835548) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 131957099724906) (lf 55528357404677) (lf 55528357404677)) (lf 44535388872717) (lf 2040053)) (node (node (lf 918828891648401540) (lf 9150666019036560490540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741830492172) (lf 1103492970118201376) (lf 24741830492172) (lf 24741830492172)) (lf 1728707) (lf 3195163)) (node (node (lf 14295670941) (lf 9150666023434607001652) (lf 14295670941) (lf 14295670941)) (node (lf 1482805) (lf 7453340372176197894166) (lf 1482805) (lf 1482805)) (lf 53332622901280) (lf 9060483126)) (node (node (lf 10537361549) (lf 8486529196882861523002) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 7674755353052736733222) (lf 106115691389105) (lf 106115691389105)) (lf 16175177963) (lf 10201333784))) (node (node (node (lf 2483101701) (lf 810742494550982700) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 9150666036628746534988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1062963875027648652) (lf 1153058410180837560)) (node (node (lf 1695903) (lf 7822284277342989189172) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 828750301493461000) (lf 7449468971) (lf 7449468971)) (lf 14564253847) (lf 3162411)) (node (node (lf 18143619768329) (lf 16643981366) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576726) (lf 7453340374375221149722) (lf 531458844581576726) (lf 531458844581576726)) (lf 15772442787) (lf 16643981319)) (node (node (lf 14966595743) (lf 8633995066380284166208) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 909820590197129258) (lf 15235326147) (lf 15235326147)) (lf 13503521126143666798638) (lf 8412697165899917639704))) (node (node (node (lf 319495) (lf 1116987273641377836) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 9150666041026793046100) (lf 96768164659336) (lf 96768164659336)) (lf 16040714443) (lf 2105593)) (node (node (lf 11879456909) (lf 136351522422836) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 5903633720499123699724) (lf 62126769446929) (lf 62126769446929)) (lf 136903762026649) (lf 3178821)) (node (node (lf 14563877001) (lf 1117012562409111606) (lf 14563877001) (lf 14563877001)) (node (lf 34088820293658) (lf 972878685319921696) (lf 34088820293658) (lf 34088820293658)) (lf 61029942616103) (lf 774702702415675416)) (node (node (lf 53330676293657) (lf 119860458373196) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 909835988728627270) (lf 125908377182403) (lf 125908377182403)) (lf 62129856913489) (lf 8633850931400998748188))) (node (node (node (lf 352267) (lf 7822338316140471222316) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 1117019159478976608) (lf 129204227498147) (lf 129204227498147)) (lf 132505178579089) (lf 3293449)) (node (node (lf 10403111059) (lf 8855419039062914973748) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 7453376395475658784780) (lf 12953460881) (lf 12953460881)) (lf 120410617757850) (lf 10201653272)) (node (node (lf 120409073885339) (lf 112162668904506) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 765702103586127908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61030076604459) (lf 918817891968008216)) (node (node (lf 864779649611399312) (lf 126458467762266) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 58829979639883) (lf 909834883848290372) (lf 58829979639883) (lf 58829979639883)) (lf 1153054011731607728) (lf 837755299040804892)))) (node (node (node (node (lf 1204357) (lf 8855392004271011168284) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 9150539935839179931724) (lf 15369281699) (lf 15369281699)) (lf 43985633050636) (lf 8121147495)) (node (node (lf 647185) (lf 981883680853508148) (lf 647185) (lf 647185)) (node (lf 130304007577741) (lf 134703731900490) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 3178785)) (node (node (lf 954862087519273106) (lf 12885426230) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3557179428) (lf 7969903249436533407766) (lf 3557179428) (lf 3557179428)) (lf 6913040483) (lf 1053947874981527616)) (node (node (lf 2214846491) (lf 9150666026733141884986) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 8781559997477323096102) (lf 141300197744817) (lf 141300197744817)) (lf 16175177957) (lf 131951596797976))) (node (node (node (lf 4630814725) (lf 810742497369554988) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 1053958868151566420) (lf 11745419427) (lf 11745419427)) (lf 7449747535) (lf 2105581)) (node (node (lf 1140957193) (lf 8486367063997741006900) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 7453250292487068925960) (lf 12819243183) (lf 12819243183)) (lf 122060287918230) (lf 3309867)) (node (node (lf 10805780631) (lf 1053954470104891446) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 7674755346455666966554) (lf 12416622745) (lf 12416622745)) (lf 57181383442500) (lf 116557293027412)) (node (node (lf 12819095703) (lf 8634031095177303195712) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 7453340386469849055280) (lf 14161633475) (lf 14161633475)) (lf 132507192090831) (lf 1053925882802733080))) (node (node (node (lf 1368199) (lf 8412580083304722071596) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1117012562409160794) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 17249018049)) (node (node (lf 14026940553) (lf 8633995059783214399540) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 7453223273088327909388) (lf 11879702701) (lf 11879702701)) (lf 50033349713947) (lf 3244369)) (node (node (lf 1269787) (lf 131948912312374) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 882793494874718240) (lf 105015911276699) (lf 105015911276699)) (lf 127008828350631) (lf 8043555118842196099096)) (node (node (lf 87046201075363972919820304) (lf 128656551526476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 111063023288394) (lf 125908377182341) (lf 125908377182341)) (lf 62129789796432) (lf 7527082315773431414812))) (node (node (node (lf 80999653353768227677749252) (lf 8043735273822407524396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 8634112179761805312100) (lf 837765199746654370) (lf 837765199746654370)) (lf 1080978823360118928) (lf 3293453)) (node (node (lf 10537345171) (lf 1053941275965521972) (lf 10537345171) (lf 10537345171)) (node (lf 8855301943827497320592) (lf 909804097522712588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1576312652513787934) (lf 1053928083772227612)) (node (node (lf 837756402579759250) (lf 125356808634426) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575611) (lf 7453340379872779288612) (lf 12953575611) (lf 12953575611)) (lf 58830449360938) (lf 102264782405656)) (node (node (lf 11476967587) (lf 15301640288) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 7674755370644922777670) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 8486529180390187106332) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1117004865827766348) (lf 11611185285) (lf 11611185285)) (lf 112713566560397) (lf 66528440295513)) (node (node (lf 1187975) (lf 1053941275965177908) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 1103503968053215306) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 5906276420) (lf 3195173)) (node (node (lf 1237015) (lf 13690830902) (lf 1237015) (lf 1237015)) (node (lf 12416622757) (lf 972859989864153110) (lf 12416622757) (lf 12416622757)) (lf 15504023779) (lf 14630838362)) (node (node (lf 4228112411) (lf 12885688384) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 909828291207708714) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676909) (lf 8412634115505134338072))) (node (node (node (lf 13221568645) (lf 11543167020) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 8634103163766457532500) (lf 12416589991) (lf 12416589991)) (lf 7449862223) (lf 17248936127)) (node (node (lf 2214731785) (lf 112162266251316) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 7453340364479616499720) (lf 16040452267) (lf 16040452267)) (lf 1777753) (lf 3260721)) (node (node (lf 88520954929289) (lf 1035944469373550646) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 8781559990880253329434) (lf 16711688377) (lf 16711688377)) (lf 130307497435301) (lf 1117009263874179083)) (node (node (lf 1318945) (lf 1026926274868412480) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 8191264192615101841456) (lf 55530505150531) (lf 55530505150531)) (lf 16175194287) (lf 9150611964845915668504))) (node (node (node (lf 9739988966106397196292) (lf 116559775957036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 9150621008329054142554) (lf 58827831861283) (lf 58827831861283)) (lf 62128917192781) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 8486457135990288580660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 765688909446594572) (lf 16174686383) (lf 16174686383)) (lf 50033282596890) (lf 3244399)) (node (node (lf 85231410240267290920763402) (lf 1080989262411497526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 7969903254934091546656) (lf 104466155454618) (lf 104466155454618)) (lf 130857387475110) (lf 9150359763266782461976)) (node (node (lf 106113677893785) (lf 14227865684) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276495052932) (lf 7453376422963449479230) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192107185) (lf 8633886960198017777692))) (node (node (node (lf 112710479126669) (lf 981879283209945132) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944579064422562) (lf 9150639029324633423974) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107603027) (lf 3244303)) (node (node (lf 14295670931) (lf 8634103146174271488052) (lf 14295670931) (lf 14295670931)) (node (lf 3959873587) (lf 828750302432985110) (lf 3959873587) (lf 3959873587)) (lf 14967070927) (lf 98965106982964)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 909817291662245924) (lf 12819325087) (lf 12819325087)) (lf 131407411962059) (lf 105563317338136)) (node (node (lf 12013854883) (lf 16643981408) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576194228418) (lf 8191291228506517274698) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 64877763379250) (lf 112160655638556)))) (node (node (node (node (lf 1597603) (lf 8634112140179386712092) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 9150611993433217990732) (lf 15369281669) (lf 15369281669)) (lf 1062963875027697860) (lf 8121024600)) (node (node (lf 1302663) (lf 8412553066105004310580) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 7453115184498247565320) (lf 3288719399) (lf 3288719399)) (lf 14967054547) (lf 3227943)) (node (node (lf 10268893331) (lf 15301640246) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 828755800259641370) (lf 34638307581975) (lf 34638307581975)) (lf 15772475619) (lf 15301640203)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 7453376411968333201450) (lf 1597507) (lf 1597507)) (lf 62129856929895) (lf 8634031073187070640152))) (node (node (node (lf 1613957) (lf 1026915279751790636) (lf 1613957) (lf 1613957)) (node (lf 12416491657) (lf 8855473099850629562452) (lf 12416491657) (lf 12416491657)) (lf 14966989007) (lf 17181819070)) (node (node (lf 5436088337) (lf 125356405981236) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 7969903241739952013320) (lf 1450033) (lf 1450033)) (lf 66526963769369) (lf 3244351)) (node (node (lf 10805780617) (lf 119853210615862) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 7969741125347505913888) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 128651921014880)) (node (node (lf 53328528777241) (lf 9150620994035402981440) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021381) (lf 909831590682116158) (lf 55531042021381) (lf 55531042021381)) (lf 16040911055) (lf 9150666008041444212760))) (node (node (node (lf 1188963496839159814) (lf 126455380754476) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267569981440010) (lf 1053967664244621408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 101553901350691461298487312) (lf 3178761)) (node (node (lf 1237139) (lf 981883681256456244) (lf 1237139) (lf 1237139)) (node (lf 16174686381) (lf 909828289194442764) (lf 16174686381) (lf 16174686381)) (lf 120410684874907) (lf 3252619)) (node (node (lf 102815008792731) (lf 1117021358502264886) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 7969930276531855818784) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642343) (lf 8412526029114077249560)) (node (node (lf 725166411895472272) (lf 131955623329876) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15503777987) (lf 909831585313407038) (lf 15503777987) (lf 15503777987)) (lf 1153054011731837136) (lf 918820090991263772))) (node (node (node (lf 112711552835717) (lf 1080958476085887020) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 134699570495500) (lf 24741897609229) (lf 24741897609229)) (lf 14698586323) (lf 3227927)) (node (node (lf 12147957893) (lf 8855473082258443518004) (lf 12147957893) (lf 12147957893)) (node (lf 12148170899) (lf 7453250300183650320406) (lf 12148170899) (lf 12148170899)) (lf 53332690018337) (lf 116553870131207)) (node (node (lf 1946370060) (lf 8634058113476532584506) (lf 1946370060) (lf 1946370060)) (node (lf 4362584112) (lf 7453340380972290916390) (lf 4362584112) (lf 4362584112)) (lf 1071986469458690218) (lf 9150449835259330035736)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 8781650089261079969866) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p26192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a761548047032e1a8c1bd869d01b60dae1b5865b0d7d24260698ba1094619dc2158b9e8d470aa40cb80650d46242405c8cf10d3a036c67d8c83168204940f0817702b21a1c37186bd06d52426557834106b22422351c2a9008e065c032837d0d3a036c3518aaf15aa2d0405c8c83004a04940f0817702b2340c34446a38552011c0cb806506821a8a34ec2a9008e019457f8ac9068231e413e869d04b935762c682969ab716b4321c6490c8535666ac8b1d063e2bca6acc065032e35546abcb7b16f22bf456982a10682036c13e815d04ba1b46368868a9aab019402382a9063e2c045518aff159202e41a081ed004a097c6a9c6ab1a071b7c331805a8d871b543614cf18552011c0cb8d031aa631e2351cc7902ba33c43514d538d3e1b7c35f4d5196fa353e18f8b028d0b1b843424d4d8dbe1b8c34c869f0d66082c1168d4b8ab60b2a6a4c0e10041351e0d180aa997f32fc12f4c1d806e30726a2c12500c1350e023822c9a83012c0304d3f818210b404a4d3d847e0a5269dc13b00c134e633c80948297052c0304d3782ee055a67ac04719e934d606a843d015510fe06a843f015534ce0f4822a9a63112c0554d2f85aa02aa696c2d7015534ae06680aa9a530c7c63c4d2782ee0772692c0c90105348e32f805e9a430a8c63c4d1f855602aa172c2e50155347602f8cb303a119de0cb80650ced346e18f8c828cef036c18f86769a33097c00381569a2f32c43554d158d9a1172689c2b704ed344635586df0cfe3432687c0950ce61b8432f805a9a1b010c093811a9a0302646804d0b86be072a367ccb10d9d0c8613d82c886370c8418d85f69a130d0c2fb4d078ce6025263ecc7d0459341635186d50d06047267ec04319f9340e1a08366990f321c3554d018832021267fc04300bd33f6013805699f7049c05b829f190533e6021802900b132861be82cc88c314042304c838086328436a86a30456001c0018c829943010c3338683194133de0bb81cc8d831b643604cf581b606540338341063e055c08c8c8d99361a2232bc00b012a323432b4cf38daa1aba662c0df198933c636a868c99df19d404a4c8f86820254647815699db0ac42ef4ceb9966072a674c043015e01bc02c8cb10cd9046606d811884b3019c12c4ce7855609da672cc9b0d251b4636c86ac8ce31b44362867099c701bc670c6af0daa19ba66fc0c7051a32aa0fac1f5056609da66ec47719b712f42494cd999361aaa33dc67b0129335e17a830c987b112c25a46a78d4e30f41644cd585ea0d2a669c1ed194f329c63c4cd18aba186a667c0c51931333617a8346999711040554cc981861972663c09918e5331602681af0245330e0a5838901960772660c25b197f025464686a8997b1b843534cbb836602aa65cc12700ad32de1bd82cc8d73025435c8c78996b1b7c34f4cb38d2632c636f86628cef011433b4caf85ea0c2a656c0d303c919de04a86770cb7196c33f811c993b1aa464e82ca987300cc61c466b8dc619aa655c03b010532a6033804703da328c653c25b0d3b1a743e2c6e30d511ae635c869e8d97011c651469b831e05e404a80710ce61b84334465d8062020a32ac7c50faa081440b40058d361a8c32a865d0cbe1b2c0024ca58cee0252002c00500b51b2636f86c8994707b41164ca180ae000408c4c9f80de0b243358c9d8dc61aca64dc6df0cfd1ae636f867687bb197435c4005800a0f7264cc18918e5325e370867c991701146454c958db21a2a649c6e10d3532460f78276991f1a1c646c6e30ce931d60e5809518ea1a3a645c0db1913025433b8c878cb619fc08d4c8581be048a340c6810db21a82641c11900ae19f4370865e990319743514c7f8a2215a263ec6a3012a197433d4c7b856a09ca63cc1ed045531de073817498eb1b843394c738072020a638c49b022131be10e8a1c98db19242d8863e8c4f182c260862683ef07dc0fc860498d7076c173839c861308041844c69837e141a633c077084d31961da842698c705440bd46238c0e19343114c6183e6008262fc47709a531760e3838098b707041c04c59889e177a62bc64f0c0e0cdc3134c558c0e188a629c35706b20c041384c51989e181216cc2ed05b202aa627c01b003a14a2626c1fd056e09c2625c1d900ee062a363c2b504dd194e16381c3070911ce2ca83c9083d0f0623b847b0782002c36386e10ca511a6234809d08e53126304849c988f191c3124c45801e00741e94c4383e207bc1ad4c4186ae0d6c0f78c3f856a09c2613c3a9184d288622183a907f92876306832b0631286650c8a1d0ab615845114a1d944e15745104a19943e28742af8a18987b1b8435846bb8dc21aea61dc64b0c6530e602580cb027e018261bc6d90d0130d617d83189867028c01041f383e207cc3024c31888a0ff2617c0cb034604dc0ee4c2d889a02aa315c5ff095d079e327862a83c3079c04c81e09857181c3134c29887e11c2613c44307e93096306821d0a81308e21e8c2180a20e841f04c1f887a11c260ec04b019e0182112c4870912180c2fd83190427089410980209837184460cc4bf0c39305e1f284d0982b0adc1394c1383ea09ba608c5990c65303e1f284d6981b03b40b84c0b8c221872241c48109060082604c61d180f17bc1854c05858a1752601c2f706be0d12600c1f5056608ca141c2c50505) (q (ReplayFast.packedGroup 6 0x134642465d818a077a0aec14b02ba2c8c5bd8b93055207b432e8ad901be04dc5a180b102f2344413f8b69047e2eb209bc04d034604dc091465d99a62eb20aec14b05421a0c32e8b2100ca05745a080bd06fa34a456a81791a7634cc5cb4d3b804600d45b28281193d34ce09d804d01be048c04c80609a53334c5cb4d2789fe2e8a682c5990529338e02386ab1a9a1aa232ec2a100ce07b40ae865d1a0a2b2c58c827d0d67096c35486e30d66338a682c1ed0542341456f8b451a4702cc13e81791a2133c6678827d15bd34160f68d0504fa09ec68cc23f159d341609d82a100ce0d0412f86a90dc61acc35586df0d32338c56680b31a2200cc6824d1180ce0d0412f86af0daa19bc351800100dd338e1508ce29a0b05dc56680df02160c1c18b8b3b0056082232ec65d19a62c9232ec1ed00ce011c15081970682097c35486af0dc61b5433a86910d1a1974351815b01b2334c150804d168a04c405e837d039e048c04a81b109da2f3232ec0c302ee197413c8cd319e31aa437186b305422d14671c0bd06fa0b22669c0310186013469d4cb984b61aa435786e30daa1acc33782c900de0dec6934cab84fa09ec56746a380ce065c1a086a302ad1a0e5bc8b1d02ba2cf41be80bd06820a843418b7c994f14045c54c7980ce1a5434886d90dc61ab43438d188d07019c11f8b6303d609ec353825e82bb01340d181370246003c0ae432199c609720aec04d026e032c030414b82ba0c845bf8baf164e2e64583829f00ca07b40a58b49017a1a0c571827d02f2096c35786d50cde01bc0158c988d072efc59380db032a019463c80310186012c6a28682921324245ef4c7984f608fc5b7468383da0a7c02386828297052c5718c7919332dbc11f8bbe98f30a7c03281ed04fa096c35486e30d661aac36f8699016600ac65482cb0416156c5ef414b82962efa484c54917ad052e01880cb0096052a190c32116462dec5c98b010cef01940cb834101b6011c15481ed063e33c2190c2a1064219dc63c82a100ce07b44848af315920d0412f86ab0d521b7c37186990d3e1acc581827d016607b4023823f15f600ac65182cb0416156c5894909863e07b4033804705422424565827d194d242618f81ed00ce011c1508341121119de1508b79163a2bf45698067032e0d0406d827d04ba1abc36a868d02ae05e461c8b3c86430a8433b832118f32c8457f8197063e2e5c06d80471a0a011c11f8d3316c90c86150832115e60c7c0f68067008e31e434f86df0d56096c13d8b1b047e2c92190c1ed00ce011c150834104be1aac35486df0dc61a7c3598321017a34a401880c300962c0c0a58af88643011c1508c791aa20c7c64c823f15f22bec1be832099330624061865d006202142cc8d3c8233065c023831f023119de33b8b1c971b036c34ec045190d19de33b81250cfd1a2e5b1823f16f919fe018804b0186018233bcafd01b601140cb8b790682030c150867702ee321c35f467795fa036c02281970682019c15081570d121a2c36f86d90cfe1ab408c825f1aa207ac116c23f16c505760ae822d16fe2ebc5938b99156e2c1c14f806503da02e434e8125024e2d2406286768d3b036c0ca81ed00ca0a7c0238b8d0d3a2d225c6c0c5193209e4341467d81b6065432f86e10cfa343202fc0b900bd1a7609380b9008e046c33e86e11a45117e69f842d0a0219cc370868f0d9a0744162845e8cef062464c827904b61aa437186b30cee0b22341cc8704b508b60ae822d16f62de45568b1d15fa019c1a0819701b61a0c0ab81770d3a2cf40938d110172010c03382a104be1afc00180c9170e015c5c686630b9a1b7c35a8ca08d3b05dc15080c50d7e1aa437186bd0086321c092869c8d7f019c12f825d03d609e46558b628d0702e4021834100ce0a84344868b0dbe1b6433186ad04be09740018279199e32e459e436b823a1a0c361836c845b057402382a906d6354418f8af316022a8c57f8065032e0d040f6825f0d561aa436f86e30cc61a7c33a86bd045a150c35f8b1119a62be46abc37d06d1334e0cb80c5034e334c1bd8d558312354e0a081dc99a70aa41b446bf8172025469f8433161a2c2c6118b090cb700a402d436b8552011c1b58aa516462c84579806703da066c67d8c7916321a7c36f86ab199e09e412d436b8552011c0328cd3032e0aa45c98aff155e33ec05c8b41190604940c4836b03c1057635f815d1aa2196c5bd8b79155a2c7456982a100ce0d0405c8197004a09f412e86a90d5e1b8c36a86bd0cde01bc0bb8179167a050434e4d0385420da234ec2a106d219de1bd81e08cb70c7c6aa8af282bb1afc34e86bf02ba01940cb867716f62de45568afd15a60a841a0804301b609f432d825c8cef065c0328047055219dc5c98b01068207b406d8cf184be196e32d86aa8cef0aa402380650cee334e1a081ed1213097c35586df0d3e31e233bc2a9032e2bfc5578cfb01722d04641812502562e8c1b58677034e24240f24677832e02e467d8b41174a0aa433b842909da10b44a68ba11ab6034c238436b81b60aa4023819706f60daa35fcb7f175e2c9c5cc8ab715c6011c14f806503da02e4012827d1aa6096a0aecd5902ba1a7658e8b2315962c8402382a900c609f4669415d9ab201940cb8d57032e0194154869d17262c041a081ed01b60574351c6d104bd) (ReplayFast.packedGroup 6 0x321e32d8afd024e321605e8c7d8cfa33fa638c3a107ad11ce01c81150216020c044801b019211cc1134c4784b630de3558cb119fd30d609380db00b2197c64b86b098530e2c323833c983f07ac0138c0184b6345c02c468b89da134209dca91167a02f414e813b15a609f40bc868b176f00ac0f5822d80de338412d413b967a19fc5be8125031e04ec57e80db045a0a7413d81eb0d3b1a7412d4bb59936046a576c06704f607ac04a4a9180be2a445be835d15a62bb45b180b304fa069414e8389028208fc556802503ca026c1bc833f04ba2ebe68b805a95db02cc13e81b700ce07ac573c381012910761d383a50c0900ee01d8291083a021a3ddc03b05221eec043858b0eaa0b143be47bb80760a4404385910b161eea548cb7d00be19760d281410cb92a360d281e48dc70164370c65f192e046a36fc6990d551b7628d80208db7326c08e46a184561a8461b811c8db31aac65a86868dab05dc041465d8312197235ec25f0f8a1af222fc0c108bd0dae0cf836a833b067464346d38332322a35bc0430d6d025614e80948d8b011c63e469b81621a6a1e0c479078101260198d40800b012400246a3854a1a8a230c42d08c1018e0318ce88d67014469a46b183223432357c19119f51aa61518ca880b7010c02d405d8086017202cc04300b1055e03281568457011c115425b80ce096a0acc06502b101be031806e87b701241ed415b80ca056a08ec0450239046e022811a80e3018c038407380c601ca353c4570811097e033825e84bb019c12e400b8dbe002a34cc6df0d311a5e3708d068d2b1b1436e46938daa1b6a348c6d90da51a3636c86948cb31b8c34b400b8cb2002a02bc0b70086015a1b3c341032e0a941b34687808e348233cc1a5198519d63038c4683cf181c0f34673819e307a331c0d3185114ee304853a8467013c11943e180a20f82091c04d024514e630485388a8318242a0453d8c1214f229fc6090a7d1276305849c8633183418c46258c0e1892314c6070c51196e0998cc48943183461a415d809e30020a5c41b0c65018615e8cca80bf052c0ae8b7f175e2c9c5cc829f00ca07b46948b49017a017c571827d02f2096c35786d50cde01bc012802b19322ada02fcbaf1a522d24593818f173201940308ab700be04cc5df40958d4e096a02fc0df017a0a7c0238a91009a048c0d88bdd0cb609e413d8cc716de05dc02f812d177e2f6c18b84a080bf02f402f865f0cc61b8436f86730d2602540e6843309fe19e232dc1ed053e011c12d8ca90d561aa42a186df0dc6198c33a80951a7e10cc5ec8bd71846196c5e9406180c204ec5df40618062030c02680608cf32f6c2538bd686fb184c2fb43218b2a18ca0aec14b009a057433c832116462ac45468b7b17262b64032819700860aa41a081ed015e097c35486af0dc61b5433a86910d1a025406f8bad06fa2d0c0bc8d1102b609e413f813316d2048c18b81b109422edc5da84ed025a07321bec04d034604e40914321854234a41908b1d15962c8458c806304fa07b43594321854201940cb8321008e1a1c5578a8b15aa2d0405c802506fa05e464f827905022d9402b812d172e2e8c18b8125094300f406f804d094e128408881f30936089c010851b0765015e67580568d0f011c0cb8065054201341a081ed0d62037c12f81230d561aa40d886df0dc6198c33a8c71017202546788aed0d46000402b868715cd2bb605c804702ee3214573802500b52bae2368b5495cf2b34576812d08662bac2538ae6990b011c67e8057004600940858317159d31c61508aa91a462a7a343c27d1a210c8603282a116f22ab459e8ad3068202e40bc802504fa0c8233cc15d029619e45918ab116f62e4c03281970682010c15481ed04be1aa435786e30daa19d4348868d175a1a1c5a180b7012a04cc06f80b700ca013409181b119462edc0bb843302b62ecc27684a7039a04b45da4687809a068c09c812301b2334a33cc15d02961a1c5908b79155e01940cb8047190a2d0433c8133172d1ade2818d1c8d3f1494010467981be00e4150804d024619e40968b9717461a7c013802916ca2e6c18b8c708cf306c45d280a701320df405c82a10cf207440e5850109fe05dc5d08ba31a021a7c0148b9a8cf302e415086930d2a1b7c36c86630cf21adc02b8d3f194200a45d085c5173610642364c85990a04e45cb469f8172129c2528b9f174a10cc687468782ba052c69986870d3e1ac40998b248d6307b403382a1032e0d0412f86a90dc61af40998d5716891a7e0998b7c8d0f0134343804703da1a7c5528b1901be048c59281b11666029c04c80df00720df40c980b900ce0a8465181771a061b8c354825b04f209ec0438b1b062e044468280950ce61b8434786b1039e328428085c508e22cba682c47d150610b42198b2f165a1064253849c9a0719d43488095039610cc0968b2d094e2cc2651c0990072042c6638085062e341234fc1ed008e019c150804d032e0d0412f86ab0d521b7c37186630d3e19d435e80df024606c469b80b9012a328c2a18d0306fa2d6469f843316aa2d44611865b1695340e0cb8d029a6f065c1508d5715511a1e03382a1009a2c7459e819706820df406f8123013234ec37186870d52097c35f80071a6d34ee35e83689a67052c694c12f1909334e06286a302ee077a642c1a30d07))) (q (q (ReplayFast.packedGroup 6 0x19c5d98127161a173464e8279010e0ffc0e88429085610bc2168b0b162a322c5884bb38cb6063c05e80cb0c4209e40418177152231f457d4a91817a0c5c67f87bb817a199434681cb06f60cf461487bb0d1f181c31940c180be00d40608b18823713fc0e68ce5023511762a486a8873f04ec58e42cd8a8e15245dd8ceb176505160a2867e83a31a5c68a41cf81e6083401040b9806a02f40c7813b03da011c14e806700be02e404d80990186032455e81cf024a052455f8503194619ec34b8cf30d1e097c54881d0839f02f40c781ed008e0a740338ca30cf61a5c67983dd0d1e096c12f827904f60cfc5558379062e0dec23982cd02ee172c0e78ac50a0232da05cc05f027600d432d8039017a063c0f68047053a019c68b8aa301b60e7c0928149157e117455e80b919111b5631c86328173196c55180db14fa00e436a8279010e106c31986370c7202e236ac1ed053a1a7222ec0671a02140c33d869719e61a3c12d81cd04f21b521cfc05f027600d432d8d17154629f401c80bd031e07b4023829d00ce340c0948abf08ba2af41cf867b19e6332a1cfc45d157a196c55180db14fa00e41cf8aab062e344413c8087083634861c586329a2310a453e81ed0d5232742a185c50b462b1415e85c30c6e3444319858b010d0e7e21481ed008e0a74033827b0d52096c64e85430d56168c562863b158210cc55d8c2315720f84017839f0015117601c81ed008e0a740338d010cf61a5c67986cd04b609e404383ff1586173422e4d0380be04ec01a865b1a2e2a8c06d8a7d007202f40c781ed008e0a740338d031a022af4690817719a6332e12d827904f6021c555841b062e332a690c05f1a2e29f468e82469a0729f401c80bd053a019c33d869719e61a3c12d827904f6020c5558177062e072c614837b0f7618ca680c429085a10ac2178ac115762b14645c1b300a2322a646c1451a810566276811b191a0562669c18f0d561ab43e28c9b192a1a346778159039a13b4560863b158a10d408d8abb198712ac5514cb78c762b020edc3dd196e32a205ccac1086e2b1204ac343064d014e5628547158500d609d81ed00ce017c1ae80350172014c6818053006a02e409d829d00be069404a809b198604940ed8ca90cbe0164012814115bd330e05c81ed053a330c56f827d004a2ebe5d7825a998702e40f6829d00ce0d741c4865b1a0206940f68ac9032a036c600825f0d5a32540ab817703c132e602c802515bd32a60f68cbd188f097c600c33f06f102560298035017204ec0f6829d00be0254092814115be09f40128c0095d734e434884ee812b07b40d2809501822b7a310c0b9059307b40f9c29d188d025605c829d00ce09f40128cb880a700d405c813b00be0b245a28053013602640648b550cb62be40ca81ed008e0a74033809504be0cfc1bc837b198619ec1ee8d21059902563e28cc319dd014e164805f027600d469b81250cb62be40ca812b16ae025405381b316b200e454380b900a6017c65481f3010e18845aa841b0c660e2c18b82468c432a1c05c81ed008e0a74033842d0cf632946798cb104b609ec59d8317071618cc01d8b4b0052016a0f9c1ed008e0a7403382790102096c64e87c50b8a33bc2168aea812b196c57c8039150e02e46548177012a09e413d808716760c5c1c586330b2a089c00d8111093207ca1c5c38b0c420cf204ac0db032a07b4023829d00ce1aa412d8095193a1ab43e2837b192a33bc0ab8cd3067e02841bc4ca980722a1c05c81ed053a020c68e82791676096c0138ca89a6f0b2401a805f168a196c57c80db032a34d605c8d338dc233fa368c1570da2097a690c5cd16b5347618b84731a230a44665cc290c65330e217842d16ba18ec5ac42c9806a017c1648d2100a6092a573c1f3044d0b260d280b9199e062413c82c906f62b9606281e2819702e414e827b183d03060d28d1c806b04ec0f6806700be0d746618d11006a2b3413e80b315cd00d60928035018202cc54f8ae9183a2b9456f81ed053a08fc6558acf04b600bc3558699041614b4577403583da019c1ae80351a022a7a01ac12506ba032c66580351a8134c65748bb716e1344666181251a2219fc5544d2386f20af431e4d1180be330c6888ab31a4303140d281251a3b0e240f24d11818a049464f4cc3998602cc6888acd18722a7a688ccc3015a34445548b451a2f051464f4d1180be30e432e8ab29a1b169c5624d078836021a682ca8f179e18cc2a38ce18c6e2f42661c13b03da019c02f835d19863384681cacd1a0309f45734ce183da0a746708a9f04fa096c3558c9b1a522a8c67dc19519e3036c08d4ce186ba338411f8adf04fa07b40338ae699d70af46984ce186ba332e0f6838100ce2bb404a827d159d330e09d805f007233845438aa9018633a46618087199609ec3aa858b0c6618dc2c04cc383da09e43548c9d19860a542c685970f6a156c5ad4ce9828a2d12670c1ed00ce06940628ccf031209e404a837b03ba04fc0a08ab2993b0a7464e825a99a710a42d180ab057a2d72665cb3b198708fc5a24ca999c62d6a651c42d085e2b0431d8ac49943162c319414b9502052c5864c9f80623502645c2bd0155321e1ae838095230cfc1bd837882772a4459e805f02762ab46438b7c8d6b074422a82cc85930a7403382c9012a1ad40018cb100b1) (ReplayFast.packedGroup 6 0x49409381448183063c64280bd160606bc060809b01922f2411f8cfe8183032c5b68039017a07b414f804703e62f2406080870832106c5e1802900b2197c64982cb9a0a1b2a060ca8f03da019c14f804704f2030412d8c9d0d521f1467785a319c107ce01c80bd00ce07cc13c8083010e05dc1ff845f179a0b2c2528bca8597140c67f8cb3039908fe05e8067053e011c333411b818600c408d81251a8105166628b02823702e411f80b9027600d40a282790062030c043829f0596063c06d805f017a019c0238c9f028e2f2c08d8bcd191206cc54780c3009610a405582bd17a210bc5e4841b0da90b2e01a813b017205dc6648279028a08fe0618c9f02622c0a0a2c18f053e07b45c6825a8173017c05c814516f62c8c5c98ad905962d0c0c780b1047e2ac421c80250cb6118c580423f95b22dec1518b23168605e405882cd047e2da2166c27f176d0b2e5c98ad9034a0e2461c8ab1015e00945dc82a300b6197c6498ca90d96028404d82cc845b0094057822c828b02e402f813b053e051405e82cb16422b2c0f6827d04b61aac658865b15e60e7c5528025024e01621cfc0bd164207b414f8acb04fa096c11f8b1b0056338c59a42cb859614d456a8537024e0e7a29bc02502f2063c05e805700b2197c342865b15fe036c3578c0302ad14d614f81ed0a6a00940ed45358cb602f4564812718f90f7629a8604859702f41658ad5155e05e411f83dd00562d92239c40700e10f7614f823f174e2d940f4828100de19b43378699196a0f741058d4b1a850b2e0c78065017a0a7c02381ed0596188401180010cba11cc29b465d8c42008c09281ed017a0a7c094865d153e2afc13e8179176e00b412d8aab157233cc18b849b0cde0444039801d07fe0f4a32ec001004607b40c78065017a0a7c023847388e609f40bc802d04b61f1467780bd04fa07b414f825b19e619bc0398c9d08a61022310c1ed053e076c54f86210cb62b22310c29f03da076c01980db08e7346409281ed031e02f414f8aed06f606f43688d41067e026c04c837885970a7c16584730a6f196c5514473817a196c564827d02f22edc11f8afa859707b414f80470596008c29b8473019e323229bc0db00ca02f454f827d02f2334c12d447383da02f414f823f195632742398179176e34c42e68b7688e72ba4567827b193a173457742cb83da02f414f81db153e34640f6829f04f6096c6718aee83b702f40bc827d0459051609d829f0172017c0a28b2115962c640f6827d0166096c3558cb103b62a94012805a83b708fc33c8b1b02ee2eda0a2c13b053e011c05c805f006a2b545a080b3028a2abc165839f024a0e240d28065032a32b456a80251742076c68742cb828a2abc05982cb073f196c57f42cb804a016432f8c9719f50516059829f047e19e45b2817703d20a04015806f0cda19bc34c8cb507ba082c6a182cb0ab62e9a09dcb1d02762de205cc05f028a02e45918ab10cba2d0c21c839e88c7036c3714439824e10e21cfc0b7031e0e7c21cc65b16010e7e06d8d3287171b8402e431d887a11aa05cc14500be02e45908aaf0cb62bfc0ca80db0cba2d04093865b1a6a2bfa148c6e119f9076e217842d175218ec5d241d185ea0d120a5c389018a06940a4c13903c90306148863281730744064839f03da0a740a2805f06ba030405e80b9154a00e432d8af3024e1abc0c8831d03b609e40438419165200a402c865f197a0d1c12f40b983a2032406080bd073e017c05c865b029204940968127161e2c4c32d80390192113c21c827904f6021c57d83170716052a21cc1ed053a096c35486ab0a8615246588b0b00b6308c0148b0883b702f406481ed008e0a74033825b193a1aac3e285c51962326c677805908520004014846d08321ac458441498196196c01c818f017a03242278047053a019c31082790106021c0bb8419190a2c2457d8b1319f20c5c32f86650f76324c34b868d02921b2c0e68b0f0a92151c27f843881832a4406041d183a203141cf814500be118c0ed8aa5165e196c57981270d9e2cd20edc1d1018a118c056839f053a017c05c818f03b6049432d81490a6e1b3c23946678cbe1994333869719521a341ee837b0d6911ce0568099013611cc5fe453798fa2c32239c6b706f60b2667f8ca90cbd076e05681ed0072196c164812d024e2a045868b0f175e2bec23982790a6e2c240148b13015a026404d829d0b9a076c02d4537862e126c088801b044e14dc690447383da32742e68b128593196c16486cf190a2c4a164c65b059209e40658039015a2a545b88b0d062e11cc03b867d00b230a4014863317ca14dc113801f07a91b3e056809901360a742e68cff03b7197c0ed866688c700d458c41d183a204941cf81ed028a017c54880bd08c62a9459780390cb605245798b310322140c0f98cff04f21994041868d19ed118e0e88a91073e017c05c8039024a196c0a482c904f2021c1ff80bd190a2c345898b0f0b9a140c67f86cf08c50b2605e82c89777036c3584a91806a050458c41d1828a017c06081d115062a9432d8af3024e06440658b1b1a3a05dc5484bb385ee0d1a0e8c0c1073e017c05c803903a12ebe14e827b004e2eba0e8c18f017a196c0e88a991626049c0658b77062e34740bb87bb00b230a4014863300762f9a0e8c65b031e02f40f68047053a)) (q (ReplayFast.packedGroup 6 0x12c15782a303da019c0238b450b4606cc5e686d3033a10dc216825b17a22f2413c85db06e60bba2d1c2a300ce011c055842903b60dec63a4537848211ac15782a303da019c023817700de01c413c81b304b61aac3e28c9b19de33c429acb11086e10cc2168b1516162f242ed8672833b036c0ce446b831e065457c406380c60e341578137834a0de409b80e906b5076e15181ed00ce011c33d8cf3188d018e0ed817700c6118e0d2838d055e0a8c22fc1ed08a7065406d845198021b420edc1a5055e19e458182a303da011c0ca8adf00e3012c0338cc9015609e42148cc0805f008c15181ed00ce011c01a802f019a031c06880d5154a2adc5548a9f01222af41a0817918f21b4412f81db039a00043e2866919de1144038402f806a00bc06cc0d9154910661c88b2481b30904592402f80460a8c0f68067008e00d401780d9012210642298ab715520d043518c7904be03740e686ad0f8a3254677868b02b5114e15182cd047a09045b64439847a2bea20cc2a303da05dc0bc8aa9169200cc1a0825f0d56326c34c811915f2037c098823d02162cec183802b04fe082206cc41901b22adc67a8d291545036615182cd19320a8c0f683410d46097c06c86ab196a04dc1534419854607b40bb839f156e0d0412f86ab0d5a326c360811902962a8c0d1812f03b90e7e20c82a303da0d0412f86ab0d5a32d436082a7029630ba153c24100c33544343402f80460a8c0f68067008e00d4017806101220a9c55b8aa9068233d463c825f1546073435687c5009a3254677815b085213b456081b1095602ac55d82b1086a2b12153c035085e008c01a8419006233d4128806384822c0a030c02f00460a8c0f6803500c22adc54f834119ea097c55186ad034604bc360818902960772030c02f004607b40308ae30d4633d406c8137159101860308189054d01860c48060805f00d401182a303da018c1cf8091005e2adc554834104be1aac356835919361b0408c8aa306d2070455981330ee100be017842f84822b7a017c09102ee0a8c0f68067008e332413c825b0f8a33bc017841984822efa017c04b085202ac0f682a302ee332413c825b0d5632d4018808519be10bc20c82a304822db45e78bc30a5a00bc08d442f885e06c41208bcd085a2f22217c6870482353a1cfc06302ee008c15181ed00ce011c1538ab70682065c12f86ab0f8a326c677811908522a8c0268d46854f008c15181ed00ce011c01a804b054e2b8c1a0819704be1aac3e28c9b19de04642148d4715910a9e15181ed199209e412d86ab19360b6c6178241177e0464581425d832e0654583406380460a8c0f680350562018c55b8a9f068201bc12f828f0d560d642c08c9b0ee6046455181331565018e15181ed00c62b8c1a0803304be1aac64d8119159209460988d4080c705dc0314091832e063c5a4406f82ee31ca030c035014a01840f14063859e3322030c2d107222b7c6648ab2804700d458e8b7901722ab40118ad3004a02bc03082af04ba024459e818f085e0e7c03780d5170e0164031865f0cca0944342868d02ae056c0e680dd087101be1538b8f031e02bc01280590cbe198433286850cd61a3403781cd04f20944177815702b6176c06e8b8708731404268442f870e2df2048c035163a2de405c8aad00462b4c030825d015e0094068838d034a0e7c04880590cbe1984342866b00de09440ab80db15fa04bc0f2439f806a2de405c802315a6018458e839f1559106e2878532873f097405782cd16c608ec5be425d82ee05e459e80d1071a06940ee814116f9018605c8aad00462b4c0578b79163a2dfc0018b1d16f202e4556802315a602bc012803500b205e459e80d102ee2dfc0cb8341054a02bc02180650cbe32f435d869704ba09e4030814b05de106c5c385db171e10dc1cf441b885a0e7e5c581a703c5052e1bd839106ce34a46a8406181a2029415881e30077192c31f4023806a031c05c8aad00862c740328b791512052c59e818f016e0e7c0018b7f055e0184011802700522d8c5c0828d0076021c3198419071e2e1c17785d919fe2e3c32f82a7085e1a5a030c0b7031e010c03280590cbe19946588c970d1a07340308bbb15f90ffe0d9837880c301340d780ab085232941538b8f00c201cc6538b868007076c32f80590002000c35141db86820a943428cbd03b6001c12f439f816e031c0bb8cdf16c600e40418279051e307c15282a716fe2e3c54482bd8c6e18ca0a5c14b16f908fe2c8822d8c9218ca0a5c189029507ce11d8b6283b70d040cb8156829700d458e8b790172076c5bf8aad19be2d8c013814b15fa065406d838a83b72ab466f8b63004e031c15283410d7e1aac658805c817302e45be4145855e06cc21f413b8b2218ca08dc1eb04b61b7c10540cf821a045407183188173090401ac0b9006a2eb2065c4330d8901860d7804d00c100d605c8035172d0306012817900ad01ce15e8c2c80bf14642c1403581722c940608125027607b414f805f04fa096c679866f0166019c02380b9006a063c0bc81db0cf608b4039802d15662f0c60e8bc908a63272060c0b9164a04ec0f6829f00be09f412d8cf30cde1ab434680b300ce011c05c8035031e05e40e6867b045a01cc21483ff08a22acc5e480cf08d5017e05c8b2501722b7c01a813b0172017c08d8ab30182) (ReplayFast.packedGroup 6 0x18ca017c43d07c1009601a802501b100ae296811a804b000c0568023006a0094017802b153e02c45548ab30cb601c4551402b848201cc12082af015a0e340d2813f047a07740bb8463026e023456f8b6d162602d4015827f1792046c60e852d161100be0178ab3015a0e1c32d8aa301822aa405f8abd01b60abc1c381ed0116018a060c1a51aa900be01781af01be04c4091402f815a0234017824101162d1405f8bc9048200e40498149055e07b458180db176a1aac12d827905de19240604149871e0306547863281270a3c683402f831200ba039cadf01622d12031cbb5011e023405686ab0dae096c13c82ef0b8a176c6864057968a02fc5e4402f848207b46648279051e096c3558cb5059500960018023006a00bc012805700c62a7c0588aa880c700cc1208062804b00bc0118003011e022c046803500e62aa455981ed156e0d0412f86ad0d221aac65a802501be04cc365812303622b0456185491576129c55f84ff09dd01ce01c8241177e018e0f6808d0682097c3558cb5015a1a1c1288d4e805f00d40118003011a02b401780631566023409f823d00e62b8c5b78bdf016a00ac13f811b17b214b460e8bd280e707b41a0825f0d5632d469482a680c702341208d29004900be0c4839f005e2aca02bcae301622d22017c063048200960f68ab715460d0408c8cd904bd000e01a8003005e009402b8b9680b316d431e40579642196c57f80db032a08ec1488b64804b000c5cb8003004600bc01a8b211732015c56a802500b2199434681970552197c6498d1b15fe08ec5b28ba703d2350c2a48b9f0266037c6948123168206c42538179039a349c5d2405797322c8406382a9032e346c57f804d00ca011c11d8b65174e07a40138cfd0cbe198464986970cb2350c21485430a8e15245d48b9f056202ac0d181b116822e942168ba10bb6308c5cd852d041609e4177837b00ae05dc663402f800600d4557800584822e5a001c023006a00bc001800506ca001459280c7055e0a8c1c3823b163633f4039865f031a32a2039c2af0546019c0238c1f19fa09e432f82ef0d2e32a403781b3166500160608199031e0a8c002807308d62b345ac802500b2197c64986cb0c762d742a584ab16a101ce00281490182063415782a3071a072a002c0c1031a0abc1518005071a0b22002c0c70332063c049818d055e0a8c2358b59009a1974039844916ba2d442a580050d950526060818d055e0a8c1c382c88183052412e815906ba0afc56f8b4506fe030212ec14902b20abc151838d034a072e654865f197105660f682a3186e097c19f82af070e14dc0e5823b03da0a8c61b825b0c42019c02385d90cbe199434b8ca90d1a06cc59d825d15f605645ba4621804e09fc5648c351599176667e8059004a2b3a0e5c387055e06941bc414982920a8c023806719fe197c34b81ed197a096c13c825f067e19943468621168a0abc06384290cba00e4041817703960dec2ec465d809a06bc055462199fe197c15181ed197a096c13c825f067e1994346804700ce1a5c06382af070e14dc2ecc2ef06f206cc3248039198e021c0bb85910c662a1c5408a9702b3073406d815882930abc151838d034a0b22001c02f000600d4011814906cb2b2c15181ed186e096c13f8b1b04762c920a4cb270292064c58c83650cbe33f458d818919bd0d9615181ed192632f4343836504bd0526593814916322c9415181ed0bb2188432f8665192632f434686871a16097a310ccfd04762c6a2ecc0c7054605dc66f8b1b183e09e46394149964a0e440638b270546346c57981a3029110e621c8ac902f22be221cc17704ba176421c8ade8bb300f406f83170266042a12ecacf02f22cea031c1a300c504e60d8812280c70e4409c81dc800700d4011802f0006018c12e8bbe8b4b0ac417785910bb218ca12ec063022e09742d245a78b16160a12ec2a303da33f432f8c93197a025634386cb04be184c04a4063854607b41a08c3704bd000e15181ed04ba2c1c1a0800304be05dc3558cb119fa016457d802500c50976151825d19060c7c5df80db0522169611d8b6e80c7337c564402f804600d4017806301b110be2dd863c80df10dc2168b370bb62cba031c0630132033406380d1153e2aa40bc85a5031e0abc15181ed01b61b4419f842f1565018e031806f0b4b2a8c32d8ab280df2acc151806f153e01c4554819d82f20b3411d8aaa80e30e1c0d2846302ee354a037c38701b6065415782a303da019c0238071155201bc368833f19a6096c13c82ef06f206cc56086d3086e10b456285db157901be06d8195054607b403782790d3901c62318177034a078a031c06300e20a8c12084390339168e28c8538887305e45a2407185460e341208071185e05dc0cec2cd047a2db2038c1a5071a0a8c03882cd08c610e2038c177027e0772031c06300e2067229bc1af055e10be1c3837880e3018c038842e8a6b161c2d6858080e3012c0d782af015610a41518071031e06645ac8073028a11245ae8b5516a2152c36586a50d2a16942e38b5a80e3012c0d782af054607b4023807102ee168c06f8ce902450676217824108d6012c15782a303da019c0238537033a2be42d181b3162214d433d8d3919e61a4c346825b0396073413c837b0a020bbc5e485c50bb6169c58a4535836614d20cec24108d6)))) (q (q (ReplayFast.packedGroup 6 0x1a0c04880d5054607b402380b90682008c12f86ad0d8203740968127161e0da41bd84a3161610d458a82b10bb60bbc589827908b9010e15181ed008e019c03782af012a02640c681af0366010c0938b0d1606030458883870cf61a5c67986cd04b609e417785c508c1010e0338043168a329408cccb104762cec08bc02700b502560378125012a1a0c157846b0232049c58180c1022d0466157804302310256037809502b3196c2528141968a04b45e5409580de0abc2358095023a049c08b8b02823b0abc08ccb45022f0e1c0ed4095823a0462037c2a303da011c033809100de050408b81b102b22f645ee842d0cf63204679809482b307b40238023008604b40ac84a702b610b42198bee82b72fdc2158bf082b32fd42168bfa828301bc04881ed008e02e40da802301ba04760968127161e2c34215805281bb07b4151834104be1aac64d8af901b60c7c08e406f824a1a0c04882a303da011c05c8341004601bc06080db024e0c7c1b58b5880df07b415180b90682097c3568c950122011c01184eb00de04640de86a302b60374268411996aa2be4215812b16a2128c5ab40b99692049c583406f854607b402383410046097c35686c106ce0c7c57c8b0d025a10ac587805389462c2a021cb55085a2d62014c007054600040928035005202e459784190086034405381a50346069c5938af31666014c037847081730a8c092841901722c9c0d280428173106415181250172010e0218b248173069c599842d00a6068c57940538546011c033819b063e1ae2021c0d103ba05dc0c4823b15960b3458d4029806a03440038001024a02e454680350002001c00180b900a600a408c81a3034e2efc1518047068235445e68159160500ae13c82ee805303441518125023202940c681a3034e00a40f081770312010a014c2a303da011c1a0802304be1aac65a867716222c4c21b8433162a2c2c36585db0a860bbc611827904762c2457d8029005502e615181ed071a02e2029c0350002001c15181ed00a605040bc8d291605065e294860482f30344092838d034a07740bb82af08a505060d2838d055e0a8c068812503ba05dc0c4865b08be0672029c0d1024a05e40e58141031a068c0d38053177d050609281dd02ee2efc0f68047032e008c35180db17920504581842d09562f320e5c2a303da011c03381cb031a068c0d3805317b22f74216867b19e6096c13c8ccf15c608ec13f8b6e80a70a8c0f680470682008c12f86ab196a014c06041cb81a20a8c0ee81770312010c15181ed0d46036c694819d95920b3411d8afa82f30a8c0f680b9872202e45df40638722333c0c48039051e0a34067860b00c5056606d836a8233034409281e4808708ec02140c1961a10b45884053863e1a1a001c007000200d4060800315522acc5528053054604640c78159156e196c5518129157e05e456180d514fa0a8c0f68067012606743628547057a2b120ceca7d057a2b1421b84351582128c55d415980a6063c0f68047024a008c0a58aa301be0564026842901aa02ac0d88ac1086e2b140ccc5db08e10566052812280a72acc55e8159156e0a8c02980c702f1014e1518119031e014c0bcc19d153d014e1c38a7d054607b402380671a0233bc33d87c51902096c13c80870b4a014c6a14119807200f454f8119155505660c781ed008e008c216842b15822aec661814b83da0a8c1a0825f0d5a1b0406d831f0d4606f41b340cb96b62d445ac85490332032a001c035000600020a4c125009105065df8bc9178e10ac0114003824a000a08cc1790599030600382a303da0004092803501a230e455280c102320a8c02381a50346069c55b8aa315820d0409fc0db063e0daa08cc1dd02ee062454f82cd155608ec55940c1871a2adc05cc3410d7a052a046c2411549010e57182cd16dd001e0008035163a02e45568043011a2cf405b812d024e2df45c48afd0cb612945bf8b8b000e10cc2538b84804b0eb41d58604800f2cf40c78023000e07ac0128b6302ee337c21c408d81722ab45448001024a00d404680af15a6333c0c4828f00c60782046cb7d006a000406881250722023456980c102ee04645468b7e82330a9416681f281830e4409281e0811b0e44030c18903c1009603382a5191d008e03382a5068232fa001c0cd0091000601a8023000602b4046800115162c840128aaf016e02ec0578b4117422b5401c8ccf0312024c146806303c62d940d281a303d22e6457f831f02321a041154025806a0014000c003011a02b4011803503da009405b80bb015e00045418b19165e2b2c01c8ccf0312024c13c806304b6078c0f086ab034a068c0a08cb500c22c9a000c003004a02bc05b808d015a008c01a8001159a03045718adf034a0e3432d8141159207740bb8462818307b41a0825f0d56326c08c805d9a522b22000c003004a02dc045808d004600d4000805d168a196c11d8af91676036c01380c080bb0e340d2818915c900060018025016e008c0f6808d015a00d409f8b490682097c3558cb119361a6408c8af901be2d14099810b02ee1a8c000805c821700e466f808302162cec13c8307004e082209fc1ed199e062413c825b0d5632d43438d29026e35445df4137872205040f040c1855e0e1c02e838b0cbe2be40d78ca880e711a404082ee80e305dc2284063872a) (q (ReplayFast.packedGroup 6 0x1862277c5110a5d12ae24284e1033612d2253c5610a6211be2f5861a88d70cdc2154463831600e404344618a2e14e222fc50f0a5d05e629d8539008205e222ec51904c615fa229c59f0a2615a2228c59901020a5a21ec6130a2617da21cc35d18d910de1ae863e84b7096c25a44358c2610ce28785f6885b115c282442b8c9e1892214c3b90a5d10661dc849087b7075c0c543d989d613a21e8c6110c350e7e179830c872b14442984393897202e21c8c3e50ad10e3e288825307ca15ba1c6c4770976124a1c5c4c50297191c0a5438784a615aa1bdc60d0c650dae25c8c0a86d3158430c436789720a421b2c4c503cd0d461298344865318b4191c1fb03fa1812172c60503fa0d6a169c1ab06a205ba166c0d1034e02aa165c1ef04dd0b262b08a02857b183c30d42a98abe15744fe4279809a09e2153c5110a650a962ff8554852311dc249428d858a0dfa142c5850b160fd213cc0510965097e225863c84bb0c8c2f7832884b7128c1d6863d0a9a0f8212cc4a30aa1094601e811084570abc1bc420b856a02aa104ca21184e07ce2c5857e83db03ac0ba4045808a32220cac27d03da09620abc195176a1a240ab41eb80f20a5a0f4c53f0b2a165c044419b8886066a0f1c1ab06a2076e15a8378839b01b420741cb851e031c04341c5880214120e1c1b70a0d06ee2878530836b085418c41b18c9e18ca08ac0e102dd043e08a800f021d068e23f849c833b161c319419b87520f820c9c3d100260f620c7c64d0c650636064808682f30e8c1e9415b85e60c2a0acc6010a7d052e19d8c2a8293194417485e0828312e430e413f897a187209bc3c90a7d0476134835a8237158430d41198a3215f208bc3ef09c1042e28d853881bb0ed424e40d982ce138a065c51d0041030632882e9073902fe30483208177194431940b9892602de2f6861c8163071c28540af8a3a1b72056c4b90925024e23f84e08123059c047c48509c5023616982e4811716dc0554073858a0a12038c21d063101be134857e80d3182431940638c1618ca030c2e30bc9017e034806700a9017616d839680b7115c2054057838205f202ac5110add014e23b84d6808f312c05540438a3e15f201ac031010900ae2788029890a1382013c1a901ce05ba011c5990849002626d8c0c800f06a40998122800b03840d0818302dd000e2c4805e800300d4000800316f200145578007168204b40938b9717462bfc2528ba50cb62e6415480b71642063c0328047094e2e7c21986970cbe016c0138008800f2e5c0038d2915fd001e590839101a204940ca80db0046001c5468b98800f0aa4003402383d2002611d8b64800f0c7c3504003800200d40038003015a023c01180b701760154057802916aa2b345a28a8716320a8c0f681250072024c0218af90cb6037c5a4834104be1aac3648699196a042c36581770a861a8c319812300120e4c2ee80a507b60bbc11d8b5104f22d6c59d8c230055010e01c8093150e19dc5a482af070e2d6c31985dd05de09e431b86a90a8e2d72015c11b0a5a2d2a014c029024a2b7c0318060805300ac0148aca80570e440f6802900ba049406d81e503c206940bb86a315c500a60c48136804700d406c80290006001c0008035004600ac5598003015a0524000402b811602b415181ed04822aa405881c30376071454f802b1546196c55b834104be1ab43608368805700e4049824114fa052c55b82af070e1fc431985dd00e5008e0148003006a015c0118241017e2af2014c02b006a02346948003011602b400382a303da00040928035072230e455180db00520abc0d2807103b900a606d82a303da2adc1a0831f0052097a015cc39156500a636d86aa804709045544003800e0a8c0f6804700ce00040928035000600a40118b19025a049c5928b3115e6196c2528b271666064c0158b2f0d06129c59684330cf633cc349825b04f2010c59b854b0b51010e05280d50bb60bbc1c9864080572c940938af30cb62c9c0c9812d1662129459982a3008e019c216850115d5008e0148003000e000409280350086008c0158cc5054607b4033846b00a6029c048812715022c0c5888387162602e4362854700dd02e6540843700df01bc58a409180a6029c23582a303da019c5438b59168a0e1c5ad806f16ba10dc2a386c480df0abc06a85db05de11b42cc82bc80a711ac1578053024e2c0c588838703b610cc3598b0a80a70abc15181ed00ce1acc065402b82b206cc157846b005604b40938b0f16060e1c0ed863b162a10d4029402b83660abc06a8af9023a2d14095838716ae2d6c2518b51086a15245ae86a90bb600aa011c0350002001c001802900860a8c0238067012201bc05c81b501ba04b40118bdb17ba030433d8c810d96129c4844023808602e40da80dd025a024415181ed008e0d04011825f0d5a1b0408b84a7027e04645e68433178d04fe09f843708662fca09fcbf1086a2ffa08cc0a7014a03542ed864106d20e4c0de81c706b20bbc23787e70102062a08bc1ed0546097c3558cb1028208ec08b8b7281bb0a8c0f68b490682097c5a281190d5502e6092868301710306253843317ad02e604881ed008e02e401180c1024e2c4421b8433162a2c2c15886b281830d04151804715f204fc5ac406f805200d400080070006010c27d806e812b149c34f406f824a) (ReplayFast.packedGroup 6 0x2af61ae8c5a828317ac0a04ab5956a290c5228a371577158430d861112712ae625c86de956b2ad45358a5f14d2158455bc68d0c352ad63778477092612e4547c39f12bd250e0a7870e8ddf29641b5894285a7192c1f18a8f15160b4c55a86ef00aa1f4a377c0550ada15bc47d88ad0bd612e40e086ee956b015447c42d387c60b4a559c5e307f9202662d88088e13093c1f18708956318f422383fd003a004c08942d3920a2a3c5458897097218441694aaf801a261a556c14f06ad2aae0e081809553143c2ad852e954b11dc24a4aa388ee143c54fc2f306f92a3609184b4930f181c323863d088e0ff41d783b1151925664c38958952f00841818a95891218124c3c44708ca0b7c2ee495985be00344ac8986951b18141a6864092b30a2c1fe83a3003209844ac8467084d261e00683fd00320a6c130807912b302ac44ec37701a11fae1cf894c8e7f070428345db896e12b20c7c607031d03463248640801b034400641d380aa15b44c4859f130d03461f583e90102024439f818b09c61234068829b03de00f42ed40d18fd60aac06882771a3e00440e981108e7f02441f483eb02ca0584040873f05361fac16e8d1e8fd7005c05082768e7f07bc10b85da8e7b192c32041b18c0e06c2006c00d011d1c360f7853e8ddf142c2e386188417119c10545db84ee0284010436983a21faa169c90306d223da111c50b089e31942484015873e2562007c2e30d5900360a7824f07c6005400685db04460b4c253800e85a70f8c127889d11de15bc2f9834a84470fa41f582d304461bdc1cf8706844709940b68223004210461e6842685a70fa412783e30c92191c1698a8d151e1044253c56f0be60c32208ca5f14d629a4253820115210b4e39f80550e79003e66a8982801b00542ed800f07d22a8c006864908e1088e132816d151a008406a82230535003e007800d08220b4a376c60f0c390b4e10c8540801f09940b6800d07d20fac1698471012e003a316c8030ac2200226fc4b913fd0ca625c8a0884f312dc13c42d3889e137c1f4824f07c619442338a8d009a2aa41698a810e19003e54b8020801b0034007842709be0fac19486ec87bb17c42b743298c5a0ca413b80a10556008414d80eb07b91bb600783d685a71bb402a86ee801b18b41a984df0c0a09940b6842707d20fac00683cd05a500361eb800d00822a44546470f838205ea386c70d00aa1c3a2edca95001e2a7c1f48015154611c401386330bf207d42558aa50bb6154a552c29b03de2a92554c4b7095d2a9613b82b70bc1003e008800f04ee02940b74aa38136026413b801b02dd2a7e0348a9e954307044e14a9f802a109c1f583d6952b005426f83e907d605b41328169151a008454a8a9781aa085c14d4a95884e0104548c2dd053500561f483eb082e01fc03c8014951f23ac02a88ee951b09840b580aa9517235402a88d8802b0a2c2a0801485a71a5c010401580d60b4c00a4a8989261fa62fa830c85a7053c12783e305a605fc66a87eb00aa1fa2169c14f049e0f8c130816b01560b4c0bf80550dd90b4e0bf86ee82d3013402884b4802b137c169801b002a05b40b4820b04ee0adc3224a878ade17cc288834b113d0b4e169864505a619042ce824f07c60ca4010856d0df12a0e25c88c6950307042854a7d897e187a0e7c21b039d1aa62ae82bc88e7163435442c98aba0b220abc0b508e5036e06d8156832306b40c8445d8b1a11720ddc55b0375001e073800694470bec1aa41198b12046226dc1ad09b514de324853686cb0ce41b24009835a0022484c57918991f9e323863e85670acc60947c587f20fdc00f83af01b209d23ddc62f0c791dce2f884d68ee3059c385c4e30c060d6a384c59d0ad91ba622682b701551b8e289856e8dc3059c35b425984b2315236fc5610c3d1b7669484ae8db714642c4853a850b0a142bf46d785f60d5a36ac447056e15ec2e146d3890a13cc25646d189e6023a367c03d02251b3616782268d9715842af89868d930ee415346c58a2e1542360c7910abe1e2a35fca410772288a35ec55b0ac2281235dc9ff055227e226dc0ed09b500d606180348d7300cc06f813102191ade23f84e2822b06b408a46b58c0a1074358c52300411abe25c86188d5b19442f246ab8b1614941f6857c8d5309a414a46a583ae192c1cc46a385e617da350c4b70c3d064626e8170808b0644022469f8c9218f2152c0a1012e0cd417740bd854a12c2022c0bd00891a7616283848d3708ec29d455580a2013c2aa469984a6300a34bc051009a17fc25a4695840a0c42151c2a30d951a1e02786868d27164c3194691893619b2346c5ef06191a2e28b853a8d1317fc25846878096091a032c0650d351a162cc8081084d19f623b84908cf30bcc21e46778b1e14e2339c5970c65199e333866f8c8e3152336c051009a11f42584129956a04a4550466b8b261782334c7190dce071c3844667802a1314006867506621304088466580a2013c2d885568cc30dbc1cd465f8dd21cbc0e3870a8cbb165c110815982b20c6232cc051009e145c2aa464f853e1b12310c5ff0c0607fa2f3cc3307c1112e22583e080b3192402c44db89b605d22f1c487076218122eec5e30c5e179a2ecc3e9005515de223857707620fda2d4c4e3029e0d1a2d2c15109a5153603681808a6f16c431e44f18c1e))) (q (q (ReplayFast.packedGroup 6 0xf8c45388d100da0e7c20683b912a9234634a8a1a914f0e7c421486b8972302c4134821877231fc2ce8c590811206e32685de8fc71f1c40c820502b61f8a408c86b125e202e102815a8fe711d424947d180da0a1a2edca5f0d5229920f5c83111ee233c1dc817d80da10320bcc831119e01b40be40f9809a12d2006c18f03d6003407c81790886192429b864101a20d743e888dd102226cc2ed8a328fa31f4441087f31036202a410c9ad1037183c407861c8fe70dfc2ed82bf12660a543f8c2f306111f4645387d118b6234a2edc1c1130e0e1417882bf12b20c2a0f5c00d088607ac40d85da8fc30afc14a45db920224120f5c00d01f2034429b88d103d61fd43f887f30a8f12e437641eb801a05e407c86490c8223441ae853707c607ac2ed87e1103a201c41087e50a220ee463f852f0c260bcc2a347e186fe0afc14a82010616302417984b90fc1176e2ed87da91a305e400680d10a6e0f8c0f588d112ba25ec1cf895092bb0e4c4c148d191a2257425c8c0b11262254278c55d09e107ae16f81ea930f07041ad8355029e0d7402b838300d60afc14b498392ba0c44186820105e20a641ad806b12ff053c0bf495d91d62574465497b92f626f44ae89a892f707043878181029e01ac1ac829706ba25ea468c8fb11a225761dc840d12ba0a9a4bdc2bf07052576100806b0531256610082948bb71f4c35487d482f300340bc85da8a8f151c1924901956223ba0bcc2df0c9223841fb83b102f123f61fb843b8876111c2ef48e986ba0dfa472c0350535238621d84470bc9236e246816d09c522861cf895481a30dbc068470b80d60a6a2edc24f001a110c1f1818f0a6e1c2c2ed8055114222ce52286a91479228602a881b951e02e4407c4b70da5176e29b870b103628dc24285db101d206e371839f12a51c2e385881b00aa223e35488fc903723dc37188f48fd31fa424a480f901e02e4539480f8ade17c424944438752110c1fb470b91f6015448240f982ce138c38585fb091a0ebc13280bb07ee02740538c3300f6062c07c81e483d7086414a41698b3a31fa006c3e9001a227432480d106ea18cc2fd8169011a07ac055480d81ea00823ecc5611189109e1fe843b084d1dce4f784b3897e1e22253c60b04590da606f84ae85a712741d18d4884a3158450441438c8e1902097c4b70e5202b660586fc80c3029c091400d801a28840308081015a0b4c1b481750316094409781430965094612881110536004467343698036007413b80a907f90b4e05280a705a503be0098110815b0184006895901de02b412783e3094d03be1b4873d0ee61f640778a368fb32aec52147738e7a03bc1b4877314be29a40a0894c8ee712e42b6861f0ac2302c4aa456d98162572077c265010203ba0f4c01903d10da61b480ac88cb121c0104369930e2a3a111c5f5061505062b083d081df05041e280ef03d3028c1fe41418d0a10ec29c83b107f902b60f486090c66288412783e3130e19241b48465015a236c2b682230add02b630486330c921dcc0a084770fb215b42b7859f0a1a02b42a888ec8fb323c41b5889881df0f141e683fd004202740538163031603bc0f24773920e15b42b7859f0a1a20320a0c8e911be05042b744658c1218cc3248a2111ca236448288ef120611dc25c84650d0a10ec1fe83b10aa2118447e4465876a12421b4c6090c66192404084470daa0ff428b83af07461814342835308e2034c0c541e9849e0f8c54583e3049e0da402a81e908ee261c47d80ad11d50da61f1824f03d211dc4c38905015a23ba0f4c8e500aa23820e9c64b0c79018600681e900c20da423288b303ea288412783e3114201543ec87730ada15bc2cf850d0ab2074c0a888168fb328e440d880f1311119645981f51442093c1f188a100aa294c2b6856f0b3e14342ac8a5086d300340f4888f08ca22cc3ec824f06d2235e1ae86448fb31f64127864312f6263423b84930972260a232c00d03d21194447464382a23352232ccd712fd018645986490c860ad413b801f07fa029c232806106f122ce22382b705a51dce3b9856e911f00340f4888f1143228413b80a907fa22be1d88abe914307f40f7853a911f093c1f18a8b111e0154543889f11c205443e9488f914223943eb880f82a2014a3ecc6470c8218f415a844705a709dc00f83fc83d325640068aaf03d20b4a384c2f115591bbe25c89f28b9312e4230c55f09e1105e25c89f483d31bbc39e8a21049e0f8c0f484170ada15bc2ce859f0a1a1544516880b08c226b220bc73d1462203c23089b0851712dc24941e987c6093c37781e90ade14342f885f3061e125410083b50a7d07a63778a21049e0f8c48081e911b615b42b7859d0447167c286855111ad07a6510824f07c607a43ec856d0ade16742cf850d0aa21f520f4c3e3049e288439e88af0e1219141ae81e9112223c4308837f0ada172430d41e9849e0f8c25c81c11816223c23b856f04461434145841700fe07a2457c8b30ada15bc2ce859f0a1a154445749018ade15b428685130b3a20362a889008ddf1cf43778a2f101a26bc230cabd08c11bbe55a8ac10fd60d9c3774ac1951e2ad255fc3a30a712ad6477890511b22ac625c889688c3118432248979816225a230c4470daa0ff41d184608e7b0dbc39e42d3955e2564006824f07c62ac416984a71569) (ReplayFast.packedGroup 6 0x1a324d2c445088e07aa346c1070d1a11f424e84b7118e263630e86111115257e289859f0ad50286050827091fb1304337468d8d1a1a461e783c708fa204434888ae91ef11f430248af8ec20084456c1630dd51d86180830300411a3623e8105061e182418682f10c0a1a34394876080c328841fc80610969229e1b78398884f109c2124851929e20f414689129047192c1b78c5306b20adc31f481f8c5e18fa40cc35512121812409c93f181e24b2116c6090b1e08b2408c60906021474302480f88ae27aa406c4bf01fa1e323f1c1d907351f5e1008c4105e20c2a3bec58f031d1d8628e851b10190c3e23e830e8eab1314314469f82fe21f2349c06d15551a3e16288a68817115c036840a8bb70b142e9453390e626bc5068a3d058a115c2af85d4894f145c29e433980420c0435a430f898212720f5c6470c79079e503856113f505e60c1817080d30f242ca8538801b01a44618179094e0fec1d78a2100d200340f3880f151d079e25381790d3d05fe102815b129905e6006847f09c6053c37080690c1605fc326830f0d2607ac0d8858f03ce0ce43b087d711de06fc0bc43398fc60ce4299868f0eaa06fc0bd45339022286a19cc81f1429079e263833903cd07ae006860b02fe1934349847f061e138c0a786e100d222bc0f588b10fae23bc0e0817883d711fc271814f102607ac3f1430f920205fa0f5c70f08fe26ec428820502f60c3c0df85f30efa14cc26380dc82ff00340f5800d0dc201a4253860b0c9222bc349847f09c6053c0bf8a25104627044568a6a82ff14dc2ed881908fe138c0a7817e915f163c47e48ad80ae22120bfc70f02fe269c036885090272854409881f8d1e21f240cc81f0d52206244ec51d0a7104ee305813a80d30034034884f8982188a40ec205054d203e26084ac8fb7081418747d38a461812041c039018e020a034c069094e26323e3c1c70a0d1bae1ad8c3f06ad02ee305859101751a7e1fd83a3075e1a3400644a7801a1644253468d893a12dc1694069801a01a40f5c60b01760dbc0f546558a3a0f2e107853a85a71a3430e4069801a01a42c784a684231474108853a80d30034370806908fe138c16983cb0caa200c4d0847f09c6053c38788048cab003416989bd0dc2207423f84e3029e1c3c53143cb829e1f6c45a870f11e5015e036805685a701a400687d30f8e1a7c00686e108fe138c1f186eb0ffa213c02a86a9096e093c24e83b507960a9c16982010caa0c04118852303fd1a7e407899907c61a7a407c3e30d3e11fc271814f02fe1c3c188830d10f617cc13f856e8f8f003437080690fa61f1c221880e909f1aa44278c08901f203c30e8c090c1e213e29b86548f8f01a43e983e3001a11fc271814f0f8e1a7c4d2868f109d1f1e006847f09c6053c3e3870f0faa12dc40dcc091816081441e47d588fe12741d1803f07a91f1e23f84e3029e1f1c509868f10f51f4e00686e110361f4c44e85370fa9227620d87ca903700341f1881b0d3e22b240dc3e30f8e1a7c47547c788fe250c271469f98fe167434f468f80da05fa068c593094d01a62c984a7001b00343e389b10b22063c34780d10a6e01a2404c58f115d03464d8890101a11c362c7881a88771c3413840d181a210ea007c593001d10ee347800d0c9220244d9843b0d1e244429b89ad0c2233444d548098c92003421d868f001a19244c681e907c61a7c2ce84470b6e0ff41d1889d0c8231fc1ae88091455223e15f85e48d1f0034324843b001a28b400685370d1e223c47b8a3114ee257c5518a5894630034510805907fa0ebc25684b7017123de29b8a7314be151c537488f91ee223c4824a2d80b224041fc443b8b1e10ea347c68f001a1f1e2c7864908751a3e32489b10b221a3c3e349018b22063a3e3c90107c61a7c2ce87c6913b164444e80ab08ce319a480c64907c6240447588fb06d6224a4d8c00d131b01641fc4983877219f24bdc3b9139d1c3628e870c92b3053c127835a91b312e4459c2051811228625c89e2887722bc21d83fc8f9f12e44a447c38522295237cc6010aa101a64598a36801b003431786310b2201a20f5c62f0c8101a632080590c7a0fdc2bb83af09c60d3c302400d8c9201a40f586490df2003434f85b707d21f0c39889588df30ddc320400d8c9201a40f5800d0df20f8c46c88a1031e1f3a4aec4b70cdd1f3e34a87cf1109236634f859d031e1f1e63f87c700291be632483e911b21be4320837506ee2566055846705d52366324853707c618f42ce88d885d70bac2f448d998fe2572065c5410a760f3406548d585d20e5a453c1c10709208667685e8902f131462a480592a2202c44047df85d602aa3e7c39310f91f1e05c84b90f8b0e7c4a4477185d634b20f5c00d0c9223f40f587710f8621cc49c880b146d1f0e32483e3120214dc32483e312b228d23b8c64911fa07ac1f188d91202235220dc61319a107ae00687710a6e07ac3e287c3100a1f1c40f88190772081420d47c387c61dc429b86490f9e20843ef87c28f9f256440b47c58ee219241f187cf0fae20843e947718ee201643e241eb801a07ac453800d03d60f8c3248901119b0e7c48f41eb87c607ac1f185370c922334410895d91ea2566289863d125f16742b448cd919a24060b4863c91fb22bc47e47df90161f7a468c3b900aa103413f86c8914f)) (q (ReplayFast.packedGroup 6 0x44200bc3cb0032024405f864701461a3400b872f0cf1006600b8091017e191c051868d0032278425f8017012202fc32380a30d1a03ec3c14019817e191c39a867918161c0200bc091017e191c05180170032024405f864701461ce433c4019817e191c33c873b06d61c1200bc091017e191c05180bf144219e400b80190142288c31c8279002e288400c80a1017e165433e83b501f10246116809087570dbc51184fd04e1024634680910756294445e846b0cb2233c41889031162115c2ed859d0cde07ac25b8a308cb322e43238659119220b447388a908ae176c2ce859f03d6238c12cc51704b119664628659114a20ac162867506760e140e3875c8cb311dc22b88a31052176c60b85338b3a13ac0f543ab85f631bc1d587410d1a14cc517856d8f5e18444a6453387561a344eb83ab0e8214cc10e84a1065e24fc3d284bd181514ce1d5874108ee14cc10e84a1065e336c3ca45338e820eac299821d09420cbc32c856d19ba1d4232cccdd0ef515b6162874e8a6703ec66e87b087570bec63783aa89fb0adc01d43ab8e820bec081868d0c1213f42b6839310e61cc450689af0cb2115c2ed85330b3a154c2a8860504620eaa2b6c68d148612e42b644fd8e821a3427e839313a913f63d087410d1a204c32f886713460b1410e84a1065e13f232fc1030d1a0f9410e84a1065e214432f883918361d32428c91118361de232fc68d058a1a9c1da83850a7a197c32c47a18e821a3440980fb1276306c3d0481387261d0634687411026208c541814f1139204e3a082fb0d1a204c536888113720b14529889c8e830bec63787410d1a21445088a2914b626d422b8aa301f61eaa1d5c3ab115d2aae07d87bc954712ec0584a8f858a2a3a3a0c2fb18de1d02541c32d0ce91d0617d868d15061d0440988748e832a0c346874110a203ec3d14a8f8bb60dfc2ce835d0fcd1d06541874105f61a3440989b315170b141944a83871a21445414a8781f61e62541c0fb0f2129be2ce85da8e830bec34687411026291a3a0c0fb0e81299624386048e83040c42887410f7e196425d880f0cf9294e0a788e90dad1ebe30e84bd01f61eba3a7c37f06ba1d3c38b47c789761f1a428c2fb10250fe622283f890270cc4038480f876a1f7e10e853c8e6b1cd433c474f829e1b5a33cc2fb0b2a19e40b181030cb214e429d83c504250c1e1ae86d681230c1c528846b07960242391c16714a510ee22b89de8123294432380bf01221a3433a866f08761c8c3a747d789d61ea61ae81428e9f12dc4ca8813101e142c28281c709d6050c1ae837f06761ea4162874e8e471c8c32380bf0cde1f5c0a785f1096e1f7a3ebc7d710430bc418647238cde12dc14889dc88771c8c528868d0876163c33784b713aa125c1da85410fe2246a409c39f125510ee21d814f102617c61f28c0f09aa17c427585690b3a07aa409c66f096e191c05f87df85222712391ca51012210ec0af899d0cea1c8c33784b706761f7c227850b038e1e323efc58f0c8e1c342f488210b6a1f7a3f5c2c50ba10246528846b14a202443f583cb0c8e02fc346839f126624b449f885108ee0d7460b84eb02850246528866f096e191c05f868d0b1e024421d814f14ca0e7c499881308ee24fa532ca2f129a292c0ad867d04020ed42a04a538c0612343758011022126ee23a84e6887726ec2c786790a760bc4184409182ce163c048843b0c06139c404844507ed10ee1ad8357056a10ea528c3cb014522666058898946313ac2824a2d89a6286e27586408f27163c34546a58b1e150227ec7930653071c1c240a38146231c051868d0bce2632051c0a306510f7619a86a486530f7420684fd13da11dc4e98291124e0ca41798c1710ca10f427584ff140a1cf429b89a10d3a282a27ec4b906ce302c48d445389d614da206c39f12390f7634689d707ba0e7c49e43dd938a275450a891910ae277417983e5061608041ee83b50a8214f42c7851713be114c4ed43dd87ca102420684fd04fe0f742684a159816246244eca171362293c6078a6a8faf26ec62086eb0022007c1e9853c8e2f11dc607443b887609c437ac011003e0f4a34bc61d0bda124233cc9bb188214ea32cc51d0a3622ba1e5c4f3012103e629c86010a3a0d5445786390d2d028e34683cb0bce03e405186d1144226ec2ca86090a720ed41e28658879703e405186d1144226ec2ca83cb137616543eb853e87970f141e540f98d1a028c3688a210e2626ec2ca85390a760f1462188ae8147165405f868d0c12059c51080a3076a0f1407c889d0796179c32cc49108ea11dc30286f50ec10f2e1e583b50d1a182432c8679143611d423b86050e761d8232cc3b50a76083c457871909721c5a1e5c659079522763468167017e165451080a3078a03e438983cb879622ba208ca150f21042e25c84bd0f0d03e62ff86010a3a145c07c80a10c720d52051c1671442165411680a3113a042c457407d8b2a01f42084a218b2a004c03e83cd084d286e248892706520bcc21e8a048cf3254453389b10cf229aa50ac4bb13ed08a611482f30c220c924ddc6010a3a1baa38bc67d0e2d26c652784771465179e45e8a83117103e60b188110bce03e445741e98ec20d52050c0a1115d028e04b80a303d211c420f469182c63102346c6910d1926b625f875a934f115c45b468d861e) (ReplayFast.packedGroup 6 0x275a016c3cb000e006452789b1005a006453585110406097636b8a23029e093c06dc4d301b615aa016c007003200b4101c80511e500b6003801914660f2c00c836f137218341ae88810ece0a3411f8a6c800f0f2c003802d0406097425c886b054e0b0625c8c090cfa14b430f42a7981620ea143c56100c909760038203097200b445984b91319080e00c88650032001c01688c71016249a022c6490b6214dc2f081450bbd00b617d8045005a2ae425c860d0796302c0e48291128a08fc49541c98772125a016c3cb003200b436b8a230406053c43c81c90c8a13ac62f41c983922212101c02d1446093c36b814f00320f2c101825d14b229ec23b8649145909761e587010b3a191431f84eb0c92317c52d42038dae053c1e582031382296423b84d30d3a13ac2808a6f0c89080e4d085c51446093c36b814f07961c042ce864509d603ec62f875c805b00b40dcc01910c9017e27c863c805b00641ae860d00be00b44d084ef077203ec1c0828d038e09741614065872a174413d870080bf27041c081c7155500b61ae83cb0c1a1444016805f06fe0e0410182bf0582071c2b787010b3a10c41618649047e177431e844f09d601942968281081e2a1a032c6c9054e0a1c0dc872d077e019462f42c381f61efa12ec23f0f31080e17d824f06b6053c306837f070209ec36481b908ee134c27f84928373296c11f8a1080bf26d44e1823f0e6226a2016c35d051a2682003c019000e00b442b89191816202c2f3402d85f600b4022c36f075500b6003804500be288c12786d7029e18341e581b9122224e437f8703126201541f287011252167411f8645127613ac2b0807305ca134c277802d04060f020dcc6110372106c51e861b18da158452141b98c22288c127861b0e0215842ce863f0c92277a06dc4eb0b3a1912022c04500bf20e430880fb18321d32022c35d00be011460584bf01f61e7a02fc9110702071c07d8768808b0f2c17d835d061e183419f86111836017c30e80db08ea17d423d831b01b20c9c192837f0702053c14f84ff008a0f9c26a40db8a2218442fb82f900be306c0bb861d0d520c6c1bf8381058606e427f84d309a2036c1f3864f04b90c6e07d8778861f24c460584bf01f61e6a003c01910ea001c46e820502b624f2003c3cb14522914003864b06de18fc51181c98b3a0c3a003c93d05f6183452285110e6e1ccc43a89b3000e11d423d847906360d741b0836314462064127863f0ade19241f38a4705061a7410382030392195a18dc7ab1365001e43a89b3127a291428884d709421eac07d835d0f461b5c0e3831b000e061c0c18385158e0a0457a44d790ea291417d860d040231040a78c0f09ae283c172823f148d1eae07d83810f43071c3d1479785f60eae51183ab03de28723bdcc0b11211d9e5358a4f11021cc450b475f88ae02c23aec7ab10f22a2c52d474f8b6e0b643f180aa8e830ee44e840918772272200cc46b0e82006400b8949012228ac083875c81231d0400c80170e9e284c52f83cb14921c5c0a780910eb91d3e00c80170e82252400c80170e8226dc43d890114c20b141e58a490e9e23f4515474f88ee1d3c3aec39f11d51d3e1bf835d0dae053c3238a2c82ff05fc477474b92ba19f239ac7350e961b24398820511bd1d2e465880b12591cd639a88d28e83028c00c885b117a1cee405891c8e73006c456473590e2202c499470986ba1c22398c3e511a11c8e22b850a8cbf12ec4c14567858a176c280838486cb12ec544430f849e1c02172c3e3058a0a240358283054e159c1da87230bb5036617286ea8033005c00c865f10460dbc39e814f02ce1f9c27580d90cce0d94397830f0e621e244f2838d13b11cc6398885918be215a398c20501f2088c269472f8c8e0cdc313430f9176181c62f84d3117211d41878819020a0f0c3b0465f8716006432386070c66164400b872f0cbe1cc443189fd040a056c49247318e62217416283290f111cc6398839f106d1cc610282c502b60e140e387648cbf1cbc00b865f073e2452397c0190c8e181c31985910146228c4628829058a0ca43ad4723889e1082380c5110ad51b8632387e701df11343204019802e0064411873d029e059c27580d90dc203bc4ee8c5f13d103be07789cb0be22792077c0ef11721c042f8886f101624c2382c3e518fd1b863238607098218cc311859a81df03bc37087170e451b8662f89c681df22dc38b88ba81b30dbc17d832d14460eac0f7831880330064077801701b1196607e875e81b3191c4ec89990cde12dc263868d0f1100660518659014603bc06c86790e0a1c8c1c58167002e006423f86e109ce13ac27b87d507ee12dc00f85070dd6071c17887db0e911c8e48d880b10b1006600c89d48e0b0f2c45d47019252202c433468d838e123e28384eb190e190206cc48f01b20bc418688fd117119e6451865f909a202c48740ef81460e2c07746599246218440588c2891f215448b880b116d03be2478017003203bc4f28279871a1e22077c0ef022322ec07cc39f123503be23b80f907720444077849082230ee41f288d10cfa12ec3a440f9871a03e2077c4bb0f1903661f2805512b217c200cc1670e46006406c84e70dd613dc18180ef07ed03e63cb875d0e96202c3b340a3866219d2050c3b909dd024617d8c410662128200cc0110036))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6e2c781488ea316243a842a7866a0a9a312c331043a0c6430086250c5e14ea3cbc58f043a1954612853b074e00fc3cac0f100411dee31e84f30ef311141fa476b8c0612ba3b4c875110212ec3ab4767896e1b7a2d7c8e10b5e15f23b1c467197500a627980288ebb19bc25b87598a0e13ac3d483808ea712a4191427384e609bc0fe857c8ea314642bf474f8b5a17823a6c5ad0afd1d1e1ae8a1a8af715ec1fb4739890a13cc25a432585ee0d7c19247378b5a046239ac5930ca20b8c2f0406f8b1a01ba399c64b114d005e324801685c3020401141378b2a04da108c59704210b4617082d101551cc601f8c4502191cb610c868a8e2f085414d45c18b8218fa383c58f0e07011463643d3807e0f4a2dac40116bd022e2da808a8dff0e5c166c2b105991bee1b983710155177615985588b670b5c2d985dc8187030c04346f78a360f1c29c46e5834205d2364c71309721c6235ac27b06fd1ac615985528d47163c29d43b383660d5a0b2c1650765039e0d480e702451a7e0d581748ce30e8c010465992da12e44b4464f85c60a6a2f6c3af07e906e630186010371175e22483e08ba30584271456d9232247425c8926842703cc10945678a76159630083188aab14ec28d851d09af03cc010447b85fa0bfc010445b814e0f82218c10b0f0612fc4eb441188222782207c08108450f9e4d089930972265a071c0e315290f0607484b0877f01d40c543b3891a138a1b1c80b12310d8642b84bd0e910c3e1d08287896204e425641c38aba158447f41b987661d820bfc0c10631055e1dc89d282830ddc0af835681b70ee44e3401786ea16dc31f40158ab6167c032400782fe005c00a8007020e00663e288ea802b05fc00c8017002a29cc06d84b9097e28dc07e87b481b7005c0bf801512aa005c00c817f002a302c5394015802a05fc00b800701fa12cc0a080db0bfa18040e1414181b6055c00340db81b60bec003801702fe0054178830d0371036e0a08017000e182c1e5801502fe11f407e860501b214340a78287073e24543b584bf038e317430e8c09070a0d742f6883f04f6036a143c94118361e9a0a0c007002a05fc00b81410373224c60584bf0cb100560bf8019002e050400a417f850e05fc17d81b90d3e23ba0dcc28702fe180c00381b9096e12741da830f103a216a187c17f050e0bec45e41b9837220840bf41b982fe0bec143877b03710a1e00c8287000e0c3c4068a08861f05fc143836106c60bc41858205061d0d8e1b0828700321a544424361850e05fc17d8019112e2412143c17f0c0217f430181b906c20a1c00380fd038612dc25f849d076a20743a441c38c960dbc411873d0c6618fc0af84eb09f2070c1cd82b10bae170c173855501550a1e0038361037205fc17d85fd0c960dbc411873d0c6600ec0af84eb09f20d8c414859d050e070c1cd82b10bae1bec17380aa80c30fe403043ab8ca20b641ce4361837205fc003882105f60d841b1c0fd13590d8607e82fb181622243ac81c70dbe187428388990c1e13ac29b8894816b075c05a41b986c205fc17887db03710d860bf82fb0032231a161c3e502d105fe161817f06c20e7c41e43618d2a0b0a18dc60505cb148435842c385ca12dc161817f0e72001c30581070dee11f424e81050d6a1aa447642e5800e0b0c0bf81070ef50b0e0bf8019028223ca0bfc17f05ca12fc25b82c30e72001c305869508fa03f4082849d0dca1ad43548752861f302c42142e5800e055c00380fd058605fc34a8c0b106a1d1c30e81c70dbe183c283884508a62102161c17f058612fc0a082e505f303f43ad42e58586050400c85e6858705fc0a0898c854f194446a417f800e05fc0abc60b08fa055a0bfc00708fa03f43058019028205fc12ec311040f08141cf8846840713ac283417f906622d43b181c707020d741c28819058a18fc324890682af0dbc40c803a8283041c00340c1841a086c01040b5866a0302016c4870a421812003c007005a005c4f7402d805a005c00389d90972005c60583cb00e70a444a04053804a12d2016c0070032005c51d8017003200b400ac01511f500b600b801914c600b441180fb02ce1edc1c68a54805b183400b8019110629cc53189bd0796295423b802d0dae288c0a7824f0e2e014c62f80db143e159411f856714e900b61ae8381038e03ec3db40078796001c016820300e6208c1b7873d0076053c0af84eb09f20a9c05a8c5f10ed02d60bf859d0c960a1c0a0874f0dee202c3834073840600b41e5800700e602d443e882f10ee144423b883d0c221a8a05ac00700e600b405a869511221aa430888ed0c3631b42b088f0816b01cc003817f0796001c0168073016a1cd41ae828d0282164434a86a90dee01144764141929e202c47840b59156202c4894073800e01cc41e802d000e01cc1e588770c1a080c0a0887f047e21a44c184bd01f61d42039c203005a0f2c00382c30dae053c4cb8073149611dc26984eb0c821914324859d14d215843f540738a22288c12781770ad6167431f864900e6293423b825c80e70154288856b08621584162828300e613bc2ea8207016a055c1dc867108b50b0e1e589970ada0d74306828d058608fc17c84bd05c90be60e48c0b12590b96172873101f61e52172c0fb0f490b0e4a786110c3a12f407d87b0854f0dbc3cb4203800e) (q (ReplayFast.packedGroup 6 0x1bcc3f881270dfa184430d8725009e012c2af82470e421cb415241dd8fe21a1a0a6c0810fa9049e026804b144207740a681270dcd077633a87290dfa027c04b86c903ba1c4c0838a288e271b9c308813f0e251b2637e86750e5228ac05cc7130d9202e2515c10114530e7c3794a218cea04ba50fc59306f528762c78c24877f07641df44f789ee1ada50dc6fb0731284e19a8c6a941b27ec1a8885c935715f42c182b70f551a0615a86808bc30d741cc443f8b3e26ac2e74251802e192445585df0bc218f41bb843e8117022c37d88aa83eb07d414a41e783ce29cc1288a7a931f261443249618b2a1a2a26cc1d306f1111626c84450bd923e6302848d891a122c01046cf92c2270c1af898e8ba7115c2e9859d0cde07ac25b88f882271b3c089853e936f267c40081c113e926be2c6852704ce15fa2bdc2691ab90d3e223857a81d706ac1a780ea935b02640538470935710042b449a386de0d522ebc5d70c55261625c885a9057012c019882a859b1214257429d8c7e0b34320406780ce0a7465246618c9619823a7c6490e9d25660408599084d255622383f6929f13ac60b494d835a05ca27fc47702a2317c24984ff18c525261d0825f07c124462758910928b16e402141a5834a1ed244ac72d1129250601a82928baf175c344493f86be2eca3ecc7d9118d05be0758c5102dd24e653684bb148d24ce24284f30da2009c257493194da2a84412492d8e861fbc0e387fa925712ac047c4a5004e023a049c48509e621bc3688093004e12d425585b9088524a62d6886e8d0317f4301832285472ecc1a28cfb0d020a8a12fc4f904bd23fe2dc82849073074c32280a701521d841bc47b18a3e20e214fcca111fd065614f81948b5f182c47b41998b0e16ba022c04518d9035606a81988ca31944458474d8b320dea332c51f0f61193e2c3874c8313164c32740c5831203122d1c5890b4516ae2c385aa835306a463b40458cca011227ec37109f9245601e8c60922714dc1ff8c6c838b12e40e24911897e31a2483c55d1401071623b867d038a1342482c5f5068d107e28284d1089e0f8c20f490389e61b4c480c4430125189e26081330c4d23fe608800691f707641ce43998c960e6247cc4571461016627b805891eb053c27348f383ee091a220c6090ce50666220819891e313dc2dd81d289eb13d42e848398b72010c2c2858d056503a607483048bd320e42f44877807e21da477c4b101be0a1a476c39f105123ae13681fe8eab0ccc3aa48e784860ae615c823291c706f463148e18a1e10a21ccc3990c8104ce23e849d007e0f5400e83a1095a04cc25848df86de0e6439e48dd86ba2eca454c58911512086325882091ab13cc24281168e831d044ef487d85ce035a326c64d10f9234e23583ff0aad022e37d88970115233e2df863c8733192c1cc8397059a18fa465c011003604321ffc2b907fd232608180f305c922d6691864088cb039423248b3866206d2458c59300c522be0708170818b031401c8084915b16b4455c6490c7d09d600f826f04ea0adc3554887815e14f22dbc58d04d20a6216bc64905ae16da171c6510b260b8c2f448818c2224fa3eac599053509fe1a8885884f7221c440845710d904ae13f8adb15a209ec56b4127824e04aa35ec47d0fa91aee328837a86130bcc18486da881f162c2cc8006834318bc20f8d25084905e60d080e102f10a062cc840e84ff0a045ca827f16d50a06140827d16cd0b2635d82c90d7a282a218c447086122a628c853e914f163414d41e383a6078a156c2ad04650ff627183fc8af315e43024431856210c2191c32304ed10c60258d2a882310c420848a5897a12fc515489d92fa12ec4c248998b260b7c4384769936e12e44d5412b968e2a9c0958af686c30d843b448978c921ed235fc6bf14e1044e01f811282d705ac36b488986b606ac1aa46678bda0fd4439860481d703ac0b740c38cce030a442c1c118c51e4e3c98233048d21fe129870090fb0b7c2f0487789360f5a40ec51f1039032e2ca80ca805f066c017842290e7007c00e8304831f164c0c7447384d211cc063c299018e0212438c215052921be279863c90d71ecc22b87988387070c47a855f11f121a627c8867987a18f2430c3d1123121461198242908b0034270484389f20162420c9ef09be276241fca3b148e156c52045b78b6e178241ec55f0ac228d241dca390aba28fa41cc2cd0bbd1c3622584b48187161c2d686470186177a37fc58f0c8e1c34061c0c30bc11b861b786e102861f9c32586fe906b0d4c00488188dff1bfc39948338a3e1f862dc857e86ff0d7c601837f049e1f82418c6070c8e18ca417c4a30aad20b61af837e9057038c010482186de0e5a08ac4e7022a138221bc59d086d0c3e1ea801d061d20762dc8550902700e4044480d840a32ba402c2190b2e14ea12cc64704b207aa3eac3c909390b3622682cc8f8b16e40f547b589f619021d9c1ad07651ec62dc8552818707ac0a287e6806300c406147af897219f2396c5970e5906462c6826906b20d5430080eb0322160a20ac5950a81063620a8039031916ae2d5804281df03bc2e1412d8c961bec32041298ac213ba093c129025a049c5824133826604e23d5c32304dd1ea619186c68f4f0264053846c8a97152c50147a5803e0074182841c8f3f297451a84b914e1) (ReplayFast.packedGroup 6 0x7ee1a0804283db000402181a90952259a0d4c6070f8a147c26d81ad03da1812021c2bd0086274c4e589cd0836245a021c2c90086118204fc2f105ea0c6445c404380020b240c985730086027a076c46f0851027e1dc854a808706a41dc814f0086136c0768beb02ea1b943d38b4f17d2140414440439552279c23b849118be12dc27584ae8003010c2fd81fb0c8e10bc00087c50b72251431a86c9013e16343a986c68003010c0fd847500022714093c647051500060fd80430c8e10bc2fd84750002049c4ea89df13b2276c15288570762264c62b83e1093d0ec62ad8aa9151e10041d8412783f6133409384cd03f61bcc4f5412787721bcc09344cd868207ea24fc49f03d512a64b784cd12d107ee02185ff03f616e426c89450f6218bc2ac84a909ad13662f684450152029c26c8644857b20743328c270f6107ee16482bd059207ec230442f8bda111421741fb80860b2423a81fb0772152c5548491140a12e44f8428b93962734287828b116e2a7c48b428b86620a2c6154533927e2462266c3b90db225d21a0c6e713c90cb64f581279552279a021c04307c6309c1a086070c8e0cb409389c7138a11dc319857103d613ac26843b18fd614cc268432d8f8a16e446987e6824f012c4d283f50762191c30384cd13be0a9442b86330ae21f9c0f5835d09d615944c986fb0cce0cb417389d7073a115c0934565851a277a266c6e7099a27921a0c341099f274c4e889c5139615842e484338c22245a1a0c043184e207402182c908c20b241a083e303f60ee435382888683280c4fe874108bd0a2655489f08087010c36483410c8e0a9400089c713a2271442a89cd08ee0a244c88c57096e124c4e242899396156c3f581bb0b3a080410285850aca22da000c6c90c8e0a942bc86c90ac61bc4379896913be215c14489930096276c0dd8201040a0cdc45c831905e20bf41cc891906ba0ae430983470002133c21942898d92276c2ad82c5151e2aa420382890fd60804102859d117216142b2c3310ac91bce1dc874a8c530cc431446f193b21b9e23b828b0cdd0a9630382a48db32aa44b8434180861b2416482bd0d92064c1a085788d93147c2dc858486830b240fd846107722e743648b2b0db20d045ea863b0b0a143429746d992ee25c430786438d5e25b215ec9d3057a27322b9c2c913fe0d2615e89f88087010c1a486070c8e1f9c1f0c5730c650d2602186350592190c02183490c6a15e41f086358b72207c4a243e183260b240fd846107721b241f0862f0ae618fa2a5c45f14050f861598b83152618cc31a84690f5626ac5f68be901520aac29283e117622f8c2e5854a869316344a282c90692190e4e989c5139a183c2e4c6af13910d262c68945069215e64f289d5099b27ac4f380db15510d262c689450592064c0fd858d128a0d24230c9e1057a276a1a4c58d07722a4c36486330c6a15f4286842883f70b244ec89ff13f2183c0e8c6af13dd010e127835d08c2010c30386470f5216341bd894503a2271c4b38643116d07460fd89e513aa27ac1dc81d083f707ec1a489690c8622e21a4c3b903a225d432188c483a32aa44b881d1118107ee4b78643117d010e23082b506ba093c1a4804304de07ec2bc84cd0b9115e63e986311289133615a826f0a4e07ec16484cd0afa18c430244cd8c7615e45428a99099a2a72021c35d00860d222e4c9e513aa27ac4f3846d87722aa21a4c9c712ce05441a440438b1a064c02185f90afa16e42dd82c915322a4c202840114fe2a6c064846c8087163431986390c6e010c16486d9059211a40c986c902ae17244b489df13ae054422b8b388b930ee44fe89f90b9227ba230c2b508c218c42c687aa8db327944ea89e701b6117a364cbeb17ce13345954461856a064c230826f04e607ec31d85b90af2181c36444619062064c23085f90afa18ec2dc86c985922a645428a9d152613344f280db13a91186133835d049e18cc31b857d008614941648461015a1fe43fe87f711c21ffa230c46103a225bc4b4896b12da0b044bb4461918e179c462846111811aee19784a082af27840ab89fe8d6b192449446898eb608143c44687812a1812336c1c10f0d025602580948cd303c40bfc04b02fd17ce025820d0182149447c45dd86ea16f431f45678a4a1de22a4c5870e9d14262d6879a89af16e431e43af89e6050a047c4f310de24cc04785b909550a962c686328477191c0f2c5d11169039627984ae8047099404080e5074a0ebc01140e58096039401041dd8c8218f41ae859d068a17cc2b541958a3e16e43dd857e825f1b640ca40ad8096040c26b409f8a3e16342ee85848097012c04f8337013e10ac025409f8e52027c0568718813f027c39440b98442165c2b3409f813e02e2093c1b70a1102f6110829a815b1b9c25f80ac813f130c3364051833a001a027c5910d7501362c486328097012c093804d066204ba026c6f3073e1bf2025c051009e013405e804a812f087436d404b8e42012c33787288097012c373804b013e025c028804f0e3219a40f284bf167e2d4c2a48b6082370d7c35a8c028097049c025833b0e51012e09382a50dfa077409386fd0236012c028804d04761a8c60584b70d11012e38e804f0096056c1008205048e0b7c37842a5865e1bca08dc6fd0c221c94152811b0e390a9609386fd065e))) (q (q (ReplayFast.packedGroup 6 0x4444ec80a303a322e4608836310ad044603280a30dce0442064c0c91135049e1c5876e81930e7c485406582aa0324000806503a225dc49381db10ca27fc093880b0fb1076e02589ed12ee27dc1c6879104120cd42f08bb2824f012c325832b024e0e64432835d124e0bdc325837b0b160d4450441d1801615844928561082e302a005c00b123d049e19582db042a049a0d4c96f0ac225d2032c0c9000206a40e881db00ca231c12a8257901a219212ac8c70c9627b44fb838d0f22082462f8747199908260a78151100602041ed40658c96282c306892705ee304443280651412162c1bd406580ca10dc1a841db835206240ed41fb8a22036a0f3c64b182107464bb86430c22242a0d4c9ff03a2184448f40c9819205560aa89de82d3300c48c415593b203b64f0856110c1032606489e513d627b42b083d11235032606480ed000205540d481e7028a05a449382f706be07ec1a8820110ca056c10a88c682d30b242a1856102d224920d4c00101da03240aa81a9134228241ca8201124e07ee17b835f180624fc1a8824f02a2219440181ed8b32020414c41a98352076e20b861e835303240aa818987a215b436f415593fe26640aa82a9123e05a617b835f0c220c946058327097a0a8a0aac9ff02a70f4448f40c9819225ba076c04301da27ac4f6856102a62ae444041538d5e278a076c001008603242c580ed0592207428f89450b7208241278145180605264928561124d05164cf8561134103b6000804301da0322094c3e70dbd03b623b858b01da04a40a289a10c220f9c30c41459806093c1e88833140904a649089270a3e25142dc857f07c6093c26884eb0c8a15b41ae86190bde0d12076c4770a1e03b417b837c81db249c30786af123903264ba89770cb21b7a021c91f13fe002e04f8c0a8003002c235800b0002010c4e38967138a11dc06489cf0252259c48b80ed139a188c2d88913105d04a623b8537139a245c076c2f7087903262d688ad03d606cc0ed800e81430ad4139842f0f51010e0058001008627544ec80c313ba02842fa83e512d2264c48c835f06a231fc42b859d0b261932050c94f07ca05a40f540438016000402180c301421bcc06484750bea27a428889950c92246c1af80ed09f604a43f3835106f22164157866a825327a42ce856b04a6063c42c40ed932a050c45a81af095e13144f18c5d0f0903261dc895d09210286379896a8087279423b80430a6e0af42758c1713f5010e4f2847713f2030c4fd85130086253c0f5404387ca24ba007c5350ace193a005c00b138a271c23b89cb12ce274c00782bd139e144421985f705ee245a007c9d313962734307855d0b91002e000800b008602842d88c6d06ba03b400789e912360bdc39a827e801f012c636837106e60d742d8814513ba246417b884301160b641a888570b26003c064818919220a5a06dc2f70c2217da050c129014227544f689e70a1e157421440a1809604a432480db014227740a4891905ee210c01d808b03a6275c1ae84eb06a2215c0078a13089e1044282414985862772050c0a114121c142ce8735071e2192050c0a10aba28041f287050b3a1cd4468885e8253279406d89fb025227e42d88c6d06ba247c17b8735141904a61f28513072216742b782530e6a2172076c51f0b56309c2a840db8b0e16b40a44043808627944ea89ed01b6278c25c86968087002c000804301da04a44ee89e107ca14442b7825310ae1aa42c9804513b504a609481458a6e13ac23b8c170a6e13ac50481c513e504a623b80a102522824502851107ca15bc63f8c0f068615142fb412983da241a050c3b90142117c50040ed800202ce02585870b5a19242ef85490c7a05144564043801600044ec89ff133211dc02189fb07ca303c60b84eb0a6e27e430785131a121b8a04fc4df13dd010e2a482bf105a247a005c96f12ee25ac4b483b90cb219f2000c0430002002c4e3406780960e641b98a1b05a223ea005c6e71389000602180b30002275406d866f096e125a000c0b30002010c04f80ed0de6277c005846b1325002e37987110e2a0f9463f80550b3a168412b85f103d6054c0aa84eb09a211e44eb86a70ba60ef4163800b00cd03b60598001008627744bd874a81670004021809f13b227ec4f283e508ee27f438f871b0c8e303c60b815302aa13ac0f5859d03ba15a412b825513de145435384ed00b6174c1dd80b30cad027e4b9896f12d225ac4ba83e5077206a40504043899e000402189d512d21c544ee89df0e2227644f083e5013e264c63f859d13be27644f0856113aa27741f281d307f211a44eb845717f1027e2b083e50252015463f83b7077a095c12a859d0b42027c0768c0f09aa17d427588d7068d03b60a981550cad027e22c82c70ba9010e0008043013e03b44f58a07141607b628883e508ee0ee424884ef181e015430b8d0881db000404f83b901da27b409489e881db000404f83b901da079c1f281a9835231fa076c3b909de03b450441a98b8e102204fc09f13fd049e1268c390739027e4f2836713dd010e4b9896f12ea25dc2b080a080030004021809f138a06a44e38477024d027e0218001035207b40fd8289132627644ed89df029e0cdc02581bb0402027c2f08346851307ec00081ed029e14ca0fdc001008606a40fd83b9065a07ec1dc874b0085) (ReplayFast.packedGroup 6 0x2724048806d065e128410d808915b9015e0218059011a09fc076886513ee274c0ab880302fa015c20c867d0e7e0f8c0a7847507b227b2076c4f11816082c27584f3022e19f448d408d93fe27bc3fe81c1040614dc2a389f880b3012c000804300b2001c2d6858704a10166025804300020bec0a08843011a164c00b80ab00ea1c5a021c043132603b40aa404380860164051806f91460e7c487405980de0164021838b02f507460c0806b0a0e125c249829109d60ed423a842112360fbc1f483eb07f905ee094817b0eb60e7c3b2417b837a05ec0a781b306ca12ec1c68c69092622ec275847509c506ce20688bc82531f343fd83650e8501660378043000201644fe880113ea26dc09487550f1d04a625d812909760bec32386070e1e141c249814f09d611d41ad81eb0c0a1d3448441298e82125a02cc0430eaa010c000812900b206cc3c3868f0e9106ce0de869d02f6216c0a7830718b504a60378043000224b402c869d0f8101be0d980430c0e0004323829f00de0f2c091c8170246272445b83650f01048e09181d106ca04a20e8c6f31175072633e89e28367010c303800105f60164003818d00960cc40e784a0831b149453241298de61e12091c6f313c501be30380010c8e0a7c4fe89ef139601bc45f8365102e1e22037c45701f62a8c3c4405985f622ca021c043025201bc0008059100627dc0c684110246282c0e0869d027a21920c6c803038205ec148814f03131b444f6416983820bec34e88650b32261c134824f0e02282209ec2fb065e06d2094c99f02522682037c05900de104407d81238bce02de1cf892680df00041e5829113d901660218059082e15840e8405980861b7c0ed405581f61042005c09500dd0006000800b016e012c02a800b02461644000805909e600a4045853707d6066c2338c6710ee1b4a091c00b000202dc0258055001600040b4848509e6210c014853702ca17440968443095607643698123027a0eaa0b4c04b0c9216b42c3819d0bf2016445681d30afa1bec26e82ed03b20efc0c5818d0bc90156005800100aa02da08bc3b901221cfc3fb40b789e614dc032c92b1265015600586490002121427981e4801701940058055022e27640b480b710ae2a0c40688b882d3045c02a800b00ca000446a89dd0c8e181c608885704a605a44c94117801611ac02a80650016191c3038c11022e27f44fa88630cea06243c78333101a23120c4c3650662231208bc00b0c8e01540328001022e062433a860718222134198880d11450626000800b00aa19d43238607182206241ae83ae83130a3442d8381038e0cec3a441178c8e181c608885d09e623544fd825303b90156005867500160cdc005800100aa13cc242899f13ea08ec4db875c80ab0004279800b00aa264c076c9d70eba0e2c0e3878280ab002c4ae805501da07244c840ed80020194005805502860d7414680ed10aa00042428065001603b40f5859d0c8e181c270863307c6163463f89ce81db050c1ae83b9092211d42fa85a880ab002c4cc89ef0eba0e2c0e3878880170194000800b01da06cc12a84f3022e079c02a41178bf6045c27081d30312282212ac25513410156432848511aa138450483e304a6015212ac927127e053c36841b38366277c20b81db981624920c4c59d031106ce0058561036607461e8856c83671b7c005418987c631fa076c00b031203b44ef41898016062450587410363105c34b4189800206244e9815713ee1a9c1f18028831315840c4412784e627fa005c9ff0016276205bc59903610196032896912da028c44d8365024d01964bb890b0cb2302a000c0b708d602dc0008065036627642c886070c920dec0e841b3816e181c00080650b2219241bd8c11036609540ed8477052e203402584770e06217c41b82f508690a5e02587031182222c06182f7087a230a12ac999117e247c17a835f018628320d9c04b12de25ac44d870308ee25c42878a9f121502de025800100ca164412a80b7036625a44ec88571086022c23382ed0d5a16742d6887f13b907ee27584f10415066602289f081b713ac10540b784aa0194000829703320a9406d89d512d227644f087f9016e07ea152c04b0c9210444218a13011506662c88199187507ee2d284eb09e214dc49081fb1401095600080650b2219240d9896913b2095442b880d06f622e212bc1510a6e31b4275835d120a134a12ac00100ca06cc4b48993052e1fe44eb888513a9082e29b89208367036c00080650b2219241bd81b313ca27b445d885911b2278a0d9c00100ca1644324837b04aa036c0d985e7131e203404f41b383661644324837b0416095c463420b88ee19f41da84f104160b0440d420b8b2219241bd88bd1182114c20f41b38b2227fc376804513f1036e12a80650002010c14b80db13da0e4c4f140db8522164432486330332036c4fb84ff1005066602585ad0b2219242fc82df115a18f432781990bca06cc10542978c920b7c0a6845103de0a5c151c2771a260ad431f42978096192460882df08a217e42c885ad115a066413185e50ec618f2145c151127e249a06dc4770dde144406d856c851313ac29b84f1133509fe3248a1e84e7302c48f4255800201944b7897712d625b410482c1113508262c8864906f5076e45d880d10b104462c587e080cb019432386070002)) (q (ReplayFast.packedGroup 6 0x13e43318421186221cc5594047800200bc02c847d0c16192c03b81e7199e061c07e809d09f613e402381dd0c7e0ac41cd409d8c9619040ef83730d05021e27c88ce80b300bc000860b0c9618cc02c859b01ea041c082847d010e019c3258175012a062c30281d903aa0274320863f09f216f4055409d83ba21cc27c85bb0585021e23e8105020e03d4305864b0c66061c062808703960254368809b013a0e6c1ce86050f56196c439828511fe18ec3864067805215c44374059800203f402c802f0c16192c319858d00ce11fc279802910de034c4aa4067800211f40008059005e03ac16d806702f105d634f87b502e9019e00080f5005e192c033818b0d3e0e6a033c02f03aa076425b800101fa192c34181df09f2019c01781d503b2000407a860b0c960e2405584fd0b820a4c1648201058e21cc532850d0a6206120efc64b096a097c09640eb800200bc305864b0c66031403a828f07360e7432d886903b900be000860b01d600bc323829f0c4d04a60ef8764805f000407e812f02ae0004075802f0c16001c0948203096e11f424e810501ea0f0c04a817b0c09080e09386df0f2227dc54588648253000412d82030dbe04a2101c78913de1d7c4e5402f805e055e4cc89a10eee051453e8996805f00bc097ca0b0f1e27d425f81da805f03ac101820b000204bc0408279081e182c25b847d01ea0414477849d0742055c01742798dbe02da097c001025e096e25b847d093a0414187412f84161b7c097420b93fe1e244f784b3038e187c1c285cd0a15081e55b80b6840700041018107118e1d6c3ec8a7d1179080e0008107117d03ae07588fd0001077e48e875f122d05e6305849d020a1e941ea40eb81d601640bc800d03be335c3ec41f78ac21e3c25f89f483bf000407e89ef13321e240e389ef13fe12cc1014179800203f402c817900b2187c0d4c1a9097e06be55b875a83532adc45e41858c3e27fa0bcc97719ae231a0b5c25d118d04be4d08a0b02531e444e9875f13ed048e60a8c7b0c8903ae07580fd0001045e10388c681d7000423e80ea821f116c34140eb8002182c07a810500b2034c01081f7058e0cf4046c249011a0912069c10501ea182c4398025096a08ec0c68683014a029c0d780c38b861912046c0cd1a8101660838000801b06a44bb40018002003402c833705810166000800d06de192c02c808d108622b439e803b112e022c08b84f30736034c1b7864b054a0b8c3188823106a05c418189a2811b0ba41b7864b0fc6022e421808a80b300040068059011a104202cc001001a0164046c3350551016602c8001001a0dbc325873d0f6a13cc087836f115e1b5a00bc36f0656005c410873302d60b9c0ef4059800200341b783dd000200341b7864b09921cf401d87b509f20dbc325808d07361f8c02c80ab0b820b22046c2e7041501661b7864b067e076414e804b01560d6415d80e7030a2e445788be1162e2ef45d5831f025d0026004817106062062021c8030dbe200200bc36f0dae0cac0bc8732801b005c25b866f001a264c4ec8043000227844eb86a913b631b4022835d0b0e164c62d80070ff1005e006899313ae005c02186490d1a0e2c3c140578a0e1f5c62d4017801a28544f0400d801a01bc051800d13420f9c605890e801b005c4ae800d00ae005c0218649000201642798929090a211202cc0010c0e192414f80590c92205c3ae81c10251016614889e2801b015c00b86070086000402c81230186023427984850286003427480eb0c0a210c32488170cde039c12d412393de272c3fe81c1031e153442e405980020f2c02c808d8c92048a02cc001079619244f789e5102e09e202bc0a3002d0156324819c802f010c000805500ae179c02c89f7011a005c401870f061a1c2462d404b80961ba2172c04b14350b6602588f885a3012c24642c78096245214ec04b05390b0e02588388583012c37042af80960e62154c04b11bd0a9602585e8852f012c3b842738096221a12ac04b08c9094602582e48477012c18d422580962322045c04b011502be02580ae8427012c54b420b809634ba096c04b025907ae025870683d3012c37f41e5809607a20eec04b0df507460258796839f012c3ca41b9809606e20e4c04b0aa9071602586708333012c1094193809611ea060c04b018105ee025876082af012c19c40cb8096032a023c04b008d055602581ce822f012c16c40ed80960892055c04b015500860258020813f012c241408d80b2055c3f44059813e12e448e880b0112164c4c2405780aa010c000805713ee231c02c801710060704540870f089e053c1cf81d080b3055c24b40578002010c02c808d00ae005e0258591002e210c324829f0bfa0504055846700ee319c21183a3012300fc1eb40598002023402b83cb0122302c48b80591235024604881c8811b0e4c4f7405998161bb406d81c480ab010c02a80590c92183400084110ada02344fb829f1006070417d884304fe03b419784a112863102076c04b0b22005c32485ad115a0d741bb80ab0706119c447408d813e164425c80898836066202cc055008619243068001053e01644fb88030382123a02cc001008618343248055053e023402bcc0b09e2082c275891d0e7e1f7202ac0430002064c02b809f00aa09fc4c7805913ee274c349880280b3263c20884b90ff6) (ReplayFast.packedGroup 6 0x1ddc02b806e811322c4028405d8112031402e80050002034406d86a90142045c62d835d18da217c4058920822f1cec42d40db8002001432480d100a21f343e0880b0fb9028645e812311810176062803b00020404002878701420172062c089000a192400089ef010e217402887fd0382316c1c2835d18da22b445589f913f61674289856b04fa0602028c60b00a102260028089018a2664451896305ea1aa44cd8c6d06ba01142c38593133a0d4442640c581b603140448001000a021c09986a9024a045c657820510b6048c42f4117824a05dc08b84c3126504ce0948133195e081407e87c0826703f43e6412991361a54424412592da25c4091c43918b5045e45d82571181036e04488bf19ae25ba062c08900760014000876f018a03443a440c58eb61a24657408980ae0224002803b0eee1e243c380a198b61aa41ae8c6d0f15022601d805700b9021e00286491162000202ec001020e1d0a01dc005000200ec02e8087134227dc0448133118d02260de860b05f611f4068838106ba2064455405d8076021c4d08177000a1924000805d12ee0a2c4f64087810e00ec0028089132e06fc25f82890a0d02260028649010e00ec0de838106ba1aa46368641122227c2043c1250245017609d809280770494002803b00ba1fbc07587fb0c921a3202ec05d0002001432488b1024a021c062825b02d6164425f8088810f000400286491162021c60588651016231a043cc0b13fd017600080050c9222c4092805d018a04140b5405d8002001448f8649116219e402e8695118e13c432488b100ba1a5445e81c701b6141a02ec68d10b500ee0928001020e200c0758c0b0fb9003e050800e800b000401d872f010e00ec3258001025204040028a0b118a2494179880b0616218c19a820100ba0b6c122835d04510016000803b0252040404380050286200c49388c705e60c2c3258117066a0174509835d06de07744bb8bb3029e054427b89ec8287000409481010286021a094c0870252282c49286110c3a07dc30d4129810e04a40a180b7118d050e2b0861b0c221584097cab7111504a60948143025e25dc01d8927028a0d7419582af007505165d9814f02a206220a1c0870ac21b7c30d8611020a1d92097c03b000a005a077c0ef0c7d04a60438005100618b4075861e810f048c4ff803b0c96054c1648335010e049e50982e4824727fc021c043117e037606282d28087247c000804302021e22021cc1b13dd00ee01d806f008618a401d8999028a268409480010202055c01dc0430076052c06e8123118a282c4fe8127073e0522093c3d11249048e06e8123024e158405b87d8824f081c46383d11115048e06e88cd117d037601d80578202000201dc0430cde04bc00280430076048c02b80dd024e050c0fb89f70fb204cc3c8414383521e4446389f70267317418687090e1d037601d82fb000a000402b80430c1611f430280dd059204ae08480f704750376286847d01ba14ba091c05703c218b449680eb16c1015e4fe80c500ad00ee02181230296048c01d8999000226840a2810102532adc45141238076258c0918cd71145048e02186290076055a02cc47d047500ee021866f000a00ec0918043000a01640008129025625d4099893313d504ce0a8893f124904ae2b08ab70c3617ac29783b50346040445e889b110a22ea094c62d07a21f72091c00512de1ff448f893f029e054436889e480b304bc00280430002016406280eb007607dc1e8861b0bd614bc1da81a3020a1dbc3c388850f09041625f891c81d7200c3a184bf0ff503163b989fe80b3001402b86df0075015e3fe8185024627ba021c00100862664260899f0ece2682021c001018a01640218005098e12dc0758057020a1e1c0de838106ba1a743f3814310b616740c889f30e02093c51181b281d700040218005098e03aa021c0010986010c02c80c5096e049c0ed8a0a824f0cfc36f872b0e4e1e444fb81bd150231a43918c5b0ca60e1422a85cb033e274c15081690cf6231c361839f06d9010e25b804280b301644f780050ffa27f425b81850247070454085cd0709015e4db805713e904160e0875881d712dc3fd892d0eb1010e00280430ff9031600084c1000a12dc06281270292302c01d40c5800a12dc06240d382522492062c61f007726844fb88030076316a032c4f300c9012e16782dd015500ee4bb89a106be249a017c5b90c89001601780050002192c305829f000200bc002804b007604cc399404b805e0014000860b0c960a7c01780050002182c32586330096166c07a81050936126404a836f0c961cf431f86050ae2128c0dc409d89f202aa025c005005e012c16d8660809700bc002803b86de07640ea873d0076012c0c18358800b00bc0028c57000a01662608000808f2d342da8b56801b0034023840308022b72023cbc3080e2b7a006cae1179210145e24005800211f40238001005e00140c5814f00b203f408380f5020a182c32586330b16079c573817509e600a443781610bb2048c3208413025a039c1ae84af095612dc11d82f1013a0d1c006409d90fa10c4095861f10c90016000802f00b230e40ec80f5020e0414305864b03ce2b9c002849d07861b7427c81dd0002182c010829d11e50016000802f00b20014368860b020e076402380fd0c9618cc2c5849b013a)))) (q (q (q (ReplayFast.packedGroup 6 0x12140b28a8c80db180c17f828680b70c640818192802f185400b80db01920b2402d8597042202e44028c25065e146c1da813b0112015c25e849680b7005c06480db0c2a016c07d813b020e015c25e80d280b7032400b8149022a157c0a180c9002e036c06289d100da281c02d86150592087407a899f0d32032c250832f027606f40c040f581b6005c30a80c9059231bc0b4860100ae203c0d840c580b6184430a82c9043a165420a80c5079214ec02b8c0b027e03d208ac0170192052430a82c901b6280c500885f02e6273410e89f1023e115c205832f039a0f8c1f284a1076a279c3ef85ff022905ce064801701b61854164821d082a0f240b940c981b603240bbc0010b1e195410e86a30a363094044851b07a5047e49089f118361e2a064c0db0002032400b861502e6183c08f4173924227c41b589da82d7040c0e441578b26226410a82df02ba0a6c1238245065e19fa064c59107921a9407b80c8823f07440ab40f5827612dc08f40db81b6005c02d839f01e903ae1e480ea823f047c05a41498ffe157c40040db845a0002069cc0b00b5032e4ba855f12e1016e490855f1249015e4ed855f13bd005e00b80518e5a000200bc0570196041c0a4805b0196001c02b800102d603f40288017073e230c41486991145005e487801701a5032e065814900ae00040b581730c22187425b800100ae036c28b847d0b5e31244088303079e0f1c010405b80ae00040b4805b00ae05dc07e839f0eb6306c45e405b82ee015c0a4800102d6249448b888b106e248c003891d002e242c391842d04a633540db84eb029e1adc0c5891b00d60f9402d417780ae00040b480cb82ee23b43088057029200040b5861d096e032c100815b118622f446288b70f9a102c48183e51175032e000816b094e0ed41cf88bd118a269c065417780ae0524000816b02e7248c41b89250fba245c48e806d00b60f8c1f2891b08fe25fc27340db8a2e087406d83cf078e064c044823103fe30542a94009835a00220b5c51700d105a606d8c6f02c30f1c0a5c2fd011101663058058821719fc123405780021cb402b810b1232184430a814b01f6055e208861c8297042c02b81490002145c3ef821d0d1616544e283b510ae1fe44eb843b0399042e02b88b912320bcc18688b880af00040a5821d0216052c000821d02960004253868b0b2a1bd46228615076a015c34b832f0821042e0a58001094e0ed407d810b092d01464b680511215015e1da84a10632180c01f81c5022a125c552805682a308744b0414b8002052c30a85e7062208040ab414b800226340a882010295055e25383b50fd1054e30a856c82a3088c249414b894e0ed434b414983d600020a2c32f0c1a0bec250820d043603c4037c25100dd050e2af886282771b043c7413391ca091a094c751000604962dd83f48247038c086411789e612aa062c595018903d6462855f1181036e10e80da81d7165420a80f50191037610f820f004102f62cb80bc81b714f4068c51b0a3a0222065c829116e07343e640c98dee182429c85ff058d03162a083c5019502ee26186bc816b146c2eb40a1989e038a049c7ad09721e72047c47d0969022e24284f48113042407b8020810f1c8c50c406f84aa181202ec0e10219015e45089d4802f247425f801680a3306c3b740438992039c257401781fa1d92007c62f0afd001632485ad0b0e003c4564001800a000442780050c92000401d801700860dbc05d89d3010e2194028880300da22b44bf88228087005c043886512ee27fc00286490002182c09d819d13a62824493825305ee0d2c0a7838f0311005e01d8043000a0dbc636805d00de005c35480db00ad005e002803b0002010c3248089002d01be002803b00860dbc4f7806f117e0a9c06e406f8002040448f8c1b0f110176037803a80af1aa449040178202005a021c057008600ec002800100ba05dc037808b0192024c17b88ed101622ec23f808f11861444129856f06960f8c47a408f8c92023a049c88b0d2a20da045c04300ae01740bb80050c920004080813b0142184404989e318321e12037c0050ca2000202ec0050076010c324800100ba22c4037812901a2022c60d88ed101602d43ad406f8c9222c4062890a80bb0004080805d020e03ac605405d8002041c3ee405780ae010c002805d010e01bc0a880c517660d74636841b01b72304405885e81170bdc04540c59116203441b406f80ba015c0438043000a1924000806f018a03463e0880b0f99031600080050c92010c02b808700de03f400080050c9204ec308825b0c39022e42d87db117901be3058837033a04ec491838f122d0176002804300020404083805d00de031406d8001000a00ec0218057020203440a88611020e132c305808b08fa026c04c832302e6045c46e8c6c822f045c4f9825306562c7a08bc61d0c3612fc2ae878a81b719242c3806281a318440008101020e03ac30e40c58fba028648e8765097e06fc0fd850680df216c41b8c1b0e91017613f800480af242c064896d0c2200040808c190edd010e4b78043117e021c42e82f5000a1924000860b0c6606742c889fb1396094c66a8a0d029e0d7463689f90c1e1b8c28983e307ca17dc4dd89e4808700040808042807701744ff8005000200ec46380d104b900ee02e803b00ae1e4202ec05d0076) (ReplayFast.packedGroup 6 0xa3412f8380855b0ab460242b3856206f415342ab855626f2158c3810d3a212c1af8846855f1fd44d4827d0a990ab643581bd0d390aae4df89a908da26ca154c57f0b0214941fa42a78eea0d7c3b6425f84be1d5a00ec267020602b435583ed003a0b82152c02104aa0da20ccc0fb0091049608e81870b6d031e11b825a8073066401c85b68027163406385830afe004c09242a1842a1b6a14fc001043a00cc36d803a80b714642c4860d00b60e8c1d289aa853b0eb409a41d7806616e428f8295018a156400f83a903ae1b1c31a42958a3e16e415981950afe0ffc40f428f92ae157c4a940c98c1e184406441738d9605ca145c47d0c1a0c4c07b828a800b19242d686b5000a18f212ec5b904b90a2e084868684170bec306820a846b08d433241bd838e06f440a42898522125c1dc8a108503077c0fe82718dd609c4457420b81ee0424105868684fb1dfc0df87f484e302941388888802b270400a8852833b073c0ce42798c5e0a6a13bc2411281050e291814284eb291443a897d127a1a644d9426f92620e0212fc1bd0f91097628f86b103e508c6056851f0461096e2c68870846308c4475423d8f8628ea0e0c1c10f6500de01b8c1d05d63502046c0e7094a1ada024c2fd0492023411e8048840f059c24583f309cd07de2778a7683b729140ed897c834708540d141c587a207da06ac21d1151007600f801d074e081c10a81c501aa0532129c0c50a4a09d40fd419f892e24f207eca33148e115c507408581fe085407e8597018e06d417e8603033e0212063c0c70529093641d8a46849309341568248840f162c2d382070af9088e2348223178106fe0df81bd137108160528099040900360068251900e25e450888e31351092e3368776847b026c11940cd8c1a012433f80cd0136013a11dc0e7198a0d5a102c2ef10a1017e2dd805e840706ec53141fb87da169a0eac1d514d9075e292858480df01bc51241d59466285c531846d14cd07460dd87b6839f1ee452084bb14cd068649c87be80570fc4015419d94820a4452b4127944e29d453c88e1148d020e513808314ea0ee452340ed948e296c3df838d14d9020e523867d14b501be5228a7708da29ca019c32b0065013e149829b0b1a0c8a019c04f006608f461c825080db00942584033809e30e41288319009e00cc0668d41028e04c4093876a809f0004312804f0656000402d801f01da041c04181d700de01b410e864b040501b60278001020e075c26481d51a52076416a8c6f01561dac224806c81070cac128804f0656000402d80ed01f6013c195810700de0b5410e81fa80df00740e8404f865610ac0ce804f039e097c0ce808300de066c1958253043a0854106821b18e20684102406f839e020c195860d049a00f418a820d00de153c1254083833a097c0e7825d03360b5416d808304b6087410d8c71084226b435941cf839e095c12d41cf84be073c106821b0c1a0c5412a823b01e2132447741cf86560c6430182ff039e049c09a414b87be052a12fc19d04ae0344000425d833a0544000425b84b60b5419581fa826b04d425a419d8656096c16a819d04ae07ee18c824905fa08ca0cec19d07be052c12b83d304b9052e0fd814b0b5d067612d82e70656000410e8319033a1be212ec4a70001096e1298257843a0002129c32b049904d609a84ac84a3192c1ce42458c1a03cc0818313015e1812116c4a312010186030801d07f5043e29d868b016901be54a806e816b17fc28d80b5021e23ba114c00704da288a111ca0b13a6115c4fb42218f1e1e0422b8786841712040444207856e09ba0b4c0950afd02162cb8084821b0074009810c82b318341898168817b16541e28158810b03fc250860d01fa02f414a808501360c8a102c24b05720e5a101c8e7072d07ee29085230111076e1298874830b0ac42e140cf8cba0884067417f829a07b4155832282a7042c14d4105857618fa07ec2210cba0c6407f81da807700ec05dc18501f900ee082803b0176000201dc185007603f60a9817e807704140808017020a061407e803b121e2adc448888d0f961a4c413403b802e061401d861b156e183c44a41f78f9e24d201dc6150075039624280e483eb087435d41b79a2606dc31f41e7860209940efc35b111222ba0edc3c5032504160c2876502fe061408241d187be073e2648286838b1a140e282808143028408641cd8da6066c014409d89f6027209bc59702d5034606881368373165c37b82110111055617d8154816b145c05a40678c5e019a0dbc34d0d0106662c6847280b7066402d40cf807e033a03cc59900f22a42021c48509e6010c36841b3899218aa0d8c07f007e109a02cc10900b106b611881fe83530a6c0cf8298834707b40a6819f859e09da0cec5bf05c906461e383cf032616ba022c6490b62047c636891306f2155c022809b0b66164418e412789f2049a0c4c3df00d9006e19781930035061600b83d082ff005c30f4179802e186a0b9c98b0aba26220a1c231028505a63f986048037073c00d817e824f192c0934155865e19a20a4c3c10c09050e13281fe827f2ecc44f413b92ae15744ad41339276158449a411f89f618f208ac6110c1e254a06dc2df0b26036c44c40f5806a091a06dc15d042a04ca065c1f5048d03264a584b9126d024e4528092818b055402d40b98116)) (q (ReplayFast.packedGroup 6 0x85419780d10542132446581a9016a01fc091400f8566003c0c082bf0e15004e18b8012806312140cb4013800200140688595065e0a7c01980130c921a8c50e884305ae17fc28e8949006e132414384b10f26048414b4013899224cc006c41101da26cc14889b4800b0034002801305f606d4062860d031a001a009c00d000a004c08181b5042a0662009c0050cea095c0008033000a003418c86010d460a7c08382fd01e6040c07d80310c1a10442648035039a14fc31780f500c205d461c8012806300340028031042a06d407d8103000a0122009c6330026062a018c005001a00c4000404782d60742018c05b01a9004e01881cb04850036002800d0942086c106801305a2087417d860d008e1814279804f01420a74294404f89e6086c17d860d11b617ca023c013000a0034250820d05f6183404485e30051004e002800d0942083410d825505f606d413881df043a0a7c019860d031a181400d80890aea01741ab80550c66191c31c82ad054a0b1c25b81bd010500360328013000a00340238001010a033a023c1b5042a011a009c005001a06d43008215002605741318047000a00340da82fd0c060854306804f04920b7406686b9028e02743b5404782020424024400d82ee001433a8001001a00e4023893300da1322023c21d00660a7c01c800d134211a4002804701fe03c4036801b04e6007c24384691342011c1d084b102620922036c0ff01e202bc10e8005053e00cc25b8147006a14fc3178061003e006a023c1e1099210440868731058e0fec0de804704a1018607a8205048622d427c8185045618fa006c46900ca00e40028001053e11f401980f7021202bc0c881011026018400682c68073025c0004035876a125c5228a4103b6257c523402b8b0615f42de82ca800704a41d18002800b1834198832f000a085401582fb047600d40818107007202b412a806c80730504132835b06aa061c1ba8293053208dc16e804b0c5e188404e8866806b001419780350002165c3988c24806b00140dc8000805700ac197803509e600e40148443017100e60328035862600cc197803506620a7c30680050056085409b8107020609fc0ac80df00d6021c053806f0116181412782550c4208dc11c8038814f1e643dc846d0f45021e5138a470342260c52d406f80d601bc04384b7039e18ac2ad84eb01f9022e035806f010e073c2ad81f6810f075409c81c7010d01ae11e87b6807300e406582470c5e08bc0778379014e170c08f4035853e0cc4197803300d600d415f80c7056500d6002821500560cbc30680350c0a299423e88cb105600e201ac08b04ee00d40fe829b0c5e0a8a045c03903f2091a035c29f00560cc400280db042a0cbc01986030c020bf40828061100a078401c82bf018e270c4de89bf135226d44e0827d0ab60f945ad40398196091c31780f48057001410a802b05f6049401c402b80d6001419780d7011600ac02580b081af019403540c7857606f41c2406b800a1834189818d00d60c4c10a810301e602b404a8267018e07fa035c29f000a085436d83310b1a0a2c197803302b20604007806b057e229a058c21504b6229c0ae810a801f0adc15d81bf0709001619783310c1a001417d800f09e6121405880d901ce0b3425a822d099102c600282fb001e0cbc19884f304760a2c26482cc801f001417d832f0c1a003c0038099850223dc02fc8cb04e1003e059860d00660a7c198832f000a0bec18b828b031a1b6c04c8141020603cc0568095045209b4475837506b608dc11c81870306003c05881a4801f017c2dd800e816302ac14280d70b3a113c05881a10bb60d82058c1d501620b2204cc033053e0cc4197831705161b6c09382c9055a06f404181a1039e156c1614083833a020a002c32f0c1a08cc189810301e600142798485005202e43028095088500161208099065e0cc414f8033000a05664de877f135226cc4da865f137100160ac860d000a0cbc04c824106620a7c20881b705121f0a0acc23306620a7c079810304820264019832f034a074410181d502b2071c04a81c0840706840e78361051a0a9c0e382c3142e11b4519415983aa05643d0406d899201b20b5c16b038e299c1018a6c83a30e0415886ce834b0aac4e1416b8f7e07443dc4099846602642428244813308cc019821d01e6040c36d80af048a05ac35182550c5e0b040ba8621045e03bc1bc8099034a118a120c107046503b613d80ec84670004197821d04661a94398821d0d4617fc3528649065e252424d88ee84670a7c1988033065e0ab413d88250d9e316c536419d833a07520dbc93d148a21d434c897c820b090413b803504f206da07ac23305720412027c0f5009d0b1e163877e85931efc3cc87b90f4611b43db42c78eae1e643a286930f6503f62cf8aa90b9e31fc07e84010f8e285a11ec2c3047904e6037851102721afc144843f141d0b0e51d84bb14c507de09c87010b3e1afa09ccaa903ed037e341865b01be04e405280a7018500564e189bd002a26fa160cc1518f618fa15dc7b30e8a0a9c62d41c18eea1d5c3b6877f0d321ef20c0c2b7030206f40e042b78fda0dfc3f242b38fea25944da827d18c50abe3bf89b513660e344dc42ad855e214a13dc2b304bd0676285869d04f5049e093819d056e0ab415542b790da21d4236888284bf) (ReplayFast.packedGroup 6 0x260028096800f000403580010012001c01b8517002e00141008065004d001e0008609000a00dc1078007043e002405d809f0c0a038c1824009803e000401b8007001a18240028008804f017c46040098b12146401580430251001e000864b06de1cf431f8009000e177401981d900e10026000864b06de18fc39e8609003e0024026882280271074009402384ba0af200fc4f30c96008c0138a1300ce013c00f80230c96135c08a806301261872013c8f10259008e01a801f009e192c0028023004e053c320835d005204fc4494029802e0f44666890c804f192c27181d309ca122c223864107ee312c0ee4023890a00d42718027002e1a84072401f8c9600d4437802900d600dc30480050086111c1fb8577069e16242dc801f0046017439c40398a3219dc2848737101216b401c85190c921824456811f0ef60ad41bc83cd04da084a01fc609007d020e22b85db0db616741008082805b20cc318802c813303e400288ba812f010c1fa4091823a09a4181835906ee002a047c0870029023608a808b8c3602240ad81c280e3069c0384089827615841474087849a20f441f404782c6011c65080950b16079431b857e80df1d94002875b00de1e34184800080df021c2b1800101121ddc045806103d207ac0c787870b3a1e2c3a48513070e1dbc003806f0eb9022e0008087011616742cf82590f15022e3b280050eb61fc404380010c8e022c04687490e5a084407a408b81161d24046c0870002191c05f80890eee171411085da8117022c04487770b8a021c32380010ac61cb42cb8153059e23a4077408b810e000432380890eee181c16286730e91022623580878ac61e4400b8005035d01a628c8068810b0ed43d7400980122532041c751049e0a0a040c61102b60804017861a80ff191c220404b8fa2012c0be400b8036002a03cc005118d01c622680aa80df092c3a1406d843200da02cc61500b101ae304864b0641016602c85e680cb301c30d4061924a00141cf88c480bf183c0bc405d83e203a202dc1ef000a089a02cc2f9097e22f201ec03d044d01561f6802080a71aac0f9826d0041013e295800080970f8c1278582809300dc00040478a4a07ea022c1c50c3d010e43985e2807f038c0894037806e0014017812e807316b43a84037805e0f4201ac4f30e7900ce1b7864b0b121464399869b073500c62448148805f1b6c00b402d8a3e044428f8605032a111436440258b721d42011c19b0896160200ec195005e16e40f1401b8b7a16ec05540158c3e032430d40118b46005a006c4fd05950016051800d05f60014306802d0022005400d8215028602b200dc60d000a003417d802d0022005400d8231000d006e00680c505f6001406082350d21004636880110c1a003417d84850c0a13cc00280e702da01640d94015800a014400682fb0c1a004401c8098802300140a2800d81460004002800d0022180c07f819307be04d418a829f00660114080832f02a2129c36289a1076a18ec4bb822306be15b40cf4011800a03fc306802d0035003600a800d002224cc26484f3000a052c046808e802313cc00280c507be02e2006c00500a20a7c00a800500661834008800d03ae03140168189096e09d41488947130226d443c869914b1003614f800d002300540088000801b00cc002804500190056002860d002a1214189802d0fa602240214015800a0c4c18b8051053e00543068005005a00cc022800d044a02b430281ad08ea093c208849312fa24f460189b2802b0014306847d02550046002821d00e20584253400f852a1992002c0a3000a183411f800f05f60014306801101f6050400a8215020601e4040814d03da06d42db80f3059e012c132802301be02740298c32802b0014008800f000e0bec306858b031a328408180f3015a08a4136863702d10046008800f05f600143068015042a04f42cc80790476007401288cb021a02842948605090a06c2012c01d08fa045c30281e703be14a41308025013a023a00ec8d504d2077a00ac00f05f6183400a8155031a29942f180290501005614f80110066003c002801d0062235400a82ae80630bec30688cb021a00c402f401f890a181200ac01d053e00140078033002a0bec46a81df0b161b5c070817100ba0ecc663803f0c8a1b54212401d801e0bec306847d0c0a007406c80e7022e0a0200ec60d05f611f43028527041500561ae825f04dd00460078005043a07d42ca80370992043a007c049000a003c306801d002a08540d1859902fe004400f8485039202444ac4015801e03ec024804f00660014104801d053e010c0e0801500aa00d42fa804680ab00540e881c712a2299c53589b10879013e0198005001e007414f8049043a03ec2ca8411099202d429f83b5092e09d200ec005001e0824024829f0066183446a801d04a60cbc04b8035020603cc18980950c0a11d4157804783a201ac0238493092a0d8429681a1051a30141538503113a046c4a8404792fa24f408d8874806b011c01a401d842a00740f64049820e003a01bc21d01a1004e2f18424801f00140078001043a01c405e8012806b26f44df81bb1385004e2ca860103260f3429f400f8026055c002860d006a003c46a85d9090a1b44279816f03560294061400f8066004c0028599042a0cbc14f800e806b183400980050b32))) (q (q (ReplayFast.packedGroup 4 0x124621800b000a00f2001c0030002004e10f8036800700240af8163009e007c0068005012a0124100800300a616e400d807700261824046400380920034004816302ce007406e85a30c1210741a98002802b007c04c8061002a157c0088057010a27c200ec04f003e0024005800d000a016c1138035060200b408a80230c39004e2c58163008e09b41a980130041002e00682690b1a007414c857b05ba085c005401d80ea01ec005c09102c6057c0054009809e0024014802b003a18740278029004d00760068115003a1b42015c4f3001100a6004806d001a162428c803700560fcc06e84f302c90026004806d003e013c01480350c3a184403981328053013c013c6151081008e30a80268013185400f800d009e002401a8023022a1874013c0270f3e157c5304009805212dc00685190c12001400485a30db6008c3d282cb0ea216ec610803101b900a6006801f0c3e008c0694009801a02a42de80290066182428c8751023209ac004807d01c60152019c007000a00342de80290066185400f804f006a008c08a8089010e05cc30e808b09721da408d887a806b013c0224033815216344d7826308ba0aa4228868503da010436640298152026c00f8470804f185425c808e803f02cc0064017809e0d22006c03b000f00043258441000d) (ReplayFast.packedGroup 3 0x1844009861c800f002c0048005000e184430d861d0022003c1e480138102179a007c0070c22186c017820100220ed42c4861d0a32003c04088b700961f32007c00701020162005c009000a001c28c8805010220a2003c007121d002605b8078800700340018009000a02cc005804f0031002e30a80170726021a001c003000a14642c4803e801300043048517001a16e401281190d8a0ea4004826d0026084a004c00d00a2001c00740038006002400680491886002c3048519043e006c00e801f0742207400a401f801a168c005401d801a002402480031886002c3048519043e084a00dc20702f60b62005c0030012)) (q (ReplayFast.packedGroup 2 0xe2c037877d00c2001441482c5065222f2005c005073e228a004c00300fe0002003c46b0007000c00680088007000401c800700120184005891d0006003c41b868f01061f740758916801f01b4004400b800e00240308005001600dc10c800f061220a2007c009000a020445e8083116d002e004800500d2) (ReplayFast.packedGroup 1 0x88fd0005000600180050002222c48c866f096e2a22000c0070012002c1cf80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26192 : (runProg 6 (evenMask 217) (s26192,get4 s26192 0) p26192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h74 h84 h91 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4999 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5698 u36 36) u100 100),Z864,Z864⟩,Z1925,(R u121 Z2962 121)⟩,⟨⟨Z293,(R Z5296 u112 112),Z293,Z293⟩,⟨Z1088,Z6210,Z1088,Z1088⟩,(R u121 Z2117 121),Z3427⟩,⟨⟨(R u74 Z482 74),Z5410,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1279 121),Z7242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2463,(R Z4330 u91 91)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5564,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7606,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2769 u125 125),(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z908,Z5744,Z908,Z908⟩,(R Z1972 u110 110),Z3116⟩,⟨⟨(R u71 Z328 71),Z5336,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z6754 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2219 107),Z3503⟩,⟨⟨(R u107 Z532 107),(R (R (R Z5449 u36 36) u91 91) u100 100),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1360,Z7337,Z1360,Z1360⟩,(R u121 Z2547 121),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),(R (R Z5596 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z7673,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2828,Z4865⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5217 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5781,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2013 71),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z344 7),(R (R Z5358 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,Z6871,Z1184,Z1184⟩,(R u107 Z2271 107),Z3610⟩,⟨⟨(R u74 Z584 74),(R Z5482 u91 91),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1461,Z7428,Z1461,Z1461⟩,(R Z2612 u116 116),Z4722⟩,⟨⟨Z774,Z5648,Z774,Z774⟩,⟨(R Z1734 u36 36),(R Z7736 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u127 Z2869 127),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5254 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1051,(R Z5840 u112 112),Z1051,Z1051⟩,(R Z2055 u36 36),Z3352⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5391,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1222,(R Z6996 u28 28),Z1222,Z1222⟩,(R (R Z2342 u110 110) u125 125),Z3866⟩,⟨⟨Z629,(R Z5506 u91 91),Z629,Z629⟩,⟨Z1558,(R Z7484 u116 116),Z1558,Z1558⟩,Z2677,Z4795⟩,⟨⟨(R Z807 u112 112),(R (R Z5670 u36 36) u100 100),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1814 u100 100),(R Z7792 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2926 u116 116),(R (R Z4959 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5015,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R (R Z5703 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z298 u69 69),(R Z5314 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6426,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2125 107) 121),Z3445⟩,⟨⟨(R u74 Z486 74),(R Z5418 u91 91),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),Z7266,(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u74 Z689 74),Z5574,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1638,Z7619,Z1638,Z1638⟩,(R u126 Z2803 126),(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5196 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5766,Z917,Z917⟩,Z1977,(R (R Z3121 u116 116) u123 123)⟩,⟨⟨(R u71 Z332 71),Z5344,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z6787,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2226 107),Z3519⟩,⟨⟨Z553,(R Z5454 u91 91),Z553,Z553⟩,⟨(R (R Z1366 u28 28) u155 155),Z7371,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2556,(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u71 Z742 71),Z5606,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z7677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2851 u63 63),Z4880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5223 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5817 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2021 71),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z364 71),Z5365,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z6911,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2294 u100 100) u112 112),Z3645⟩,⟨⟨(R u74 Z588 74),(R (R Z5488 u91 91) u112 112),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7455,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2623,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨Z778,(R (R (R Z5656 u36 36) u100 100) u112 112),Z778,Z778⟩,⟨Z1755,(R Z7754 u28 28),Z1755,Z1755⟩,Z2885,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5261 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z5847 u112 112),Z1058,Z1058⟩,(R (R Z2077 u100 100) u112 112),Z3372⟩,⟨⟨(R u65 Z427 65),Z5395,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z7022,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2347 u125 125),Z4010⟩,⟨⟨Z638,(R (R Z5522 u36 36) u100 100),Z638,Z638⟩,⟨(R Z1577 u63 63),Z7516,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4803 u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z5683 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z7810 u116 116),Z1899,Z1899⟩,(R Z2930 u116 116),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5730,Z897,Z897⟩,Z1951,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z5320 u91 91) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z6578,Z1121,Z1121⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3470⟩,⟨⟨(R u74 Z490 74),(R Z5433 u91 91),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z7280,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2512 57),(R (R Z4473 u36 36) u100 100)⟩,⟨⟨(R u7 Z710 7),(R (R Z5587 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z7628 u116 116),Z1649,Z1649⟩,(R u126 Z2812 126),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5204,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5771 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1993 7),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z336 7),Z5348,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z6833,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u107 Z2239 107) u123 123),Z3545⟩,⟨⟨(R u74 Z574 74),(R Z5465 u91 91),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1435 84),Z7384,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4574⟩,⟨⟨(R u71 Z749 71),Z5614,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z7710 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z2856 127),(R Z4886 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5243,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z5823,Z1025,Z1025⟩,Z2032,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z368 71),Z5371,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z6957 u116 116),Z1210,Z1210⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3696⟩,⟨⟨Z609,(R (R Z5492 u91 91) u112 112),Z609,Z609⟩,⟨Z1487,Z7468,Z1487,Z1487⟩,(R (R Z2660 u116 116) u123 123),(R Z4777 u112 112)⟩,⟨⟨Z783,(R (R Z5660 u36 36) u100 100),Z783,Z783⟩,⟨(R Z1759 u100 100),(R Z7758 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4942⟩⟩,⟨⟨⟨Z269,(R Z5270 u112 112),Z269,Z269⟩,⟨(R Z1072 u69 69),Z5855,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2081 u100 100) u112 112),Z3380⟩,⟨⟨(R u74 Z469 74),(R Z5400 u112 112),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1235,(R Z7032 u116 116),Z1235,Z1235⟩,(R u107 Z2438 107),(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R Z647 u69 69),(R (R Z5527 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 Z1588 127),Z7552,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2748,(R Z4819 u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5688 u36 36) u100 100) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,Z7820,Z1911,Z1911⟩,(R u57 Z2945 57),(R Z4984 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5043,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z5738,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1963,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z320 71),(R Z5324 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R Z6666 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u74 Z2166 74),Z3491⟩,⟨⟨Z514,(R (R (R Z5444 u36 36) u91 91) u100 100),Z514,Z514⟩,⟨(R Z1336 u94 94),Z7301,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2538 121),(R (R (R Z4486 u36 36) u100 100) u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R Z5592 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u94 94),Z7654,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 Z2818 126),Z4857⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5212 u91 91),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1004 84),Z5776,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z1998 u167 167),(R u127 Z3247 127)⟩,⟨⟨(R u7 Z340 7),(R (R Z5353 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z6857,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2254,Z3550⟩,⟨⟨Z578,(R Z5469 u91 91),Z578,Z578⟩,⟨Z1439,(R Z7390 u116 116),Z1439,Z1439⟩,(R Z2607 u116 116),(R Z4622 u112 112)⟩,⟨⟨Z768,(R Z5636 u112 112),Z768,Z768⟩,⟨Z1729,(R Z7721 u116 116),Z1729,Z1729⟩,(R u127 Z2862 127),Z4896⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5250 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1044,Z5833,Z1044,Z1044⟩,Z2046,Z3321⟩,⟨⟨Z387,Z5378,Z387,Z387⟩,⟨Z1217,Z6986,Z1217,Z1217⟩,Z2332,Z3823⟩,⟨⟨Z621,(R Z5497 u91 91),Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z7476,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2665 u123 123),(R Z4784 u91 91)⟩,⟨⟨Z798,(R (R Z5666 u36 36) u100 100),Z798,Z798⟩,⟨(R Z1764 u100 100),Z7782,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2913,Z4949⟩⟩,⟨⟨⟨Z289,Z5290,Z289,Z289⟩,⟨Z1076,Z5866,Z1076,Z1076⟩,(R u57 Z2100 57),Z3386⟩,⟨⟨(R u74 Z477 74),Z5405,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u57 Z1250 57),Z7196,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u127 (R u107 Z2444 107) 127),Z4298⟩,⟨⟨Z654,Z5540,Z654,Z654⟩,⟨(R Z1600 u91 91),Z7572,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2758,Z4828⟩,⟨⟨(R u65 Z853 65),(R (R Z5693 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u69 69),(R Z7835 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2951 121),(R (R Z4992 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5000 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,(R (R Z5699 u36 36) u100 100),Z871,Z871⟩,Z1928,(R u121 Z2963 121)⟩,⟨⟨(R Z294 u69 69),Z5301,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6270,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2119 121),Z3428⟩,⟨⟨(R u74 Z483 74),Z5412,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1280 121),(R Z7251 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2472,(R Z4331 u91 91)⟩,⟨⟨(R u74 Z679 74),(R Z5568 u112 112),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7610 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2770 u125 125),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,Z5052,Z35,Z35⟩,⟨Z909,Z5745,Z909,Z909⟩,(R Z1974 u110 110),(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u71 Z329 71),(R (R Z5340 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z6758,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2220 107),Z3505⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5450 u36 36) u91 91) u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1362 u28 28) u155 155),Z7347,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R u121 Z2548 121),(R (R Z4498 u36 36) u100 100)⟩,⟨⟨(R u71 Z736 71),Z5598,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z7674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2831,Z4866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5218 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),Z5783,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2016 71),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z361 71),(R (R Z5359 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z6872 u116 116),Z1196,Z1196⟩,(R u107 Z2272 107),Z3611⟩,⟨⟨(R u74 Z585 74),(R Z5484 u91 91),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1464,Z7438,Z1464,Z1464⟩,Z2613,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z775,Z5650,Z775,Z775⟩,⟨Z1743,(R Z7742 u28 28),Z1743,Z1743⟩,Z2874,Z4926⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5255 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5841 u112 112),Z1053,Z1053⟩,(R Z2056 u36 36),Z3353⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5392,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1223,Z7003,Z1223,Z1223⟩,(R (R Z2344 u110 110) u125 125),Z3868⟩,⟨⟨Z631,(R (R Z5509 u36 36) u100 100),Z631,Z631⟩,⟨Z1559,Z7495,Z1559,Z1559⟩,Z2719,Z4797⟩,⟨⟨(R Z808 u112 112),(R (R (R Z5680 u36 36) u100 100) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1871,(R Z7801 u116 116),Z1871,Z1871⟩,(R Z2927 u116 116),(R Z4962 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5705 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5315 u36 36) u91 91) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z6470,Z1108,Z1108⟩,(R u121 Z2126 121),Z3446⟩,⟨⟨(R u74 Z487 74),(R (R (R Z5419 u36 36) u91 91) u100 100),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7272,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4430⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5578,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1639,Z7620,Z1639,Z1639⟩,(R u126 Z2806 126),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5197,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5768 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1984 7),(R Z3123 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5345 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),Z6800,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2233 107),Z3521⟩,⟨⟨Z555,(R Z5456 u91 91),Z555,Z555⟩,⟨(R u84 Z1431 84),(R Z7375 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2560,(R (R Z4507 u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),Z5611,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z7683 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2852,Z4881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5233,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5819 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2022 71),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z365 71),(R Z5366 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z6926,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,Z3649⟩,⟨⟨Z589,(R (R Z5489 u91 91) u112 112),Z589,Z589⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7462,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2632,Z4773⟩,⟨⟨Z779,(R (R Z5657 u36 36) u100 100),Z779,Z779⟩,⟨Z1756,(R Z7755 u28 28),Z1756,Z1756⟩,Z2888,(R Z4937 u91 91)⟩⟩,⟨⟨⟨Z247,Z5264,Z247,Z247⟩,⟨Z1062,(R Z5848 u112 112),Z1062,Z1062⟩,(R (R Z2078 u100 100) u112 112),Z3373⟩,⟨⟨(R u65 Z430 65),(R Z5397 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z7023,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2401,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z641,(R (R Z5524 u36 36) u100 100),Z641,Z641⟩,⟨(R Z1578 u63 63),(R Z7520 u116 116),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4807 u91 91)⟩,⟨⟨(R u1 Z817 1),(R (R Z5684 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z7815 u116 116),Z1902,Z1902⟩,(R u57 Z2939 57),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5038 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R Z5732 u112 112),Z899,Z899⟩,Z1953,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),(R Z5321 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z6622 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z3471⟩,⟨⟨(R u74 Z491 74),(R (R Z5436 u91 91) u112 112),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1317 74),(R Z7281 u116 116),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u57 Z2518 57),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z5588 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z7637,Z1650,Z1650⟩,(R u126 Z2813 126),Z4849⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5206,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z969 u91 91),(R Z5772 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u7 Z1995 7),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z337 7),Z5349,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z6842 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 Z2240 107) u123 123),Z3546⟩,⟨⟨(R u74 Z575 74),(R (R Z5466 u91 91) u112 112),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1436,Z7385,Z1436,Z1436⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4581⟩,⟨⟨(R u71 Z751 71),Z5615,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z7712,Z1706,Z1706⟩,Z2858,(R Z4887 u112 112)⟩⟩,⟨⟨⟨Z141,Z5245,Z141,Z141⟩,⟨Z1032,Z5825,Z1032,Z1032⟩,Z2033,Z3317⟩,⟨⟨(R u71 Z369 71),(R Z5375 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z6965,Z1212,Z1212⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3754⟩,⟨⟨Z615,(R Z5494 u91 91),Z615,Z615⟩,⟨Z1490,Z7470,Z1490,Z1490⟩,(R (R Z2661 u116 116) u123 123),Z4779⟩,⟨⟨Z785,(R (R Z5661 u36 36) u100 100),Z785,Z785⟩,⟨(R Z1760 u100 100),Z7770,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4946⟩⟩,⟨⟨⟨Z271,Z5273,Z271,Z271⟩,⟨(R Z1073 u69 69),Z5858,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R Z2082 u100 100) u112 112),Z3382⟩,⟨⟨(R u74 Z472 74),(R Z5401 u112 112),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1239 57),Z7182,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u127 (R u107 Z2439 107) 127),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R Z649 u69 69),(R (R Z5528 u36 36) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u127 Z1589 127),Z7553,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2749,Z4822⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5689 u36 36) u100 100) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z7822,Z1914,Z1914⟩,(R u57 Z2946 57),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5044,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5739,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1966,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z321 71),(R (R Z5328 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R Z6682 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u74 Z2177 74),Z3498⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5446 u36 36) u91 91) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1353,Z7314,Z1353,Z1353⟩,(R u121 Z2541 121),(R (R Z4489 u36 36) u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z5593 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u94 94),Z7661,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2821,Z4860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5214 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5777,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2007 71),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z341 7),(R (R Z5355 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z6863,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2255,Z3606⟩,⟨⟨Z580,(R Z5470 u91 91),Z580,Z580⟩,⟨(R u84 Z1440 84),Z7405,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2608 u116 116),Z4642⟩,⟨⟨Z769,Z5639,Z769,Z769⟩,⟨Z1730,Z7722,Z1730,Z1730⟩,(R u127 Z2865 127),Z4898⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5251 u36 36) u100 100) u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1046,Z5835,Z1046,Z1046⟩,(R Z2052 u36 36),Z3322⟩,⟨⟨(R u1 Z398 1),Z5379,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z6990 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2334,Z3824⟩,⟨⟨Z623,(R Z5500 u91 91),Z623,Z623⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7477 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2667,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨Z801,(R (R Z5667 u36 36) u100 100),Z801,Z801⟩,⟨(R (R Z1787 u36 36) u43 43),Z7783,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2914,Z4950⟩⟩,⟨⟨⟨Z290,(R Z5292 u112 112),Z290,Z290⟩,⟨Z1077,Z5869,Z1077,Z1077⟩,(R u57 Z2102 57),Z3388⟩,⟨⟨(R u74 Z478 74),Z5406,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1268 121),Z7209,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u127 (R u107 Z2446 107) 127),Z4302⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5547,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1606,Z7582,Z1606,Z1606⟩,Z2761,(R Z4831 u112 112)⟩,⟨⟨(R u65 Z854 65),(R (R Z5694 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u69 69),Z7837,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2952 121),(R (R (R Z4995 u36 36) u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5008,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z5700 u36 36) u100 100),Z882,Z882⟩,Z1931,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R Z295 u69 69),Z5308,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6286 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2121 107) 121),Z3441⟩,⟨⟨(R u74 Z484 74),Z5413,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1282 u91 91),(R Z7253 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4338 u91 91)⟩,⟨⟨Z680,(R Z5570 u112 112),Z680,Z680⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7612,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2771 u125 125),(R (R Z4841 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5748,Z910,Z910⟩,(R Z1975 u110 110),(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u71 Z330 71),Z5341,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z6773,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2222 107),Z3506⟩,⟨⟨Z546,(R (R (R Z5451 u36 36) u91 91) u100 100),Z546,Z546⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7356 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u121 Z2550 121),(R (R Z4502 u36 36) u100 100)⟩,⟨⟨(R u71 Z739 71),Z5602,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z7675,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2848,(R Z4876 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5219 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5784,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2018 71),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5360 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,Z6873,Z1197,Z1197⟩,(R u107 Z2278 107),Z3613⟩,⟨⟨(R u74 Z586 74),(R Z5485 u91 91),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7447 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2618,Z4749⟩,⟨⟨Z776,(R (R Z5653 u36 36) u100 100),Z776,Z776⟩,⟨Z1744,(R Z7743 u28 28),Z1744,Z1744⟩,Z2878,Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5256 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5843 u112 112),Z1054,Z1054⟩,Z2059,Z3355⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5393,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1224,Z7010,Z1224,Z1224⟩,(R (R Z2345 u110 110) u125 125),Z3982⟩,⟨⟨Z632,Z5519,Z632,Z632⟩,⟨Z1565,Z7506,Z1565,Z1565⟩,Z2731,(R (R (R Z4801 u36 36) u91 91) u100 100)⟩,⟨⟨(R Z809 u112 112),(R (R Z5681 u36 36) u100 100),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1879,Z7803,Z1879,Z1879⟩,Z2928,(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5017,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z5713,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z305 7),(R Z5316 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z6510,Z1114,Z1114⟩,(R u121 Z2128 121),Z3447⟩,⟨⟨(R u74 Z488 74),(R Z5425 u91 91),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z7278,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,Z2507,Z4446⟩,⟨⟨Z705,Z5582,Z705,Z705⟩,⟨Z1640,(R Z7621 u116 116),Z1640,Z1640⟩,(R u126 Z2807 126),(R (R Z4845 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5200,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5769 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1986 7),(R u126 Z3200 126)⟩,⟨⟨Z334,Z5346,Z334,Z334⟩,⟨(R u71 Z1161 71),Z6812,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u107 Z2236 107) u123 123),Z3522⟩,⟨⟨Z564,(R (R Z5457 u91 91) u112 112),Z564,Z564⟩,⟨Z1433,Z7377,Z1433,Z1433⟩,Z2576,Z4545⟩,⟨⟨(R u71 Z746 71),Z5612,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z7691 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 Z2853 127),(R Z4883 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5235 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5820 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2023 71),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z366 71),Z5367,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z6940,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2310,Z3689⟩,⟨⟨Z597,(R (R Z5490 u91 91) u112 112),Z597,Z597⟩,⟨Z1484,Z7464,Z1484,Z1484⟩,Z2651,Z4774⟩,⟨⟨Z780,(R (R Z5658 u36 36) u100 100),Z780,Z780⟩,⟨Z1757,(R Z7756 u28 28),Z1757,Z1757⟩,Z2897,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z5266,Z267,Z267⟩,⟨Z1067,(R Z5850 u112 112),Z1067,Z1067⟩,(R Z2079 u100 100),Z3375⟩,⟨⟨(R u65 Z431 65),(R Z5398 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z7024,Z1228,Z1228⟩,Z2403,Z4098⟩,⟨⟨Z644,(R (R (R Z5525 u36 36) u100 100) u112 112),Z644,Z644⟩,⟨(R Z1579 u63 63),(R Z7525 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4811 u91 91)⟩,⟨⟨(R u1 Z823 1),(R (R Z5685 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1903,(R Z7817 u116 116),Z1903,Z1903⟩,(R u57 Z2940 57),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5040 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z5734 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1954,Z3071⟩,⟨⟨(R u7 Z317 7),(R Z5322 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z6654,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z3472⟩,⟨⟨(R u74 Z492 74),(R Z5437 u91 91),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1322 74),Z7282,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u57 Z2524 57),(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5590 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,(R Z7641 u116 116),Z1652,Z1652⟩,(R u126 Z2815 126),(R Z4852 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5209 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z5774,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1996 7),(R u127 Z3245 127)⟩,⟨⟨(R u7 Z338 7),Z5350,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z6844 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u107 Z2241 107) u123 123),Z3547⟩,⟨⟨(R u74 Z576 74),(R Z5467 u91 91),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u84 Z1437 84),(R Z7386 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2596,Z4582⟩,⟨⟨Z754,Z5630,Z754,Z754⟩,⟨Z1712,Z7719,Z1712,Z1712⟩,(R u127 Z2859 127),Z4890⟩⟩,⟨⟨⟨Z152,(R (R Z5247 u36 36) u100 100),Z152,Z152⟩,⟨Z1038,Z5826,Z1038,Z1038⟩,Z2038,Z3318⟩,⟨⟨(R u71 Z370 71),Z5376,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),Z6976,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3756⟩,⟨⟨Z618,(R Z5495 u91 91),Z618,Z618⟩,⟨(R (R Z1495 u94 94) u125 125),Z7474,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2663 u116 116) u123 123),Z4780⟩,⟨⟨Z787,(R (R Z5664 u36 36) u100 100),Z787,Z787⟩,⟨(R Z1761 u100 100),(R Z7774 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4947⟩⟩,⟨⟨⟨Z287,Z5275,Z287,Z287⟩,⟨(R Z1074 u69 69),Z5860,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2083,Z3384⟩,⟨⟨(R u74 Z473 74),Z5403,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u57 Z1242 57),Z7188,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2440 107),Z4282⟩,⟨⟨(R Z651 u69 69),(R (R Z5529 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u127 Z1594 127),Z7554,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2752,Z4824⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5690 u36 36) u100 100) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),Z7833,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2947 57),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5045,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z5740,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1969,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z322 71),(R Z5333 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z6702 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u110 110),Z3500⟩,⟨⟨(R Z519 u43 43),(R (R (R (R Z5447 u36 36) u91 91) u100 100) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1355,Z7326,Z1355,Z1355⟩,(R u121 Z2542 121),(R (R Z4490 u36 36) u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5594 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),(R Z7665 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2825,Z4862⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5215 u91 91) u112 112),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1008 84),Z5779,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2010 71),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5356 u36 36) u100 100) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z6869,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2258,Z3608⟩,⟨⟨Z582,(R Z5471 u91 91),Z582,Z582⟩,⟨(R Z1443 u91 91),Z7417,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R Z2610 u116 116),(R Z4650 u112 112)⟩,⟨⟨Z770,Z5641,Z770,Z770⟩,⟨Z1731,(R Z7728 u116 116),Z1731,Z1731⟩,(R u127 Z2866 127),Z4899⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5252 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1047,(R Z5838 u112 112),Z1047,Z1047⟩,(R Z2053 u36 36),Z3326⟩,⟨⟨(R u1 Z405 1),Z5380,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),(R Z6993 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2336,Z3825⟩,⟨⟨Z625,(R Z5503 u91 91),Z625,Z625⟩,⟨Z1553,Z7478,Z1553,Z1553⟩,Z2668,Z4788⟩,⟨⟨Z805,(R (R Z5668 u36 36) u100 100),Z805,Z805⟩,⟨(R Z1788 u36 36),Z7784,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2924,(R (R (R Z4954 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨Z291,(R Z5294 u112 112),Z291,Z291⟩,⟨Z1079,Z6006,Z1079,Z1079⟩,(R u121 (R u107 Z2112 107) 121),Z3422⟩,⟨⟨(R u74 Z479 74),Z5408,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u121 Z1270 121),Z7221,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2459,(R (R (R Z4322 u36 36) u91 91) u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5549,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R Z7591 u28 28),Z1614,Z1614⟩,(R Z2766 u125 125),Z4834⟩,⟨⟨(R u65 Z856 65),(R (R Z5695 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u69 69),(R Z7838 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2953 121),(R (R Z4996 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5010,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R (R Z5702 u36 36) u100 100),Z883,Z883⟩,Z1937,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z296 u69 69),Z5310,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6326,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2123 107) 121),Z3443⟩,⟨⟨(R u74 Z485 74),Z5415,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1288,Z7259,Z1288,Z1288⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u74 Z683 74),Z5572,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1637,Z7618,Z1637,Z1637⟩,(R u126 Z2800 126),(R (R (R Z4842 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5193 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,Z5750,Z915,Z915⟩,(R Z1976 u110 110),(R Z3120 u123 123)⟩,⟨⟨(R u71 Z331 71),Z5342,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z6783 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2224 107),Z3517⟩,⟨⟨Z551,(R (R (R Z5452 u36 36) u91 91) u100 100),Z551,Z551⟩,⟨(R (R Z1364 u28 28) u155 155),Z7364,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u121 Z2551 121),(R (R Z4505 u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),Z5604,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z7676 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2849 u63 63),Z4877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5786,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2019 71),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z5361 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,Z6902,Z1202,Z1202⟩,Z2284,Z3632⟩,⟨⟨(R u74 Z587 74),(R Z5486 u91 91),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7449 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2620,(R Z4769 u91 91)⟩,⟨⟨Z777,(R (R Z5655 u36 36) u100 100),Z777,Z777⟩,⟨Z1746,(R Z7748 u28 28),Z1746,Z1746⟩,Z2884,Z4933⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5258,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z5845 u112 112),Z1056,Z1056⟩,Z2072,Z3357⟩,⟨⟨(R u65 Z424 65),Z5394,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z7016,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z635,(R (R Z5521 u36 36) u100 100),Z635,Z635⟩,⟨Z1574,(R Z7510 u116 116),Z1574,Z1574⟩,Z2735,(R Z4802 u91 91)⟩,⟨⟨(R Z810 u112 112),(R (R Z5682 u36 36) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1885,(R Z7806 u116 116),Z1885,Z1885⟩,(R Z2929 u116 116),(R Z4972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5715,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u57 Z3020 57)⟩,⟨⟨(R u7 Z306 7),(R Z5319 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1118,(R Z6546 u28 28),Z1118,Z1118⟩,Z2136,Z3469⟩,⟨⟨(R u74 Z489 74),(R (R (R Z5431 u36 36) u91 91) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z7279,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,(R u57 Z2509 57),Z4454⟩,⟨⟨(R u7 Z707 7),Z5584,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z7622,Z1641,Z1641⟩,(R u126 Z2809 126),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5201 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z5770 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u7 Z1987 7),(R u126 Z3201 126)⟩,⟨⟨(R u7 Z335 7),Z5347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z6823,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u107 Z2238 107) u123 123),Z3524⟩,⟨⟨(R u74 Z573 74),(R Z5460 u91 91),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1434 84),Z7383,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4562 u112 112)⟩,⟨⟨(R u71 Z748 71),Z5613,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z7699,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2854,(R Z4885 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5241,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5821 u112 112),Z1023,Z1023⟩,Z2030,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z367 71),Z5369,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),Z6953,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2313,Z3691⟩,⟨⟨Z599,(R (R Z5491 u91 91) u112 112),Z599,Z599⟩,⟨Z1485,(R Z7466 u116 116),Z1485,Z1485⟩,Z2655,Z4776⟩,⟨⟨Z782,(R (R Z5659 u36 36) u100 100),Z782,Z782⟩,⟨Z1758,(R (R Z7757 u28 28) u116 116),Z1758,Z1758⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4941⟩⟩,⟨⟨⟨Z268,Z5269,Z268,Z268⟩,⟨(R Z1070 u69 69),Z5853,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2080 u112 112),Z3378⟩,⟨⟨(R u74 Z467 74),(R Z5399 u112 112),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1232,(R Z7025 u116 116),Z1232,Z1232⟩,(R (R Z2426 u43 43) u63 63),Z4106⟩,⟨⟨(R Z646 u69 69),(R (R Z5526 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 Z1583 127),Z7533,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4814 u36 36) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5687 u36 36) u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,Z7818,Z1905,Z1905⟩,(R u57 Z2941 57),(R (R Z4979 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z5736 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1957,Z3079⟩,⟨⟨(R u71 Z319 71),(R Z5323 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z6662,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z3489⟩,⟨⟨Z493,(R (R (R Z5443 u36 36) u91 91) u100 100),Z493,Z493⟩,⟨(R u74 Z1328 74),(R Z7288 u116 116),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u121 Z2535 121),(R (R Z4482 u36 36) u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5591 u36 36) u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u94 94),(R Z7646 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u126 Z2816 126),Z4853⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5210 u36 36) u91 91) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5775,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1997 7),(R u127 Z3246 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5352 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z6850,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2242,Z3548⟩,⟨⟨Z577,(R Z5468 u91 91),Z577,Z577⟩,⟨(R u84 Z1438 84),Z7387,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2605,Z4583⟩,⟨⟨Z758,(R Z5632 u112 112),Z758,Z758⟩,⟨Z1718,Z7720,Z1718,Z1718⟩,(R u127 Z2860 127),Z4892⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5248 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1041,Z5830,Z1041,Z1041⟩,Z2044,Z3319⟩,⟨⟨Z386,Z5377,Z386,Z386⟩,⟨(R u84 Z1215 84),(R Z6980 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3821⟩,⟨⟨Z620,(R Z5496 u91 91),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z7475,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2664 u116 116) u123 123),Z4782⟩,⟨⟨Z796,(R (R (R Z5665 u36 36) u100 100) u112 112),Z796,Z796⟩,⟨(R Z1762 u100 100),Z7776,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2908,Z4948⟩⟩,⟨⟨⟨Z288,(R Z5285 u112 112),Z288,Z288⟩,⟨(R Z1075 u69 69),Z5864,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2089 57),Z3385⟩,⟨⟨(R u74 Z476 74),Z5404,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1248 57),(R Z7192 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u127 Z2441 127),(R Z4286 u112 112)⟩,⟨⟨Z652,(R (R Z5530 u36 36) u100 100),Z652,Z652⟩,⟨(R u127 Z1595 127),(R Z7555 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2757,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5691 u36 36) u100 100) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u69 69),Z7834,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4991 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5047,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5741,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1971 u110 110),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z327 71),Z5334,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z6725,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2216 107),Z3501⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5448 u36 36) u91 91) u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R Z7333 u28 28),Z1358,Z1358⟩,(R u121 Z2544 121),(R (R Z4491 u36 36) u100 100)⟩,⟨⟨(R u7 Z725 7),(R (R Z5595 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z7667,Z1659,Z1659⟩,Z2826,Z4864⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5216 u91 91),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1010 84),Z5780,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2012 71),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5357 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z6870,Z1182,Z1182⟩,Z2261,Z3609⟩,⟨⟨(R u74 Z583 74),(R (R Z5481 u91 91) u112 112),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1447,Z7419,Z1447,Z1447⟩,Z2611,(R Z4658 u112 112)⟩,⟨⟨Z771,Z5645,Z771,Z771⟩,⟨Z1732,(R Z7735 u28 28),Z1732,Z1732⟩,(R u127 Z2868 127),Z4901⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5253 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1049,(R Z5839 u112 112),Z1049,Z1049⟩,Z2054,Z3351⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5390 u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1221 84),(R Z6995 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2339,Z3854⟩,⟨⟨Z628,(R Z5504 u91 91),Z628,Z628⟩,⟨Z1554,Z7479,Z1554,Z1554⟩,Z2671,Z4793⟩,⟨⟨(R Z806 u112 112),(R (R Z5669 u36 36) u100 100),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u107 Z1805 107),(R Z7785 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2925 u116 116),(R Z4955 u91 91)⟩⟩,⟨⟨⟨Z292,(R Z5295 u112 112),Z292,Z292⟩,⟨Z1082,(R Z6094 u116 116),Z1082,Z1082⟩,(R u121 Z2115 121),Z3425⟩,⟨⟨(R u74 Z480 74),Z5409,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1271 121),Z7232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2461,(R Z4329 u91 91)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5562,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7599,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2767 u125 125),Z4836⟩,⟨⟨Z859,(R (R Z5696 u36 36) u100 100),Z859,Z859⟩,⟨Z1924,Z7841,Z1924,Z1924⟩,(R u121 Z2961 121),(R (R Z4997 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26192 ok26192)
