import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 57349) (lf 57349)) (node (lf 6375596059) (lf 9150566944242804670516) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 134700107366420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332622835744) (lf 7231862344203410636812) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 221195) (lf 1117002666804314119) (lf 221195) (lf 221195)) (node (lf 55528894275619) (lf 8486421113790339317824) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1130507971080994852) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 8855392002071987912728) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 9150621000632472748108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970472097464460) (lf 16443179096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 891806191687614506) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 8412526040109193527340) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 1103478674856214536) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005335) (lf 5903633718300100444168) (lf 14967005335) (lf 14967005335)) (lf 3178765))) (node (node (node (lf 1204359) (lf 774702707851493400) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 1008911876090232890) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1130514567211335702) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 828747003763834900) (lf 15369789603) (lf 15369789603))) (node (node (lf 774704907479523460) (lf 1080989263955099748) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 99517413499013) (lf 1026926275271098432) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 134703328296998) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 8781442900588476366880) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190542357) (lf 1116976278525526040) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 8855473099850629562452) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1130512371275055172) (lf 16040714443) (lf 16040714443)) (node (lf 17181909236) (lf 108863999901766) (lf 17181909236) (lf 17181909236))) (node (node (lf 720660063086346376) (lf 9150485875051465343020) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 134699302060040) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769369) (lf 1071957875511640072) (lf 66526963769369) (lf 66526963769369)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 954848891969896476) (lf 4630814725) (lf 4630814725)) (node (lf 88521223381137) (lf 1117004865827602490) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111478853827) (lf 1130512368456482842) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 999900282278887444) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1187975) (lf 9150359763266782461976) (lf 1187975) (lf 1187975)) (node (lf 12349472904) (lf 8486457146985404858440) (lf 12349472904) (lf 12349472904)) (node (lf 58829174317131) (lf 1130507971483648042) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 891800694129475616) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 8412580074508629049372) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 9150666044325327929434) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 1130525565549002822) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986864223) (lf 891820485338775620) (lf 7986864223) (lf 7986864223))) (node (node (lf 120407060603027) (lf 9150611975841031946284) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 1130500272888872972) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029609626) (lf 666609713215078412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863))) (node (node (node (lf 1237127) (lf 126450682773515) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 1080989262411497530) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1103489671583268896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15973802182) (lf 7453205264187376533526) (lf 15973802182) (lf 15973802182))) (node (node (lf 2214731785) (lf 9150449835259330035736) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 8855473093253559795784) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459299010) (lf 134701986218032) (lf 119860459299010) (lf 119860459299010)) (node (lf 140753663525040) (lf 108863999754278) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1252017190627065862) (lf 8486484144393913319452) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466419) (lf 1117019159479009382) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 16442523736) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 130849266532440) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 8265042163909842763828) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935485086) (lf 1130491477332590612) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338079) (lf 675616916899020812) (lf 6510338079) (lf 6510338079)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 9150593965840568942644) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 1130488178931875862) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123709958095008) (lf 909828289194442764) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 42334217805837) (lf 1008922871206674439) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348923200854310916) (lf 8486457142587358347328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 134701180977188) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830449360938) (lf 909828290133966874) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8855419056655101018196) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 134706147819630) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 96762929479728) (lf 2007269) (lf 2007269))) (node (node (lf 396334361072549908) (lf 900814488306401324) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 9002839869819446395028) (lf 1103486371437723656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14899888278) (lf 675614716802023432) (lf 14899888278) (lf 14899888278)) (lf 3293453))) (node (node (node (lf 1597587) (lf 954846689523597319) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 1116998268757737530) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 1130525562327777302) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 720657310145576980) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 131948912394247) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144907794593103878) (lf 8855473088855513284672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 138002265882662) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960527) (lf 101165807894560) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801187861) (lf 9150359765465805717532) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 9150666041026793046100) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770998051014) (lf 134703328460868) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140754200461496) (lf 111063023157322) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635262088) (lf 8265096202707324796972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 1103463281961631756) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 882780300735184904) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 13221568645) (lf 1116987273641295879) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938193) (lf 1080980466318344250) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 1130525562596212762) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 882786896731209748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 8486313005409049673752) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 8486484168583169130568) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 138000118448170) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 87966836457504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 8412616103305648078876) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607919) (lf 9150612004428334268512) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 138002265931850) (lf 6107603027) (lf 6107603027)) (node (lf 7919747134) (lf 107759119564868) (lf 7919747134) (lf 7919747134))) (node (node (lf 119857237680274) (lf 1080958476085968940) (lf 119857237680274) (lf 119857237680274)) (node (lf 34088820293658) (lf 1130514566540247052) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832853205) (lf 7010429357724455305228) (lf 14832853205) (lf 14832853205)) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 136347495383047) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 1117019159478976570) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 137999447359520) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 8781370837496880168982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 8412616101106624823320) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309604) (lf 9150666034429723279432) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 1130525564072607792) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 12348882982) (lf 811091) (lf 811091))) (node (node (lf 10671562903) (lf 8486511165991677591580) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 1130480481410842632) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 134705073422430) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 720662262378037388) (lf 8855337974269622157364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362584096) (lf 1103478675661520916) (lf 4362584096) (lf 4362584096)) (node (lf 15101321423) (lf 828747003226963980) (lf 15101321423) (lf 15101321423)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 9150611980239078457396) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 1130496975025029142) (lf 5570601027) (lf 5570601027)) (node (lf 140752589652128) (lf 891789697939456012) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 81000834017453136398098442) (lf 1117009263874179079) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99517413499043) (lf 8486484164185122619456) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 1103512761596231716) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 891797394520850458) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 8486529178191163850776) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 1008922871877861460) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 891817192172601406) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462613) (lf 94565114003500) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416606359) (lf 1103490769484300296) (lf 12416606359) (lf 12416606359)) (node (lf 53332287332425) (lf 720650712538939400) (lf 53332287332425) (lf 53332287332425)) (lf 3244303))) (node (node (node (lf 872488965) (lf 1026904286984699928) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919787536) (lf 1026930672914726970) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412128323) (lf 1130491477735243802) (lf 46734412128323) (lf 46734412128323)) (node (lf 57181383442500) (lf 101165002178580) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 253963) (lf 8412417942723020161048) (lf 253963) (lf 253963)) (node (lf 12416589989) (lf 9150666030031676768320) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 16845045798) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058063) (lf 7453340377673756033056) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626131) (lf 810733701947621404) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 8486529214475047567450) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 138001863475268) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056413) (lf 130854232637520) (lf 2056413) (lf 2056413))) (node (node (lf 50029859659795) (lf 8486484153190006341676) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526453) (lf 1130491476795719692) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083866) (lf 74772696924168) (lf 51683154083866) (lf 51683154083866)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 1035926877187244043) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454617) (lf 119853881704506) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 134700912132128) (lf 125908377215173) (lf 125908377215173)) (node (lf 65428391780391) (lf 1071938082557329428) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1695903) (lf 1026904284635545624) (lf 1695903) (lf 1695903)) (node (lf 90068884532267570048622602) (lf 8486511190180933402696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 138000118644778) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129386946608) (lf 1071944679627227168) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 7822230218758660702340) (lf 8412634117704157593628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 9150666047623862812768) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 1130534361910591562) (lf 1745107) (lf 1745107)) (node (lf 17249018081) (lf 108858631127110) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 1026919677798334516) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 137998105247756) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 666609716033650700) (lf 15101305037) (lf 15101305037)) (lf 3244337))) (node (node (node (lf 9731907717) (lf 105560230330379) (lf 9731907717) (lf 9731907717)) (node (lf 12013838499) (lf 7822320312737077985344) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 137999447556128) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 101165136936982) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 8265060162915189489688) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 9150539935839179931724) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 1130534360165761072) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056437) (lf 6979977254) (lf 2056437) (lf 2056437))) (node (node (lf 1302679) (lf 8855464061865049227292) (lf 1302679) (lf 1302679)) (node (lf 12148170899) (lf 1130485978969063432) (lf 12148170899) (lf 12148170899)) (node (lf 48384216432660) (lf 138004682096744) (lf 48384216432660) (lf 48384216432660)) (lf 3326211)) (node (node (lf 990879889489035404) (lf 9150503893848021368884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197744825) (lf 1130507970007253012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 7010483400919983849484) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 14966579351) (lf 1080962874132480052) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1130507970141470742) (lf 13356277955) (lf 13356277955)) (node (lf 6778806339) (lf 828744804740546580) (lf 6778806339) (lf 6778806339))) (node (node (lf 95118293049477) (lf 119853881704455) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369347237) (lf 8412724209487914467392) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 138000520839206) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 828755800662294560) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29138736029715) (lf 1035911484293300248) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 1026937270387376212) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 134702925938750) (lf 7449731143) (lf 7449731143)) (node (lf 66528373178456) (lf 107764488208452) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 101715631349909) (lf 9150449846254446313516) (lf 101715631349909) (lf 101715631349909)) (node (lf 104465954128022) (lf 134699301863432) (lf 104465954128022) (lf 104465954128022)) (node (lf 48933972287513) (lf 909828288926007304) (lf 48933972287513) (lf 48933972287513)) (lf 3162391))) (node (node (node (lf 1409392645) (lf 1080947482513244184) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954589) (lf 981896874993221690) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 1130500273828397082) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 792714903646765076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 8264916047727113371672) (lf 385055) (lf 385055)) (node (lf 101166882259080) (lf 8855355999663247949896) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514207752328) (lf 138004682096678) (lf 110514207752328) (lf 110514207752328)) (node (lf 1080995317645164718) (lf 882793493264105504) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 981870486714007580) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126800) (lf 8855473103149164445786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418129) (lf 134703462613062) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007277) (lf 891817186803892286) (lf 2007277) (lf 2007277))) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 137998104838156) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066907) (lf 5534689831825006821388) (lf 122610245066907) (lf 122610245066907)) (lf 3162407))) (node (node (node (lf 188423) (lf 1116991671687872519) (lf 188423) (lf 188423)) (node (lf 8265006124671624773784) (lf 1035951066443415610) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289221) (lf 1130500274231050272) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 7010456384819777716246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 1116976278525132824) (lf 1140957193) (lf 1140957193)) (node (lf 11678351531) (lf 1026930673317609544) (lf 11678351531) (lf 11678351531)) (node (lf 981897982156300482) (lf 1130507971886301232) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731837104) (lf 101166076264484) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10256524826167014998022) (lf 8412670146501176623132) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 1080989262411546724) (lf 16174817457) (lf 16174817457)) (node (lf 1794259) (lf 16845176912) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 1071967769371410506) (lf 17248821441) (lf 17248821441))) (node (node (lf 17594132414476) (lf 8412580087702768582708) (lf 17594132414476) (lf 17594132414476)) (node (lf 4228341791) (lf 1130534357749841932) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 8781316788803793485836) (lf 14832738461) (lf 14832738461)) (lf 3277119))) (node (node (node (lf 13490069641) (lf 1035937874518523976) (lf 13490069641) (lf 13490069641)) (node (lf 1017911383730454691) (lf 8855337980866691924032) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 127007083520195) (lf 1103475378200330276) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282160193960349040712) (lf 82470352125974) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 792721505079361672) (lf 9150503878454858579992) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 792728653582860428) (lf 8855464088253328293964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 138001998348358) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 101166478917674) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346069) (lf 9150620974244193681436) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557179428) (lf 134699301519368) (lf 3557179428) (lf 3557179428)) (node (lf 1098995421161226388) (lf 5903624711100845686792) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227913)) (node (node (lf 4228128799) (lf 954862084163272756) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 1130514567077117972) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 720652912099065868) (lf 53332689952801) (lf 53332689952801)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 8412724202890844700724) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 137998642249748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332220182560) (lf 828755799320117260) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 352267) (lf 1117002667811340360) (lf 352267) (lf 352267)) (node (lf 29140078338053) (lf 9150503900445091135552) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1130512369127571492) (lf 15503843527) (lf 15503843527)) (node (lf 60480320979018) (lf 720660608143589402) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 10134659219) (lf 9150539907251877609496) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1117004865827848268) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 138003608961118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1071950177185366058) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 810742498040643628) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973625493) (lf 1130500272620437512) (lf 101716973625493) (lf 101716973625493)) (node (lf 14161600663) (lf 6272568599774962565128) (lf 14161600663) (lf 14161600663)) (lf 3195149))) (node (node (node (lf 1335431) (lf 810731504870522904) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 1026926274868150330) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 134700241387542) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 6051252713483388846100) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 126450951569419) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565637) (lf 8855464081656258527296) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 138001863180326) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 891813892027105312) (lf 7584211023) (lf 7584211023))) (node (node (lf 29138736029701) (lf 9150666008041444212760) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040583343) (lf 9150621005030519259220) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1130514570298343492) (lf 14966972615) (lf 14966972615)) (node (lf 140754200461496) (lf 108864000032838) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635278484) (lf 8043699245025388494892) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515701) (lf 137997836943368) (lf 1515701) (lf 1515701)) (node (lf 66526426767385) (lf 7305793433487435923464) (lf 66526426767385) (lf 66526426767385)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 1035913683047514123) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 1008922871206674490) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907571876035) (lf 1130514567479771162) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 1071957876316946452) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302673) (lf 7379508360984463310872) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 8855392028460266979400) (lf 101166882259080) (lf 101166882259080)) (node (lf 50032947060803) (lf 1130511270018580522) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913489) (lf 909815091028377632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 8486367050803601473564) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849709) (lf 8486529217773582450784) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 134703462809670) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986864191) (lf 909834883848290372) (lf 7986864191) (lf 7986864191))) (node (node (lf 86871888846994) (lf 1035922479409578028) (lf 86871888846994) (lf 86871888846994)) (node (lf 34638576050203) (lf 138001058463756) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 6272559594774731063308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247))) (node (node (node (lf 1630343) (lf 7114014727) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 1117018059967332410) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1130512368859136032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387704518) (lf 720658409120333846) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288473609) (lf 7527172385566955733016) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 9150620998433449492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860593516738) (lf 138000521101360) (lf 119860593516738) (lf 119860593516738)) (node (lf 974947) (lf 111063023042598) (lf 974947) (lf 974947))) (node (node (lf 10268893331) (lf 8855419025868775440412) (lf 10268893331) (lf 10268893331)) (node (lf 3959857203) (lf 9150666050922397696102) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 16845176920) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 86322065875085) (lf 8412616116499787612212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1103472078591655956) (lf 1581121) (lf 1581121)) (node (lf 6376087631) (lf 8781325796003048243212) (lf 6376087631) (lf 6376087631)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 8486529193584326639668) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1130491477466808342) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 101164465651724) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 80999653353768227677749252) (lf 1008922873824018516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1130525563267301412) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 101165405175834) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 9150566961834990714964) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 138004682702958) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 96764003287088) (lf 2007253) (lf 2007253))) (node (node (lf 396334361072533512) (lf 918828887084318764) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1098977826827436180) (lf 1130507969201946632) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14094483606) (lf 675614717875765256) (lf 14094483606) (lf 14094483606)) (lf 3326221))) (node (node (node (lf 1597603) (lf 954846692946640920) (lf 1597603) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 954873077803057210) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 134700241584150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 720657311219318804) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 139271) (lf 7379400274593406222360) (lf 139271) (lf 139271)) (node (lf 1324114368157466630) (lf 9150620994035402981440) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933703852041) (lf 16442327078) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960495) (lf 101165808025632) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321931657363) (lf 8043591149838238384156) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688749) (lf 1008926170412744794) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 1103503967650562116) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056411) (lf 111063023288394) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 1515673) (lf 1130484879725854732) (lf 1515673) (lf 1515673)) (node (lf 52232909840411) (lf 891787498379329544) (lf 52232909840411) (lf 52232909840411)) (lf 3293467))) (node (node (node (lf 10000375941) (lf 1116987274648551468) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454621) (lf 1117009263874179130) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747322053) (lf 137999044902938) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 882786897804951572) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 810731502924365848) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 8855419050058031251528) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 138000118513706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789796432) (lf 87967910199328) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 6641530511650192507012) (lf 8486403079600620503068) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 8855473106447699329120) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 138002265997386) (lf 5704933443) (lf 5704933443)) (node (lf 7919616062) (lf 1071964470836527172) (lf 7919616062) (lf 7919616062))) (node (node (lf 119857371898002) (lf 1116987273641803820) (lf 119857371898002) (lf 119857371898002)) (node (lf 34088820228122) (lf 134699570298892) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832853197) (lf 7231790286609372577804) (lf 14832853197) (lf 14832853197)) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 136347495383051) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3422904355) (lf 131948912394298) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 134700912541728) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 909828289865531414) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 8486403077401597247512) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309580) (lf 8412670172889455689804) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 134701986414640) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 130854232637478) (lf 811059) (lf 811059))) (node (node (lf 1253527) (lf 9150593952646429409308) (lf 1253527) (lf 1253527)) (node (lf 3959840787) (lf 1103463281693196296) (lf 3959840787) (lf 3959840787)) (node (lf 48384216547396) (lf 138003608305758) (lf 48384216547396) (lf 48384216547396)) (lf 3285391)) (node (node (lf 990879889489084564) (lf 9150485879449511854132) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362469408) (lf 1130500273425743892) (lf 4362469408) (lf 4362469408)) (node (lf 15101321375) (lf 6051252709085342334988) (lf 15101321375) (lf 15101321375)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 1035926877456089140) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1103478675795738646) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 891789699013197836) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 1117009263874179083) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692565667) (lf 981890278997311552) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 1130534359360454692) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 738678305187987488) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1026904285038542872) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8855446078252865290324) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 138001460625470) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 909831590682116158) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 1116987273641410604) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819308695) (lf 1130512367248523272) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769429) (lf 720650713075810312) (lf 66526963769429) (lf 66526963769429)) (lf 3260687))) (node (node (node (lf 1409359877) (lf 1035911484024225799) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 1035937872303685690) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 46734412161093) (lf 1130493676758532122) (lf 46734412161093) (lf 46734412161093)) (node (lf 57181383442468) (lf 7231889370199221420052) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 385035) (lf 8486204919017992585240) (lf 385035) (lf 385035)) (node (lf 11879620745) (lf 8265060189303468556360) (lf 11879620745) (lf 11879620745)) (node (lf 13490503876) (lf 138003608223782) (lf 13490503876) (lf 13490503876)) (node (lf 132507192058031) (lf 855771895499833376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 9150395794262824747036) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672337) (lf 8855464095949909688410) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 1103512763743715396) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 12348883032) (lf 2105589) (lf 2105589))) (node (node (lf 50031738740763) (lf 981879283881033772) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703129) (lf 1103472078054785036) (lf 106115288703129) (lf 106115288703129)) (node (lf 51683154018330) (lf 74773770665992) (lf 51683154018330) (lf 51683154018330)) (lf 3326241))) (node (node (node (lf 13221666949) (lf 98963160465415) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 1080983764853276730) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 137999447015456) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 1071938082557460500) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 1035911484024504344) (lf 1695919) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 8855446071655795523656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 1130534359763107882) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107185) (lf 828755800930730020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 8486421093999130017820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 1035953265735155812) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 16442392656) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 108858631192646) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 98963160514612) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 1130525561656688652) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 666609716570521612) (lf 15101304989) (lf 15101304989)) (lf 3260721))) (node (node (node (lf 10268778629) (lf 918844284206678088) (lf 10268778629) (lf 10268778629)) (node (lf 15235063971) (lf 8265042170506912530496) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 1130534359092019232) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454227529) (lf 1071957876451164182) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715081) (lf 8412634115505134338072) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 9150566957436944203852) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 138001461477438) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007267) (lf 130849266532390) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 9150611967044938924060) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 1130488177992351752) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 1302559) (lf 8265096207105371308084) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1103489670777962516) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 14966841503) (lf 1116991671688314932) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1103489670912180246) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 675621313871790100) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 1035951066443415563) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056197) (lf 8486511185782886891584) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 16845832230) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 765699902952259616) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004465171) (lf 8855473066865280729112) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 8855464092651374805076) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 138001460822078) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 107764488405060) (lf 8121139304) (lf 8121139304))) (node (node (lf 101715094446217) (lf 7822320301741961707564) (lf 101715094446217) (lf 101715094446217)) (node (lf 12349489302) (lf 137997836746760) (lf 12349489302) (lf 12349489302)) (node (lf 66526426865689) (lf 101164197216264) (lf 66526426865689) (lf 66526426865689)) (lf 3227927))) (node (node (node (lf 2483134469) (lf 1116976278524854279) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910169) (lf 1008918473160097850) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926090784102505085681668) (lf 138001058578458) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 855785094202769428) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 8412490000317058220056) (lf 647199) (lf 647199)) (node (lf 12349472932) (lf 9150503904843137646664) (lf 12349472932) (lf 12349472932)) (node (lf 13490503816) (lf 1103478677137915946) (lf 13490503816) (lf 13490503816)) (node (lf 131957436039342) (lf 882793494874718240) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525703317) (lf 1026906483658801180) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 9150621008329054142554) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192777) (lf 138001997496390) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007261) (lf 104459510874174) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897477251082) (lf 8486529189186280128556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 1103475376589717516) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 5682263784414951669772) (lf 122610245001371) (lf 122610245001371)) (lf 3211559))) (node (node (node (lf 319495) (lf 1116991671687872523) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 1117015860944044090) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 134702523744288) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704518) (lf 7453178242589612261398) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 2214731789) (lf 8043645190834743672856) (lf 2214731789) (lf 2214731789)) (node (lf 11544125602) (lf 8855464086054305038408) (lf 11544125602) (lf 11544125602)) (node (lf 981897982156300482) (lf 1103489672657010736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507124990128) (lf 101166076330020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256524826167014998022) (lf 8486457122796149047324) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 1117018059967381604) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 134706147213392) (lf 1728707) (lf 1728707)) (node (lf 1157561459784024256) (lf 6980042832) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944663597068) (lf 864790091615698996) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732417495893935505438) (lf 1130485979774369812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 5903633720499123699724) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 13490135177) (lf 1035937872303685643) (lf 13490135177) (lf 13490135177)) (node (lf 1351717) (lf 9150485886046581620800) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1130496975964553252) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004680) (lf 6051252716781923729434) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 8265096191712208519192) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 9150611993433217990732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472097464516) (lf 138002266783818) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 999900283755282474) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768329) (lf 1080949679992946716) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557179412) (lf 137997836402696) (lf 3557179412) (lf 3557179412)) (node (lf 9003002017000365523092) (lf 828743704423596040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 6375612447) (lf 8855392017465150701620) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695665) (lf 134700107169812) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332287299617) (lf 720652913172807692) (lf 53332287299617) (lf 53332287299617)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 8486511179185817124916) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 1103512760522489876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490593) (lf 828759097855049740) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 614411) (lf 1117002666804314123) (lf 614411) (lf 614411)) (node (lf 55528894341157) (lf 8265096213702441074752) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1130514568150859812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 60480320978986) (lf 8191120065332397817882) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10403094675) (lf 8855419023669752184856) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 9150666036628746534988) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097415308) (lf 16443179112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1126034062429536434) (lf 909828291610361904) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 48929945329673) (lf 9150395803058917769260) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296319140) (lf 134702523547656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14966907031) (lf 828744803935240200) (lf 14966907031) (lf 14966907031)) (lf 3244301))) (node (node (node (lf 1597575) (lf 900803497418096664) (lf 1597575) (lf 1597575)) (node (lf 53330676293661) (lf 105560230330426) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 137998776270870) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 828750302298767380) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 1080990361923141643) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412526040113556504708) (lf 9150611986836148224064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 138001997414438) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 909828290536620064) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801155093) (lf 8043555121041219354652) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410602) (lf 1080980466318524500) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16040714439) (lf 134703328395332) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 1071965575314260038) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828746454143238280) (lf 8265060173910305767468) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 1103512759717183496) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987481672) (lf 882780299124572168) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 954857688062918700) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 1026937269984591930) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289283) (lf 137999044706330) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 7453367392674450538516) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433745) (lf 7822230218754297856024) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 9150539933640156676168) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1130512369530224682) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 909815092638990368) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 864776897476165660) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460911) (lf 1026943867457142880) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461164236816) (lf 138001997692998) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449862207) (lf 107758045757508) (lf 7449862207) (lf 7449862207))) (node (node (lf 981871590655615122) (lf 8855473077860397006892) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 32439015923739) (lf 1130507969470382092) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 6493920523659648335884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411))) (node (node (node (lf 1122313) (lf 7114014731) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 126450951569466) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1130514567882424352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 720658409657204758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957257) (lf 7822320290746845429784) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 1080973869248757832) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 134701986283568) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 12348686374) (lf 974931) (lf 974931))) (node (node (lf 10268893331) (lf 9150566931048665137180) (lf 10268893331) (lf 10268893331)) (node (lf 3557187619) (lf 1117024657037197418) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369429) (lf 134706147213400) (lf 48933972369429) (lf 48933972369429)) (lf 3227907)) (node (node (lf 88521223348365) (lf 8486403092794760036404) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 134700106825748) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 5903651734897633214476) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 12819112095) (lf 1026919678201331764) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 134700241043478) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 101164465848332) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000833945388945089052676) (lf 1035944469373550603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 8265123235300205346880) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 134701181108260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177933) (lf 101165405241370) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 8855446045267516456984) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 8412724220483030745172) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1130511271360757822) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1071953475720118320) (lf 2007221) (lf 2007221))) (node (node (lf 88520954929301) (lf 981879282807029804) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098979476296204436) (lf 1103489669972656136) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14899789974) (lf 8781325793804024987656) (lf 14899789974) (lf 14899789974)) (lf 3162383))) (node (node (node (lf 873787397950718084) (lf 954846689523597323) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046200935750735069642768) (lf 981894675969933370) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 137998776467478) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 7231862348601457147924) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253969) (lf 7822122132363240767512) (lf 253969) (lf 253969)) (node (lf 1324114368627269638) (lf 1080969471202246720) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729796874249) (lf 16844980262) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927759) (lf 1071957877122252832) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190675) (lf 8412526031313100505116) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 8855446081551400173658) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 1130525565414785092) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105595) (lf 12348751952) (lf 2105595) (lf 2105595))) (node (node (lf 50029725442067) (lf 8855392013067104190508) (lf 50029725442067) (lf 50029725442067)) (node (lf 2039993) (lf 1130485979237498892) (lf 2039993) (lf 2039993)) (node (lf 50033349713947) (lf 891787498916200456) (lf 50033349713947) (lf 50033349713947)) (lf 3178785))) (node (node (node (lf 11074117765) (lf 954862086109429812) (lf 11074117765) (lf 11074117765)) (node (lf 106113677861009) (lf 1008926169741606970) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840344261) (lf 1130534358689366042) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 891794095985967124) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 8855247886883911794712) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 9150566955237920948296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 1130525563669954602) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129789796400) (lf 1071944679627030560) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7822122132367603810436) (lf 8855337961075482624028) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686289) (lf 9150621011627589025888) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 1130525565817438282) (lf 5704933395) (lf 5704933395)) (node (lf 7382745150) (lf 909835983359918150) (lf 7382745150) (lf 7382745150))) (node (node (lf 1286173) (lf 9150666019036560490540) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 137998105182220) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832853149) (lf 7305577262904345001996) (lf 14832853149) (lf 14832853149)) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 900825487650652224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6644129827) (lf 136347495776314) (lf 6644129827) (lf 6644129827)) (node (lf 12027628456416746422278) (lf 1130525562998865952) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243913) (lf 101165136740374) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940489) (lf 8855337958876459368472) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 8486457149184428113996) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 138000521297968) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 107759119400998) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 8486529180390187106332) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1130484879457419272) (lf 1482931) (lf 1482931)) (node (lf 48384216547348) (lf 1130534363252768862) (lf 48384216547348) (lf 48384216547348)) (lf 3293443)) (node (node (lf 990879889489084556) (lf 8412634130898297126964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 134702523645972) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 6272613637970259607564) (lf 14967070927) (lf 14967070927)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 14966579355) (lf 8855473082258443518004) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 1130500273559961622) (lf 5570650179) (lf 5570650179)) (node (lf 6913040483) (lf 1071933684510949388) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 1008926172358901850) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 8855419045659984740416) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 138000118136870) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 87966299242528) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 8855464059666025971736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 9150593983432754987092) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 138001460691006) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 104465953390654) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349911) (lf 8412580083304722071596) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819259543) (lf 1103492968507588616) (lf 12819259543) (lf 12819259543)) (node (lf 53332287332377) (lf 720650714149552136) (lf 53332287332377) (lf 53332287332377)) (lf 3293455))) (node (node (node (lf 2483101701) (lf 1035911486239457304) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 1080973869248479290) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505183301) (lf 137999044362266) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531914428452) (lf 765693305882492948) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647179) (lf 9150287705672744402968) (lf 647179) (lf 647179)) (node (lf 12416491657) (lf 8412634141893413404744) (lf 12416491657) (lf 12416491657)) (node (lf 110514207752328) (lf 16442523686) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235982) (lf 855771897110446112) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136283283) (lf 864776894657544220) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446929) (lf 9150612001129799385178) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 1130534361507938372) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105581) (lf 130854232637528) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 9150566939844758159404) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184565) (lf 1130493675819008012) (lf 136902151184565) (lf 136902151184565)) (node (lf 50033282596890) (lf 74773770731528) (lf 50033282596890) (lf 50033282596890)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 98965107064884) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 1117012562409111610) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907571875973) (lf 1130496975696117792) (lf 125907571875973) (lf 125907571875973)) (node (lf 4353927054535982596166) (lf 5903651740395191353366) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 927837191354318982) (lf 83569997725720) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95669055742114) (lf 9150593976835685220424) (lf 95669055742114) (lf 95669055742114)) (node (lf 120410282221763) (lf 134702523875376) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303419363505) (lf 828759099465662500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957885309060) (lf 9150503880653881835548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833297) (lf 8855473108646722584676) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 138003608223824) (lf 14295916739) (lf 14295916739)) (node (lf 17248952545) (lf 1071965570348154950) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 1116991671687921716) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 134699570495500) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 8191020978444014092300) (lf 14832804045) (lf 14832804045)) (lf 3309873))) (node (node (node (lf 13490004101) (lf 954873081225707592) (lf 13490004101) (lf 13490004101)) (node (lf 12013887651) (lf 8412616123096857378880) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 134701180567588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738633) (lf 7453340372176197894166) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 8486421091800106762264) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 9150593979034708475980) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 134703329247300) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007251) (lf 828759099868315690) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 1035913683316555804) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 1130491476527284232) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 5903588682303826657288) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178761)) (node (node (lf 2214846491) (lf 8412670159695316156468) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1103490770289606676) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 7453205258689818394636) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 126452897726475) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 9150666023434607001652) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1130511268676403222) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 8781325800401094754324) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 1117015861950873696) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369412773) (lf 9150593972437638709312) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 134702925594662) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 792721500716531744) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801122323) (lf 9150620972045170425880) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1103512763341062206) (lf 13893198023) (lf 13893198023)) (node (lf 8121139288) (lf 909835988728627270) (lf 8121139288) (lf 8121139288))) (node (node (lf 101715631349897) (lf 8265042159511796252716) (lf 101715631349897) (lf 101715631349897)) (node (lf 12752191638) (lf 137997836812296) (lf 12752191638) (lf 12752191638)) (node (lf 66526963769417) (lf 101164197281800) (lf 66526963769417) (lf 66526963769417)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 1116976279532273688) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 1035940071326974010) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1130507970409906202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260036) (lf 891813891221798932) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647215) (lf 8486276976612030644248) (lf 647215) (lf 647215)) (node (lf 11812503688) (lf 8265096218100487585864) (lf 11812503688) (lf 11812503688)) (node (lf 13490487432) (lf 1130500274902138922) (lf 13490487432) (lf 13490487432)) (node (lf 1080995317645164718) (lf 891800692518862880) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 1116978477548388380) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 1080983764853407834) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 134703462678598) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941725) (lf 891820483728162884) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 1026915280154820652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184537) (lf 1130496974353940492) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 5903624713299868942348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943))) (node (node (node (lf 581639) (lf 109960223064122) (lf 581639) (lf 581639)) (node (lf 8265006124671624741008) (lf 1035953265466703930) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 138001058627616) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973802210) (lf 828750302432985110) (lf 15973802210) (lf 15973802210))) (node (node (lf 3288473613) (lf 8412580072309605793816) (lf 3288473613) (lf 3288473613)) (node (lf 11678343330) (lf 9150611991234194735176) (lf 11678343330) (lf 11678343330)) (node (lf 113263389532354) (lf 1130512369932877872) (lf 113263389532354) (lf 113263389532354)) (node (lf 1153054011731837104) (lf 101166076461092) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1252013892092182534) (lf 9150539909450900865052) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 132504104607889) (lf 9150666049822886068324) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 138004682096720) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 130849266401360) (lf 3162371) (lf 3162371))) (node (node (lf 17594132365324) (lf 9150449850652492824628) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953575599) (lf 1130488178797658132) (lf 12953575599) (lf 12953575599)) (node (lf 6510338139) (lf 7010438364923710062604) (lf 6510338139) (lf 6510338139)) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 109960223342664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29140078338083) (lf 8265060184905422045248) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 1103478676735262756) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 828750302701420570) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1543675923) (lf 8412670144302153367576) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1035940071595622476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990904631520952460) (lf 16443179088) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 1071957877793341482) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233367) (lf 1116978477548781596) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140413874196) (lf 1103475376321282056) (lf 29140413874196) (lf 29140413874196)) (node (lf 1098999269653250196) (lf 666607517547266056) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293449)) (node (node (lf 2080595991) (lf 9150539922645040398388) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 137998642053140) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332622901328) (lf 8781370831999322030092) (lf 53332622901328) (lf 53332622901328)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 1008905279691817012) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 1130534358286712852) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140752589668572) (lf 882806691430170636) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 55528894275589) (lf 8412670166292385923136) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 134701180911652) (lf 1646665) (lf 1646665)) (node (lf 60480320782378) (lf 8781415875692177211418) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12013707411) (lf 9150566928849641881624) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 8486484175180238897236) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 16845832296) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 891809490222497840) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 864785690750566444) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296319124) (lf 138001058430984) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14899888326) (lf 7453160220494521352200) (lf 14899888326) (lf 14899888326)) (lf 3260685))) (node (node (node (lf 1335443) (lf 918817895927611416) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 1080969471201902650) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 134700241453078) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 720657309608706068) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 918828892453732493) (lf 1117019159478976523) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1324083581831888902) (lf 1035933474525855808) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729259970569) (lf 134703730999334) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833839) (lf 101165807829024) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465157) (lf 8412490002516081475612) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450033) (lf 1117009263874359380) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 138001863278660) (lf 16040845519) (lf 16040845519)) (node (lf 16712106168) (lf 111063023091786) (lf 16712106168) (lf 16712106168))) (node (node (lf 828750302635278472) (lf 9150503889449974857772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581241) (lf 1130534357481406472) (lf 1581241) (lf 1581241)) (node (lf 12691900407449987383320) (lf 882780299661443080) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 981879282806915079) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893777) (lf 1035944469373550650) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 137999044771866) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 882786896194338836) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 8412526029114077249560) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 8412697192288196706376) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1130514568553513002) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 8781559994178788212768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 9150449837458353291292) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 8855464099248444571744) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (node (lf 7919747166) (lf 107759119499332) (lf 7919747166) (lf 7919747166))) (node (node (lf 119857371906203) (lf 9150620983040286703660) (lf 119857371906203) (lf 119857371906203)) (node (lf 34088820293674) (lf 1130512367516958732) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101305051) (lf 828743704692031500) (lf 15101305051) (lf 15101305051)) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 131948912001031) (lf 40133852274697) (lf 40133852274697)) (node (lf 3422855203) (lf 1080990361923141690) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172895966150788) (lf 134700912476192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 720658410730946582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 8265042148516679974936) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 1117002666804592712) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 138000521166896) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 12348751910) (lf 974899) (lf 974899))) (node (node (lf 10671562903) (lf 8412724189696705167388) (lf 10671562903) (lf 10671562903)) (node (lf 3557187603) (lf 1103458883646619656) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 138004682096728) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 121506840682645) (lf 900818888634728500) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362584112) (lf 1130496974890811412) (lf 4362584112) (lf 4362584112)) (node (lf 15101321435) (lf 6051225687487578062860) (lf 15101321435) (lf 15101321435)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3244399) (lf 548875) (lf 548875)) (node (lf 14966595743) (lf 8855464075059188760628) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 137998775926806) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668512) (lf 1071957875780075532) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 81000834017446539126980612) (lf 1080980467862077524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281699) (lf 8412697187890150195264) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 137999715991588) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1071957876719599642) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 9150593950447406153752) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8486511196778003169364) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 1130512370872401982) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 1071953475720249392) (lf 991351) (lf 991351))) (node (node (lf 84122774184073) (lf 1035922479140782124) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819308723) (lf 1130511267736879112) (lf 12819308723) (lf 12819308723)) (node (lf 122059885166742) (lf 828750301493461000) (lf 122059885166742) (lf 122059885166742)) (lf 3211535))) (node (node (node (lf 1089541) (lf 1008889888475185176) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820312) (lf 1008916274136809530) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55530236715075) (lf 1130534358420930582) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 738671708118220820) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 8043483061248158040088) (lf 647185) (lf 647185)) (node (lf 10847144907794593103878) (lf 1116998268758081600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 16442392614) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 7305766425083811184672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 8486313007608072929308) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605713) (lf 9150593986731289870426) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 134703328591940) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056429) (lf 12348883024) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 1130488178260787212) (lf 16711622809) (lf 16711622809)) (node (lf 51683154083914) (lf 891787499989942280) (lf 51683154083914) (lf 51683154083914)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 1008905281637974068) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 1035947767908483130) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342661) (lf 1103472079396962336) (lf 112713432342661) (lf 112713432342661)) (node (lf 65428391780423) (lf 909808493958610964) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433759) (lf 9150395792063801491480) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 8412724213885960978504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 134701583761450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789599792) (lf 87967910264864) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 7822230220957885309074) (lf 9150485866255372320796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686381) (lf 1117015860944126048) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 138002266128458) (lf 6107586579) (lf 6107586579)) (node (lf 17249018097) (lf 108857557385286) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236565) (lf 981883680853540916) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 134699570364428) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7453151215494289850380) (lf 15101305045) (lf 15101305045)) (lf 3211569))) (node (node (node (lf 9740205143287027277830) (lf 1035933474257109003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11476967587) (lf 1117024657037197370) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 134700912672800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 101165136805910) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 9150485864056349065240) (lf 10805715085) (lf 10805715085)) (node (lf 26391299260428) (lf 8855392030659290234956) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 1103512762401538096) (lf 43985633099844) (lf 43985633099844)) (node (lf 64877763379250) (lf 108858631045158) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1237139) (lf 1026906484061798428) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 1103464381204840456) (lf 12148170915) (lf 12148170915)) (node (lf 46734747664404) (lf 134706147213416) (lf 46734747664404) (lf 46734747664404)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 918833287144243252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 138001058529300) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 828750301761896460) (lf 14967070879) (lf 14967070879)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 9150620987438333214772) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 138001058545686) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 5903633724897170210836) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 1035947767908483083) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185285) (lf 9150566950839874437184) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 134701985955878) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 87966836113440) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 9150611964845915668504) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 8486529211176512684116) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (node (lf 66528440295513) (lf 909834889216999492) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88520954912905) (lf 864785693569187884) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752191666) (lf 1130514566271811592) (lf 12752191666) (lf 12752191666)) (node (lf 66526426865737) (lf 891813890416492552) (lf 66526426865737) (lf 66526426865737)) (lf 3326223))) (node (node (node (lf 4630585349) (lf 1035911484024225803) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910173) (lf 1117002666804314170) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 1130496975293464602) (lf 55531042054213) (lf 55531042054213)) (node (lf 57181383196708) (lf 7231916391796985692180) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 253959) (lf 7822194189957278826520) (lf 253959) (lf 253959)) (node (lf 12416589961) (lf 8486421118188385828936) (lf 12416589961) (lf 12416589961)) (node (lf 110514207752328) (lf 16845176870) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436235950) (lf 8781505950983259668512) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657349) (lf 918820090991296540) (lf 86321931657349) (lf 86321931657349)) (node (lf 11215908654132681342992) (lf 1035947768177016922) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 1130514570432561222) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105565) (lf 130854232637544) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 8412724198492798189612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 134699569954828) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350171) (lf 1071931485487693832) (lf 122610379350171) (lf 122610379350171)) (lf 3195173))) (node (node (node (lf 73735) (lf 98963160465419) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 1026943867054456890) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377247941) (lf 1103478676466827296) (lf 125908377247941) (lf 125908377247941)) (node (lf 4353927054535982596134) (lf 828747003898052630) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1187857) (lf 1080947480969297944) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 8486529204579442917448) (lf 95669055742114) (lf 95669055742114)) (node (lf 120410416439491) (lf 138001058758704) (lf 120410416439491) (lf 120410416439491)) (node (lf 140753663541484) (lf 891813892295540772) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 9150621013826612281444) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 16442523728) (lf 14295916691) (lf 14295916691)) (node (lf 17248952513) (lf 111057654382666) (lf 17248952513) (lf 17248952513))) (node (node (lf 17594132414484) (lf 8043645206227906461748) (lf 17594132414484) (lf 17594132414484)) (node (lf 4228341807) (lf 137998105378828) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 666609717644263436) (lf 14832803997) (lf 14832803997)) (lf 3326257))) (node (node (node (lf 10268844169) (lf 1008916276754251848) (lf 10268844169) (lf 10268844169)) (node (lf 15235113123) (lf 8486403099391829803072) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 137999715450916) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642313) (lf 855766397941694486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 8855355973274968883224) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 8486529206778466173004) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 134703463465030) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 909828291207708714) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 8855473069064303984668) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 1130493675550572552) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 5534689829625983565832) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529)) (node (node (lf 2214846487) (lf 8486457135990288580660) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1130512368053829652) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018337) (lf 720652911562194956) (lf 53332690018337) (lf 53332690018337)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 702645113813434392) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 981890277923356730) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 1035953265466703883) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281669) (lf 8486529200181396406336) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 138001460477990) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 792721502327144480) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 29139004497941) (lf 1080947480969691160) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 1035944469642133588) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1130534361105285182) (lf 14966972619) (lf 14966972619)) (node (lf 8121024600) (lf 108863999836230) (lf 8121024600) (lf 8121024600))) (node (node (lf 6789122479188201341064) (lf 8486403088396713525292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752142486) (lf 1130525561388253192) (lf 12752142486) (lf 12752142486)) (node (lf 53332287234073) (lf 101164197412872) (lf 53332287234073) (lf 53332287234073)) (lf 3293463))) (node (node (node (lf 2483200005) (lf 810733703893778460) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 112157300195386) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1130511268944838682) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260004) (lf 101165002588180) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81605370723245044590002182) (lf 774702705905336344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374600) (lf 8412670170690432434248) (lf 12349374600) (lf 12349374600)) (node (lf 1663051) (lf 138001058709546) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 891800693055733792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 8043645193033766928412) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333661712) (lf 1117012562409242714) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 138001997561926) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153058959936815324) (lf 891820484265033796) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 120407194837147) (lf 8855464070661142249516) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 1103478675124649996) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711))) (node (node (node (lf 1122439) (lf 119855827861562) (lf 1122439) (lf 1122439)) (node (lf 8265006124671490523280) (lf 125351439925306) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412670172896167502018) (lf 1130507970812559392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503999174) (lf 7010483406417541988374) (lf 15503999174) (lf 15503999174))) (node (node (lf 5435957261) (lf 8486367048604578218008) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1035937872572366920) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 1130514568956166192) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663541424) (lf 1071946878650482724) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1252017190694215686) (lf 8265123215508996046876) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 8855301943827497320592) (lf 1080990361923174502) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 138003608223832) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 130849266532432) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 7822320306140008218676) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 1103469879568367636) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 7305586270103599759372) (lf 6510338127) (lf 6510338127)) (lf 3195205))) (node (node (node (lf 106507) (lf 1080973870792310856) (lf 106507) (lf 106507)) (node (lf 55528357404707) (lf 8412634137495366893632) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503794375) (lf 1130500274499485732) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 7010483408616565243930) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812111379) (lf 8486457120597125791768) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 8855473095452583051340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 16845832272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 882798991359115306) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 9150666010240467468316) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557064724) (lf 1130496974085505032) (lf 3557064724) (lf 3557064724)) (node (lf 14967005383) (lf 8781316786604770230280) (lf 14967005383) (lf 14967005383)) (lf 3326217)) (node (node (lf 4228112411) (lf 981883681927544884) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 134700107235348) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332622901280) (lf 828752500785184780) (lf 53332622901280) (lf 53332622901280)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p40503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409c01987b90ebe1dd40348d0b02ee0e4c617503ba04240ea816c1e12055063602b8173031a01a40198c06a04340848318ba6a04332e481b80b105ee33c417a8cd304d20c148169020a0c70ad4685505f866e3ebc153503d90321ee281bcbd9016241748238c7301b601fc397905f19a60bfc81b821b042e084c6b68c2f189a40f40bd9062a07b0164806901f207a02fc1868cb8a06f02c482e831b206d418e1598ba6a06f40dc1f0506190361e9282fcbd9016241748238c7301b6407c18d807f05be1cac17882dd1926009c015803b207231340e8808b0f021d7c3d1905f07c2034410d821709c635b46178d51020216ac0dc505f816240dc82ec72f20b70bf4180831f20ad4156058872f018603141f0835120aa0bf482cc30120af09bc16e50558162030c06283e106a233c41f180c705be1cac04b80ef01da137c6ae8c73174e354480f8057010a32e418390129f0f13943958fbb09ee351c69a8d5d00ba142c206848920a235b428f85f10be63e1a829c8190fc54146285805d0402413e05f87910ece41363f3846ca09702fc3d2904990361e3a823c20d06360fcc1f040b18162342a822c75f20871eb4116503d8202016481e5033a0661e52804c72d201140ae39581c69fef1bf4030839a8163408c6698ff70a6231cc0588cf1072630bc65c805904d20c3415882b7054e324c5d387b9006a03840bd875f0eea01a2298c20d07de0f82058d02319a602c41708c9305c62f6402683051fee1cac639901f056a2e9c29881cd0142030c0e38393189a30bc65c810104d240aa298c05701ce407c18280830a62086c10b82131ada30bc626900d02f64106080903f817e40f63c887670f36056a298c30501060f841c983e3185e32e40bd8530a073084c7fe453181ce407c02d822b0f5a1ebc3d8875f0ece1dac3c687790fa602fc037833d0a6235727fbc0c52046334c058831b19e20b8464982e317b201340508cb904d20c0c1c98c2f056a2e9c8168c7303c207947fb502d80b60a9c3dc875f0eea038c80f902b02f60014034502b80b605ec0ac82a720031e7440887be9fef313408081fd00b6301c15a8ba702ee00cc07189b382b201a43cc884790321dd2058cff7205a211c81c80b12046400466948478e56211c058902319a61bec061821b042e084c1068d6d185e313408089b3205540ee63983ef1a1540068008c2ea06f0fb4685502d9fee40b40588c2f20720f8418f8cd3200340dc07d8101200140e61d38d0aa06f01641f0830302c232e481ac79f04d240ce15390318ede1f02817c6170d0540b639586fb0436085c1098d6d189a16ac815cd511f76163a814c7c1017e1dbc3ca50258e564072811c31f05b102c60589023189902c680f8c7303e602c4056872b038e077c0e681e1180e2f6401c808b0f061d8c3e7901f18e607cc05c80ad204a0f841f183f3066e33c280fc1f30e5607d40fb901e816f02e405b902784d20a9a812c1f3017202dc395831f1972334c13482a70f7e1dac3ce9023189a072c07d810b020a30bc603815d02f2359a811c1fd20433fdc617501f985e313480ec10b0395406e19b9019817e405e3e6901590321e32809c72b01d60cdc3e6875f0f1a02fc284850b201526ce6268c7320224034040872b0b5626cc4c682cb03721e943b1878f017e03a46ae5011839a073c0e88c0717b2403e02580a0a01b1cac28b85132017351c7dd8d508e471cb437883ad0e45402606280f5200f10241f050058e1e1d22801c6f90cb940067fe8c4c9fff1c4c3a44ffd8e56072a7fdc70f0e353fe620c87310e5a121429186069fef0e4c6854ff58df6162a7f9c3230d7e03441f04ff18e5e1cb47f7c3590dc13fb62ce86770e313fae385844b0baa15d2392c70b0e493fa629d85fc9fcf09347f2c35708113f8e03b81a69fc3088c2ff4fdf82d60e6a7eec1af03ad3f6e387874a9fb31c341b683869faf0dcc01647218e0e1d3c3904fd584e200b27e9c5490b613f4638585510bae04ec2bb4fcf80f612ea7e6c7530e0e0eec3924fcb8e0e1c827e4cfc50e093f1e1ae834901a93f1601380290c4d195e19082d68a9f1be43798f7885ab0c7c16a44118b5e18c431986e50822010432b82630a9d3f0e2ea869108ae13ea2a7c5490a9e10ec00b87dd10321d727e0c7090c7a1cf42ba4fbf803600a4230457f8b0a15fc08a4fbd8702041c0a54f7f88423dfa7ddc51d0842138a7dcc70d07620e127dbc18d1f6b040c0a54af795ee3ed4332867116013ed6582866715fd2bde57d8af90cd62bda7d9cfb31b62124c6d647298ea21ca27d9cfa91b66125c6d54001800e000418382a91f630ce47d7c7b91f5b20643e64fab818e034412b4fa9895212446d74fa780be03cc0cb807c9f4b20443ce4fa3819a00b2138c27104e61c127d0cb9f1f3f147c2714f9d81e6082c0c982549f371b5c370831d1f33149c06a4f978ba214027cac6ff0b113e4e3a987289f2314242a04f8f831a040c0a6425f8ba2141212cc25f018609627c6c7070e493e2e067825a9f1303dc1af4f8788da14f47c2c7e31f0720643fb4f81863a1af27bfc51d09b53df65cb85ab173d3dee37d86f51ef3176439f4f77898a16ba7bac4c50d0d3dce2e8873e9ee31c0c7b7c3ab07353db626285b49ed7044c0e24f698aaa155c0164f678dce0de27b2c33105d13d8e29a853b15e9) (ReplayFast.packedGroup 6 0x1dac18590cb219e32546628b7f0a32038c8688bbd21da4382879c1f503a202fc04690f18f1a20643c050d1a196433c5bf90d1198943be02780a4a1a34344876c4991995433e18f82d9219e4172865c0ab042e018439690cb063e0b6416e83e120ba00741c980ed00fa064c20450eb81ba0b9c19c50e980860282873c69b14c943963958b3914ce06bc4bb50e380c21cc486f807d0326063c0f550df8e62010c02281eea19702c466280ab0df2198c3b5872f0e5a1b7466486c715c2124466540aba16e1be43318217204a02c43b5830b0e5e1cb439580ab20ba408c83d90df177a331406e85190dba33243638b3914ce42cc1c990caa1c300c43b7806d05521dd400a875f0fc611ba86fc217204a02ac24380b10ed642fc86ec0eb01ba2f32055c487042e40943b580b10156434483c90bea1b7145428c8d36a0fb1d9c0d990d28ee71fb405f87730f2d1dbe3dc87c10ebe1dbc3ba87eb20f9434686790b70df2198c10b9025016243443b550d9855a333486bc7bd040243563b390d38f2202fa868c72f0e5a1b7486450cf863e0b6417a83930571432683c830b0e5641ec61b8cc519922dfc28c86c71672299c0d990c3817e1e343c8875f0ece1dd43f3907da0fa01b2055c217204a02c43b580ab21864322866c8170fcd432e18f8cbea167085c81283e107c60cf43e6875f0f1a1ee405f82ad216543261c982bb197e0c7c17a82d8a18f17c42c350c587260aea861c487217d43063e088070fd542fe85b86f90cc61cbc39686dd214d42f65af8a6705920ce285bc05b00ba3292853c08306161cac853850f0d8e2d7c59c8a6705920ce43e6875f0f1a1ee405f89c5216706cc61a50a7995a34ec4e28519216502ae076848701621dac18580ab015e03ac84e90a7195a34ec4e290b38f821dbc3f58472a14f085c0308cc9195a34ec18f80d50a3e0ab46a487c108261dbc3f5846ea14b0aa484fc26105b9427637d8586a0ef0e4c68149c584d20aa23b5c0b11932016c18a90a3213a41dc06b876b00c2085c81290b7187232f413489c50086338c0748c59032601f4243909f19d2429415487c10ede1fac853847319b9429e64c90a50e561be47dd8cdf0cba1a042d58b36a13f0c5484f87eb0ede1f048564beb8ca6429a4e2c39305811dae83b80d7015a42740588c99062a016c60a90b3216e32f413489c51706038462c902d18720a9c08087bf0ed61e740ac817302ee335c5f583ef2177079412a49c58162427485990b719ae326465e826921460c5402d872f0e5a1be415a86d90cba33b417d864b05521ef43b3880f19c61b0c4e286af21730b2453350b3a0ee083462c80e919c542be37e839aa14f104c23a50778162428c64c831500b641dc06781f3042630e404080bf0f221d9c3de8ced0c960aa4130826905ba32f283bd09d193202c485990b7197a429c83b90aea14f09a418a805b214e409461c90a3062a016c3de87c10ece1dbc3c887eb017e0804674909f19c542de18f82d905ea0f8485ac3a7057542ce0408083187232f47fe831f2163009c16e50afa1460c5402d80bf0f221d9c3de90ad80b60a9c8138261197a42a618f82dca0ef42a483b90aba05a3162854c1f503ee30e48128c14a14f0aa4852c64b19d94276058909d19c5428e39585150a32428666f8fbb19b9427664c905d204632f4134831500b60a9c3df876b0f3a1ef43b38791178201fc06f850f017e07cc84e90251872080467487c10ede1fac84fc50f00b616146738cdd0922194c239509d83e6326402d8c1520ee3ff407d810517d605740bc8ce6a1371b1c3628d58a133271435289c8a12f1b1c48d86a5123d42567dd8d40a12703ec0809039186d4246034800502b14206075850f21010cee19d80bea11f022c19b908d8f06422e40d87cea113420c05f5087902e1e6a842caad0d4a2aa2841c79b102e1e42840c0bf0d8e0cee3ca833b0fab1dbc3ea507f83fa0804614507d801211ba83dc081010630da83cc0eb01c62e6a83bcc3903fa305283acc3703fa3042807c1e5201d41ce40c8798a0830164820506b80d240de05f9015a02a1dd280fc0e701d631a2803c6c519a11ea640887a8831b1cb406180ef200d02c60c68c931972098c02d80b105be1cbc81b80ad017207cc80f8c73208e33c417d831f07c2419e1f1905ea0ab3ebc19b5037831a324c65c826300b640dc82a80b120ce33c418d82f319a6020c186906b20e60f841f682a70f7a205c7fb879101aa141c05f5073816240dc1798cd3061a020c02d821b1ada4034838c0bf20df1e44836c7670f7a409a835c0b120ce33c48238c7301c22e9c83482170dfa0adc1cd506986360d2c1f05067831a324c65c826301621cbc19382fb063e0b740139039189a0204833906501ce31cc2988d0aa0cf0c7c16e802320aa141c80680d5043635b2832c30720c7016c819d033017d40ee3de82a6831b40dc05882f505ee334c6788083060a06340f9821b042e08346b68c2f18e6403402c80e7017e1e443b387bd2075211e42387b8831b40dc8318ba700ae02c417b8cf105ea334c182818d0ebe1ee481dd027197140860fe8158831b40ec0b9903701620bdc6789063174e038c02b902118e61bf43ba8069031a00cc6038199073540ee81b80b105ee33c48318ba701c6015c8108c7305ea334c1829055207609540f28cb9180e)) (q (ReplayFast.packedGroup 6 0x1e4440780bf066a1aba87fc72b1f761bec87f83e0a2171cac6108c11063e0b741f0802b01a2138a87dc0ab21f543fe10d858ea1f70e9c85750f58e56432e7dd8d3aa00f1cac6548cb71f761b14652864916bd0cbe07380e316e900e63b580b1219643d401c8681200e039c19783ef21fd0cbe80390cb007209a4058868100b602143b5830b0e5e1cb481387bb0ec61f1c167832f06661b645565007816200e434090fb21ea432c28a80850ed60c2c80381f303ee07f488382e321fe0fbc397872d0df21b6432e910906622d7c3258bd7205a312a884caa70d424212883c26900b6441616791038f8e1d8c3dd9026a1ff1cbc39686f90db2197487b8c70a00f09a48324039a1f643d4865805b01621454042876b061643fc8119007007231540fb80bf0f221d9c3de910116fe0ad46688c7b0c96098c154510180b607dc05f87910ece1ef43c6875f0eea05ec034800719a2192c154403981621dac05580850a2a432c87a90fb21fe401c01c90232126016c185872f0e5a1be4106853107de03141d58255220240b40ef8bbd17ce0b9c63d82b50db219746688b7f0d8a192c0bb891aa203021483a90b9817e1e443b3879b02c1401e81190b88073408c80381f720ea00e462a500780b60c2c80390188073408c1098ffd020a2f9c81581cd00b60c2c8168bbd0072022c3c087830ebe1d8c3dc87cf055a1a8419c50ffa1f643d4865805b0162145404280ab0ed60c2c39782df20ba43fc17d82b519a22dfc36280e3203207cc0fb9075205a315287fd05d21f6432c0588515010a02ac3b5872f0e5a1cac37c831f05ba22a40138261207243f483280e718621b6432e8c710d8a192c59c90e516be131404f8afea1fb07dc0fe8c30a1f7432c0588515010a02ac3b590fb18220c7c16e88a9004e0984605903901ce30240fa9064a1f71a0487c508b8f8e422c19c50f98e5e1cb437c86d90cba30b487bc6c50c962d7a87ac0ab215d43761708bb49f4f01147d350cba196326a86bc03300d1432e058876b079e432c62983ef0e5e1cb437c86d90cba32dc36283e92109432e058876b0156432c64a8681181e016428a808506161cbc39680e703ee1b6465b86c520320b8463b82b507562dec0bd891ea197303c02c8515010a0c2c18f82d905ba0b7c0139039186a07f44548c5301ce40643628cb691531bf4298839a815722a4055464f9952194c69b40ab8156193c86590d71951436640d8782a033406419c50d781621cac7dd8ca50c9232da865c0b10156193c395864b21963eec6a750cb816242f6329864b1a8919463958c351886194c7dd8c408c9f085c81280ab0162193c61a864b1895193e05890bd01560f3c328864ea18b03ac656464f8d0243146598585194a193c3a54651816202ac1e7865121961d2a868cd3b0b0a3552867cbc70b0a2f4a865c0ab016242f434090c58e5e1cb439585ab0d421b6459e50bd842e409483d80ab01621dac185872b192a30dc02d8653198a3eec2c290b9198e333428a82010b5602fc3c787910ec61d9c3f887bd054e1cac3298cc51f76331c28a80150d4a133a44cc04d014102ae10b902501621dac185872b01563eec2c28899115232546668c37198e146c04290b900b6161486c49b1936202fa85cc0eb199126c63c887670f7a0ab2454c31f05b20b7414590c49133085c0558585204a02c43b5830b113222a43408b53186a26c46594b538106016c13489c5059e1eec57ec81b0f8d26c6058876b015622a4340872b0df216ac32e8b369153020c10b85850e563eec8128c431952353410082690a3626c48324899810616143958fbb204a0c2c45486c70d8a0ccc44c8c4319523534100805b138a146c81448998e561a046aa8afd00b62d4c44c4afd8a2a35540418afd0ece1ef44e28cb6a167092c2044afd8f2202fc1008c4491531614812830b15fa145434086af101e1d9c3de88a9196641f602d89c491531cbc39686d90e5622a459e89c516a716ac61a4afd810616143958fbb204a0c2c6218ca91a9a016c4e2851b04021ef43b38791017e26c60758d488157085c81280b10ed61cbc39686f90cc6432c05589b10db2263a4d8c30b0e561b1c873833305922cdc04190b7195a34ec62289c50a3241f43de498fa1722d7a055d0cb216e1be43318217204a02c43b5830b0e5e1cb40558c35138a1ee43af87cd0dba311407586c7217902ae39790cb058a26c417d827b0532263c04180ab216e1be433180b10ed61cb436e8afd16a6426c10b902506161cac8728b5f1672299c04990e3013e1aa483c84df01a642ca5a9c0830e56352486d8ca901d61b1c1349065167206cc5334afd8e561a0456f8a65166e2d7c5a981af0d8a18dc4ba8435013e2bf285fcca9172e27140718fb093631be433180b10e5e1cb4867498fa19642dc37c8663042e4094058876b06161cbc396905d131e26c485f82e3219f1b744e150bf81062ee45d78bb1138a039c0fa9028931f1dac05890dd131e26c628785191a75263e82e90cb010642dc37c8663042e4094058876b06161cac85f80c5018e0f844c7825305c617c44d850bfa0ba432c05586f90cc6085c812876b01621cbc39686dd217e270c1718bc7175e2f34363849521ca438c5b449c393861a6c84c49b181062ee45d78bd321ae27124c7c30b0e5626c44c789c30d3642ca865d0b70162) (q (ReplayFast.packedGroup 6 0x297a88fc65d0cbe149435d4a5f8de21be43978c3b05620eb4625863f14da19c452f510d87c2084c89242c78dfa447c88a82c722074094109910c858f447c88182c7224b30ec8238c3107560adc1c9912511a9447e88182c70de21be4397911718760ac4619863f14be0a141d189d2a2070b1c37e911f224630e4163911f187a0b7c395872d2252031406780d3220630cc17082e7186e2ebc16d8321003a31340508745189217c48958a6b066228941258406a2571cb439786dca2070b1c88f82df06d630d461e8c39061221944319103186d44a618482c710ca218c16f82d9186e30d4881c26922060b4a893c6c10d6d447e16f9023222a443c61b8c3b075614c41c9911f11aa30c4892cc0902f62dca887d1150426443c3b18cd6a237344428a8d1e86d709bc16d436984c20b6a163c6fd06d60f3c16383cd06d2446c891d025073d44861d38398a2370b7c3958c3705b60b6401580d306060c6419084e3186a30e46268c4300b60a9c04285150f82201c3ca8c4501d60f6405f42c7858e446c1e891211876447c1588b73186a312c61c805701c6409c3dc88190f9a0cf43648c44a24330cc61d86f10df21cbc31f83a70746276c1428aa0a2370f3c88bd0250ed71bf41cf436b87920f2c1b582c7222e446c3b58b731876447e15b82b518720b84619511b85be30f45c59025183244845e280ed21d2446c0f08bf118be05d48128c1901da43a40f08c5f03ee01640ac879d10221efc88f512185ca0b8c64082b319b1445e3959117187a409460c912318be08240e5902d020a2f145f880d902ee4482891d025183203840bd9120a04b08448125121a23a015c034877510321ee488fd027193d446e395911aa23b1cac0188033178a2fc488dc10503c6072288bc057010644543b5911707c207cc10b821b041a30246248c3101c205ec0ac879d10221e4c05f91198a2e144c28690f51885445e1d38c3a8ed74454398872b042641940e3910f0ec60f843b5808703e2411c66b51158646444e18d80388ed7084c81286fd0ed644461f6839a8ed7084c396876b17820c8c81687630811443e10990250dfa0c9c01c8323221b1d8c1cd500f81de403a5f0c17b02ee2f848168baaa21730dc3408c42a013030c07990089efb3df45b9501f820202aa3f9d023203e0c9c01c83230dfa1cb4397839b042e0f841f187f30a4a43f637086ba8fe7409483d90ff216e43f406b80af01ba03ac66491090a42149c83c8cad179a31146aa8d491a76409c02180a5082616ac3e084e5100e1fcc26451098df2440632f86bea1ff0c141838c94a1fb42dc19b87d1102e1ef487e9027193543f685b8c95198a0ab43268cd0a12701646669093040a058287dc413002d407e8118327203e00e4191853107261d8c06881f30426086c35f86bb20f61b0439586f9181e32546298cb30cbe016418280e71f7640642898ca8a1f3145c2898334a0cb041481c501fa1f243dc19185312046407c191830700b61be43b180d104361afc35d86c10426197c83d846b20ca406485f851319994196191830700b609a483285070d7e1aec32386c11f62271287cd0f7064607cc3b150f7864e00e286ed0fd181207d460550d783e631540fa81f7186e40946084c7b98f643745de50bf8e56331c7dd8cc4a1770c7c16e826120c942e61f1833ca15f09a432982aea133205c3de507598222f9c5bf900782ee056263dc2e705c631ea6a2c7af1387205c3bc498f8e562e5c7dd8b92901f016c86b476782f608aa19acca91f763292055c059217100e6058872b0df21dac18580ab00720cd46548c0f218a3eec02c8663194a1464857880f192a020c3b38c530a62034c2718029207230d40fe810121711d9e041851900b20c2c397872d03ee1b6465b86c50c92263c80c433581561bf419a839a8ebf03ac05f433580b60cd401c80ab01621dac185872f0e5a1be41d5875f056a1b6432e876718422e5c6a786c50c96246c0bd8c650a620c7c663898f217d1d9e15a827b0e563eec85e876713860a5484d8a67142a323e1b183788ecf1cac7dd90bd101e41e418587670d8a439c1648cd08ecf0eac02d88a51236263c3548b7f198a3044668910102ee126c62a8be721c2083429883ef177a031485d475f866a00e4055876b01621cbc39686f90db219743af8c85191e203c362864b05f631ec4c789c28ebf1be4378872f0c7e0af41d587670ebe203c17d8d450d8a1a6466882e11385351684c82e105ce33145de8cd10ca603b40218b55014a18bc27b8cc2901f1cac18f82dd0056138c0688763874e0f823afc26300b60c2c397864f1a9e1d8c15489c30d8a1ee417d875f063e1f34454833901ce31923b3c05f0e563eec6a787630d8a192c84c8b5520ba18bc07680431a4612c403e476385be0b848118cc6866b02ac058876b066a43e460743358ed600e4058872b0df21d9c7dd8663066a1cbc39686d9200d0cd637c872b01621dac01c90fb01560cd402c87671f76198c041830b04d2409c3dd87630f8e0b3c397872d0db2442487b83311a8a194c5af47678e5e1cb437c8ca90db2197487b8d4e866b02c48858335198e32a418f82dd11520f841308c6503e6086c10980e71a9a310c28d808120c90cd602c80b106161cac37c8fbb0cc643fc069831f09c6325466280290a32194c81c8aa711460ab483a87bd0ece) (ReplayFast.packedGroup 6 0x15c3958bdb184216ac3408a510e821d141e28c191152302c07080bf0f1e206c3f884cf082a105c3774bdba2e64524604808103e6034402b872b1f76137c2718c1f09ca00a400f840b0836194c60e8037091e11bc3f187e50fce206440d88170fba1d843c8843b002e02fc2b180ff01c203645ed8c0b175a305c0cc81e5029945e610c821b0ed530b63258c2ca2e7033c130826905ba30428b8c72b0a2a14648a3516585ba315284fc6970071424684881572292033c8b8909f187a22a4618509fa2e2459484f9172a2ef1214243806ca2eb192c68d517390e204040f9805722ea45cc153517581a2033c183830d062a33646608d1f22ea0b6284fd1652122055c06880cf1152427c183830d062a316462a8c73204645d61a786baa2e71f04403879f02c145c60ab86fd22db0f3c1cf516784d20f0c16f82cca13f04040f9805702c21e7440887bf213d45968488157019e1bf462988a9073d458e02b9164a2c30c4c4d943db87860f6a8afc9c30fa140de81b806e90e3033c130826910e144ae02b806ea12305ec0708157229207cc02b9161212230d4040912b0f321e7440c88110eea1e4c8af80bf22c631dc8b2c03500d1458e07080c300ae01a40178031177222640508c9905ea43fa8afc6fd21f2457a848c17b01c245240f9916f22c630e48488c3305e2459461b509182f603848a481f301a2033c02b82631366424418a8807189a1f048b6516383e645bc8b1817b01c2015c895879910321dd48b38bc1006201a28b7c17b01c20c1c4d9516780ae05ec0f9912b0f3a20443df879910321dd407080d1019e459c4d98069062a001c01a916922db0aac8b5c6470d7d45a666982f11925459e0bd81f301c2459618689b2a2c34584398821d229207b48b1c05702f607cc8b1912b0f3220643ba879d10221efc0bd80e103e603440678057136601a4183830d062a001c01a905705560bcc32386bf19a5458e0bd80e1229207cc06789b3060e0c3461c82f3186d4586398821d229207b40e6817b01c2055c0f980d100ae1cac61a8081020244ac3cc879b1032205c3ba87a7037245846548fbb09be13dc6528cad1946125401b806aa2c31bf42d5915f9966457610d839ea2b70c3c1828cd8a2b303848abc0e518d143e639590f8a2ab0c5c669515387ca0cf28a8c48f08dd453e2fc8542a13f033c81382a7213e31524d9c0572122201c3e082a70022001c4d9514da13e3332848c0570efa1e7c848514b8a3640328a4d02504261daa8a3cc651f76318a8a2c05702f6057a8a1c2f31759450639585130a2e30847dd8c1ea27f144c05f5049802e02fc8248760a27b201c3e5505798fe415c65e513b863a1afa89cd13918990bc613782f0a2730f0c66947e1902e1f8289bc26f05f944d63ed87ec85e70bcc16c5133a1e202fa7c1c0bf0a863e0c3c65131863a1b5a897ccbd07863362178c2f105b5447e37c911ea25b270c3c2512b82020562894c3c305994496109910f86360f82886c0830599441e7fe810503e1441610481f0a2070f441f3508186320b7281dc05701c207dc1158159202b421c3d74be18e56071c3988ffd020a07c4043902517c22f6c0c08c0a8f171f6c3c547898f96201c3c4489981e20bdc44c4fb1a08e30e27d6c24303d52f7605f901500d52ab62a4859b0ad92a9e3ca80be954330f48128c1894bf409461d476386c60dea163c763222e0b1a46ac5250b1d22fe396872f21f921c616e8cc08bc71f147d68336858f178c45f8c390ec630f418482c70dfa30d41cb805b074e23541908c4d18720c2452f83d107b23114438908094bf313461c872d0e5e311436e86c714d5265e1b183cc91ab016c61b907b04d244122f1c8bf0ec61cb42f18865874e100a2f1cc3500b622fc61c8763187a0c24163872b0e5e265c2f18c3114be29444c888650d5a30ec3e087bd07460eac403881713a623543b687c905a230dc16e802b04c209bc18080ef04aa079404f8bdd09c228fc09181191886130c00b4a5f8ec630d445f8c39187a0b1c52f80eb1889297e18483d114bd1ab602d86ac94bf016c19b87d1102e1ef4356d027054e427c61b45e38ec61dac61a805b117e30e461e8309058e1cac0fc83e501ce21c4549833720361f4428385e3102e31243de8585055a44243568c4c932f1d8c3b58997041630c24cbc1f3186a016c45f8c390ec630f418482c70e561bf41f280e710e22a4c80d839f0bc608646244763917e0b1c88a8039221e30e461a805b060e1d8c1f08ff301a2083432386bb18620ab436080e71f611d8e45f82c7221e30e461a830700b61fcc82e8039222a1cb41f187631fee0634204820d01aa14846218c45010a03ac8838337186e1f4416e881704c240ea3b1cc35060e016c88a872b0ec614c406881f3043630c48848c4901ce3eec62180850a26406a45fc2c70dfa265c88a9103117d27261f68c3a917f0b1c4cb9115117e0d2c1ac9023139230dc61a830d16a6191c35086b7016122fe1638997208e30c488a86f10dfa1be439783e1042e30241cd83ab05620adc1d68b73189618fc0bd8913117e24841a78671123d265e52f9117187a0f4488b86fd072e265c62549bd874e0e5a4cbc6f90de20ac4397863f137a265c550834f06822ab4332911f154d26f61a583bb06b227244de86711395297e4c8834f06960d04535910d222e)))) (q (q (ReplayFast.packedGroup 6 0x35420d91a70a09467e2d582010102015c6a480e50a1a02fc3c888170f7a467c8d4c6bf0c8e2714654519f810216ac6a480e50402015c28680bf0f22205c3f3878f10361f1c3d2878d10321fdc3ba80c70a4a34dc24a8bdb059a464c0db9195802611b25edc05717b5464e0e687310e5e0b7c8c980a1014e013c27d51939a9214345e480890bba14f287dc5ab040202040da91a120a3464c85f41b59a92331c28682dd232209848cf418d836606bc0da818d20a2465419190fb1a2d465661487b521f6345c1f083e3207631b42988d02a2af1b0419e5051a2ae020439591950a42138c20591a906060c8c6899051230946a639791950e56148426f873109c6106c28280250f6a03548d3c0f1117d46568ab85ab031a06d40d787b52302344419183e107c640ec632853119f5455e2d5872b0786465401180250196033416e9156831b06d40d9818d21f641dc68b51a59aaa020428491a5199a0c3483851a59aaa142404082d921760d2c67450fb81020f0c666832123420b746598d4d04c209bc1898c8b006a355402b80e50a12307405f86470f1e1afc40d85250ec243ec6a0418d80c246548d2918506461ed41f083930b561cc4395872f2346148426f84e301aa1aec20d835d031a14128d2c5ab00c2465439591a30a42138c20591a506060c8c8cb8d12a34b1cbc2d591a30e56148426f873109c6106c28280610f6a1cb435d80d501e21b828d1cd11072633ea8cac5ab036602041e1919523060c8416e8261233e468619082dd00561cac29084e2a33f015c69b8d4919521494072850d0626467635f919b8c8e30728cac3c30366464e8c985170b5602043da87310e561cbc8c8852109be138c015840b083614148ca80ef232e03541908cc8a323015c6638d49064203948c851938a2e16ac04087b50e621cac39791930a42137c271802b0816106c2829195232e33248ccc32105b9465e040905181ca1254828519586060c2406a82dd01e232f28c9c05718ca331c6a480e10642464616e8495195209bc1898c8522fb02fc01a917ca31f083c10586fb0b111d063a086eea31b143c87a518b9832308426384cea3131e5c05f51878e8a3532135c68104d5460661485ab184145568aa9180a0171cac80551858e56343c68b8fbb0b5634428c1d0bf0b5633328c0ccc10622347a8bfc0bf22fb1e3440c877500d945ee02780a0a2f3015c0bd815aa2ef0b1c8858c4c899f1a042675155861e45528b9c0bf0f1a20643ba805722cb00dc247806ca2b314642858d5ca2af138c66351518bf23e0a135c2d30e8616b413544c7861e0f0c0098015037a131c169514d8936430e02b90c2a2931dcc239514788da123c69a50f9a03e3042136cfbb1a9909ae136826b0ddd40ee0bd903aa1b7436c6a385111aa140a61708cc0982f1e3405f4bdb800e01b24c3c3e50786261a3dacbdb041640a462980e1229230d40408c1703e6015c8bc8cb321f202fc3c688190fee034406787b50d761b0465b8cad0bf212b42a15029982e034406787b50d7e191c5ed820b22f2452402b9029189231b404080e1228e034406786bf0e561be432f8d551f7614246a6514783e602fc3c888170f7a033c60e89c5229940a660b80d1019e1ed435f864717b6082c8a481f300ae1cac8148c3101c244648a182dd005609842718c1d010a310a8a1d07b186e42461348c1ca053305c06880cf0f6a1afc3238bdb041607cc02b872b010240a48489157183a144c28b9146a123033c130826922c940a60408c1701a2033c3da86bf0c8e07cc02b872b0df2038432f846b1f7640a4130826905ba42fc28989b0a053307428690178a263522808c0bf07ca405c19e500d8786293260bc0d1019e1ed435d8bdb042e40341898307061a330460b8cd8a01b034406787b50d762f6c10b8c9f061e0c2464a8c99182f0d3c16c47b597b6085c3da887190e20c5418b8c9e90e332e41898d1e8f6b305c5ed820b042e45e48a481f3019e015c4388cb9189a31cc68f8d6d201a020405f878d10321dd43da901119a60b7416c826104de0b7c6498035183a01b414486691ae140468a48c4d010207cc02b900d017e1e3c40d87c70f4a0344061872b078609a416682df202206dc0dd80130b5635447dd84e31a8e106c69a848f20a23572438cc1717b6085c8bc91490e5621c46598d17189240a466683c32122145428c9095a12a3532848d029199a09a48a48c49010207cc06880570e5602fc3c787911036205c3e387e705a61a046a68fbb09c63504205841b0ca645446965029a292312404081f301a2033c06480570e560b74015826104de138c6458d4d006a145460e80bf0c8e194c3c68d41103240a2438cc1717b6085c84888710e8a327a438d143042e1d1443851438a3607cc8a0c057010240ca848cbdb042e45243a28c3ca0531dd48bb4c2d8ca6454260bcbdb041645625edd179212245240f980cf00ae30246078c29010245cc8a08bdb1822305c6178315185a307407180d92286305260bd091229230248bc8c2901a2033c5ed8c11181e0b648a09173010207cc02b86bf0d76191c60b8c1d060e0d3c60a4c1da0520aa25edd09122f230a48a08c0f22e64524604808103e603440678057061a2f6c61786bf0c8e0aa43e088070f2a02fc60bc0e518492f6e8488c0f061a45e461491412292302404081f3019e) (q (ReplayFast.packedGroup 6 0xc7c8118cb305ba0f8416f831504c20f8c15387c10f72201c40c87950f9a02fc19b81f519d2411c6365093831a06c46b68515010207fc02b8317017e1e3c40d87c71966424c6668681078609a41695093836232cc0c68d6d0a2a02040ff8057062e02fc8498ce9230b46143628d6a8cff19fc37751a38ca611d28c2c317017e1e4440b87bd2032444e16f82db04c20a9a849c78f10361d843c688190f0206c4040805706320bcc16c82dd17a60b7c1308031098746c404584c3035b06b400b4c2d8c9235622a0c6c91ae106c60d8818d0a82424c61680e301ca344c18d8ce2985b06340d8854121261cac06984e30836102c181914b0402020402b80bf0f22205c3f39113031a347c02b9185193e30b468650938e56034c271841b08160c0c7dd914b0402020402b9093017e03948a3c7451ab9424e3a28791102e1f9c8a58057228e351a2a0d0930a82439607080e301ca344c6718f87a08e31a22a0c541031a424c39581b11f763e1c872914b0102080468f831100ae02fc3c888170f7a42bc01c8c9ea1cb00e46874f87831a452c04082010a82424c68f831100ae02fc3c888170f7a1f9c3c688190fee1cac0d88fbb21ca1cac7dd87b51f0e465e68783e107da33e2872d0e51a75460e3da90d5993e43541f050e58622015c8578caca12706340d88541040202043a2909301ca3572849c30f2296015c05f878d0f22206440b87f70fce1cac7dd8d47229635747c3c057092a1cac2ee846d0a7a102c27284e08a8306347c38d1f0362452c10080810e56424c2a080d306060c7c18c84e3230a327c66c841b0ca6038c8d18d0c8a83424c0c68f871a3e06c43da91b30a8221c4185831507c2326486ac3ed1935150639582dd0056138427282d905be3eec37c86632296080404080570e5a1cbc05f878d10321e043fb91b1235e0bcc04f86dd0bba25d48728541195a194c69d49758d361a8487381af12e9347e0588d1ea1273e1c0c6914b0402020402b8cd3192a330418a9183236643548495183831a334c64a8315230606c439580d309c6102c8cb50938f36424c6088393197d3e1e7c380d3060646d418c91b901c6039467151b9831a1cac0d88fbb09c6106c8a582010102015c05f878d10321dd43a29164a36f194c4d8516580ae351c8b28d34a36b06c43958f8701a6138c20583032306465e8cb8cc89f0f3e1c8d9c0e301b203946648ce305e62f327c3c18d079e21c40d8914b0402020402b80bf0f1a20643c087451f0d46c6018808ea35f2f345dc8bc7092a46ae32990c29f0f02043da872b19a60b6416e82df005609bc2708c9309ca3e1c01a808f17b134b63258d4e836306342d581b11a5a445468841b18b563524072818d1aa2452c100808100ae06c46638311017e1e4440b87bd212332a402b90269a5b16ac0dac7451aa106c60c685ab1aa2452c100808100ae0b746548261062a40ca0c6c72b036a06347dd852109be138c6a084e50816106c6968037091e3554040805701ca142c0d883030646345c0ff917e8363142c07286bb0d7e1b04323853f1f0a46a20c6c1b51a9a020402b8d5501ca14240c6830306460c846598d17199a07fc838418d836a355407287b500ae063435d86c10362333484880b903fe07d468b8c6d07c2411c1f18ce919663ebe19e8faf204d424635f8647036a353428480e50102015c659830d212141fe2848057082641fa8d4c05720ff125423741b18d761ed4396872f05b20b7401180d506aa1b820c6c1b51a9a355406385251a82104c24a91a91a2e06c4666818d20ef41dc83f5157a04e1ee43b782d19032191c3e691570d6d06363da83e1092a06d46a684130a1203940c6808100ae46ac23786470d6e1b04168830519d246b61f68d0285a3142405f878d0f1e206440d87f70f8e0b428d5cd4d0a12039404080570fce205c3c880bf061a32ca0d8c7b507c23554072808100ae0b74659826104de322c01a806d0eea20643ae8017036246928d4c1b50a4a350424a8413018e1424072818d0102015c0ff90fb199a0c3c05f878d0f1e1e4440c881b102e1fdc3e387e708de191c35b86c105a314fc27284c509ce13a41688d2d17a645ce16f90eea1f7015c16e8cb304de0c4c8be8c8a9a63126c2478d30a0a3038c06c8bc097b7038c28b864d229906d60da83230606034c2d5872b17b646146888d1309c6102c8cb4bdb836a0c7418180d30b56080404080570e562f6c8288fbb09be138c272840b083643ec32386b50d8246a46718d3b1a4e038c28b9172a3530804040805701ca14348cb80bf1a421e342508819234f1fdc29f50fb8402020487d8ce31a76349c07185172347123c86150fb8402020402b80e50a1a465c8488ca4a0a3015c6a48ca901ca14348384bdb836a0c8406585ab040241420dac7b50e621cac39790fb17b643ec35d81b50b561ed468883e123261cb48cfc72f0dc1464e7e383ed1fed43ee0da85ab0df6149429091a30b1d06d63da87310e561cbc0da852117b7137c2718025234d06d60da830f233e16ac100818d0102015c8c08d490202039428680bf0f1a1e3c3c888191036205c3ba87f70f4a1f1c3de81b72352352407280c70a4a34dc24a8bdb23260b320dac5ab0402020439581b521f6148401284e2930f0b8c4c3519f80c206343da87310e561cbc87d830f233e148426f84e3234f) (ReplayFast.packedGroup 6 0x1be43318a3d05b20b7c26181b3185a328e32991b3193130b68738a66898728fc04080570986337c5f5c6c7203128fe1858315193128f602b8065197a325432990c8835b10440c685271a3e147c291850701a602043da80570df2198c6168a3f147a06b41798cc1192a411c18a8beb21ae1dca0d6c411178a06b482381f5176128f6398872f010e13a42808a3c947f331c3278d1105b2439c1f0835314cd28f651f86a5147930b6208850701a602043da81b3035e328c61681ad05e633041f083ed197d06b6208818d0a4e347c28f8507177a06b45dc4ca3882206342938d1f0a3e141c6638ca9035b0c540d64c2d8062104c274808d0f0a205c3f38ca28823063420880e5185a4762876d0d1073d358e2918d3a985b104406c80e5179a038c6718d4b0786019439586f908d630b46418d631aba198c26f8cad09ee194c69884b5146530b60c6851f1859358e2358c830f8b35246ae86810f89352e5e682f31991320e37c9100985b104407280d901c602bc0c6805720ee35246718bcd08260bcc664826b10361f946418c2d08dd320e072849b1ab109ae3e3826a8f8b11ac37c91b919591046641830f0786352c6b191db0e56063428f84e308363eec69087b50be217cc20584df09ca12fc2ed8081194a43b434b90f504d200dc02b84a100da1dd43bb87791032206c40b87b90f8a1f7c3fc82a905a610f42a2861b0cca1042876c4bf21d9476e6b1818d1a96320c2858d278e56147c271841b061e015c6568d27006e123c036877510321ee481351c1894214f26b1cd4b0e56063428f84e308363eec3da85f109be13942058c83061e02040ff8057017e1e3440c87f70f22205c3f38d630be643d469f84ab0a79358e02b8d3108d9352e64181ff031a358c8e091db1a6e16146108d4b02fe308418789b31951476e0c68d63238214248ecc3cf0dfa475e8e58d3a9a8b0f94512406f80de35141184d639ac6475a8e8c05723a204040ad817f1acd475e0c68c83061e02040ff8057017e1e4440b87bd0f36409c8d151d5a1a230928e9c057233547466a38585185d407e0ff8081203d473e0318bb4a33b015c8ce51cd8a46149c6a351c98932352a8c6c05722b30024036426b87860c3c040826aa22701340544d6399060c3c04081ff00ae02fc3c888170f7a358c65489c50c9a353a6b1cc83061e02040ff8057017e1e4440b87e70f1e206c3e387a5098e11b424d84991ac5440618e9100a0ef149c6ae4ca380ae444a641c1ff031a020464184bf194641dc8d0915921db46348055077897e42fc661c50b1991328e395851f09c6106c205802b1f760f3c02b8cc323420b744388319017e1e343c88819102e1dd43f39165194641dc6524ca380ae11b423a848f0ca6328a661c72b0f6a147c2f885f309c6106c20584df09ca12fc85f8cc321da123c3f188190fee14f46644c83a392320c28785151a91444e24a846ca1db015c876846c9907472418b81ff031a43e40d68c83031a07fc18b808100ae02fc3c888170f36444c8d1c057194a1614607810102b605fc6585113862e015c05f83cf0dfa472c83b4ce780ae339c60a817f02bd41de3c888170f7a1e3440c87cd062e015c66e9113062e0ce43638d3a99070c5c04081ff00ae02fc3c888170f7a1f9c23584c31952193c154801508e9130e0408057017e1e4440b87e70826130c23684991961130e2098057017e1e4440b87e7234506b60408057017e06343da831905e20bcc16c82dd05be008c13081ad176a130c69b4bb58e621cac396852320ee17c2261c78f10361d843c688190f02020402b8c83178e00d426141ad8102015c05f878f10361d843c688190f022ed401a8c8519522ee420981ac990b015c8de4bb58f1e206c3b0878d10321e040408057190a2ed42098031035b06b404550f9862e02040ff8057017e1e4440b87e7198e32545f58cc50b0a43e25f5c05717d547260c69093079e1bf46a891c921b6472e2c2839ea3930f3c43881ff0102015c05f8791102e1f9c8b48d470b0a407c6175169882645a48e3c4991acd45a602b846ca1871e4440b87bd19720f3c438805722d2098c15350938f6a149c0ff9093237e430c8e18585235e32546658c11238b05fc4d951c3a38234dc2848d3aa38314442858d48a37f0c241898c98a1871ed4849852703fe020402b80bf0f22205c3f387bd218646ec66290a5064245aa8ddc52703fe02042c290f9235f1cb4397832121f9429602b8ca5198a0c8485250c38a4e015c8c8841308ea11b432384990d7e0c8466550938e56149c2f887310df21cb418e86bf0cbe018c83bc611036303dc06a418d8e5606340d890931f76350486191bb235e345c83b8d6d19660c4428c808100ae09a48dec653183946be8dd808103fe0f0c8d751b38e5a1cbc36386dd0d4a29aa8d7c72b1f7646f46b68d410a320c4402b80bf0f1a20643c888170fce1e3c40d87c70fee35548d791a90c9235aa8d7c3110e56102c00a84e105a6139434d853ea18706340d88d6d0e56424c7dd8d410a3202046668cb3062a194c8d991af1a2e07fc86151b38362333407191b3063233a2861d1bd0e563eec8618d40a37b1cac7dd8d41092a3552849c1b1212646ee0728d54a373198c8dac65314c90bce18c82f2a12706c46a690931a2e06340d88039235b1ed418d91ad07c146be04087b500ae))) (q (ReplayFast.packedGroup 6 0x1e3c40d87f10f4a1e3440c877503fe0634040805722922f5c1e181bb037a0734002806b02e61d043f6c4cf230d1d063da87ed0e82342a5ebc72b1f7628b63c7881b0fe206340408d3521851d0607b90e4882b06343da872b19060c7435d86bf00c63eec360864706aa10543a08cb7192a12b41e1847f14591d060ff818d01021ed402b8313017e1e3c40d87f1098e12b46a784c909d22f5c07880d4898f015c05f878d10321dd40368007183910560ff808100ae00240098415196632dc2568c95098e0c3c05f435585b20d5406a44c7831a02043da80570f1a1e3c40c881b0eea1fdc3d2806b0a86453c0dc81730be6314c0e6841781ee095a20ac01503fe020402b831318390f16294818d0102015c39580d30a0e131c68b8d0f04023eec2928d1110e2347c05f878d0f1e206440d87810f4a1fc46af80090026105420b81bd206e33041e28740a06f0bcc16c8bc505be13a40474d5f899e132466084e905e62f1269ac7451a9a333426482f309d22f4a263c52900ae063481b8507010207fc43880bf098e427c87d84ab0e8a357a263c78f10361f1c3d281ff0102402c86184c71a6943ee3958fbb0f1e206c3f891491a6a1d140ff850701a6063404090fa9a6b1e3c40d87f10f4a07fc28380c7031a020480590c309920f0c27284e709d206ec69a8bd9039a459e02780a2a1f743ec6a684cf199945263c688190eea4632872c3f904a9427e6a087451a8d40de0ff850701a6020429085251a6e329418980bf0f1a1e3c40c881b0f021e943e387f11a42132400484c7201b331417982d9178e0b7c0474d218626031c04084e509ce13a46908bc705e6013c6629167014914a6040805708d6142c24a8529190621c481b8d170402403281bc46b0a52320c43884950a16020402b81ff201b02fc3c888170fce1e2a3f6c72d0e6218340c6872b1ada31cc86185f920191e2e235846d08e6102c20991830c9e3542294c4950a16020402b85291a2e327c100878b1a3e21c432991488f17142c0c6808100ae148468884130f1641fc3268d1a8f171f943f3881b102e1fc43c884c9017e13a41868bc505e63302294c50b08d6020402b81ff0f1621c429480bf0f22205c3f3878f10361e943c688190fee1dd40ff80c7092a142c0c680810f6a015c395846d08e6102c004801309c201ac0de81b909ca05cc1e181cd0a7a430c2f982230ca6095c629478b8a4207fc06984950a16020402b84d9017e0c3c1899191192a104c17982d908da2ee416f87ed09d21e2c8d844d980ae1e3c3c8881b102e1e943f3846d082307fc0c680810026104c0de83c32321063620890e5031906b6398872d0c21063626c9197213e465c0c687b5035a472226cc4d90e5606343da81ad0be2104468f90372366465e20884d91a2540de398872d232e184226cc18d0f6a06b420890371a3e143c26c91c90071136643884d8a3931cac2f887310e5a411c30844d989b20634208808100ae46e668785851832345408081fd02fe40fa81bc1ad031a1cb43978f87206e0c0c87e5037831a10440d68f8709b21cac8d98d0f206e3eec2848d10a3671cb43979159864643f281bc4d9031a104404080571a1e161460c8d1503fa05fc25590369f0f1ed4651cc83063a473a26cc4d91f0e104465180391a25442623591089947136423581ad1945439e05f878d0f22206440b87750fce45642364ca3882244241918d1289b312542858f870e5606343da81ad0be217cc208808100ae440468f8a3f194606cc05f90f509b1328e23586f90cc6328c8735101892a142c02b8f8506060c8c1908cc1193e09a4864846d0816104c8c18d10a1931f8c3f58819100e1fdc3e0854305521b0432386b49f0b142c35d86bf0d82191c7c24f8788d606b4208808100ae320c68f85192192440465887e7102e1e4405f81f5232e3e1c62f5197a08e344a658c51908d6015c658840b0826460c32791c908e5460e39584e2a2030c546564cb18a32015c23684750932194c65850c9882211ac0d68c831a3e1464395818d0f6a17c42f9808100ae125486484d92202194c8c18c9f0622411c05f81f518a5440602b81ad031a1cac3da85f10be610442358c831a3e125486484d90a321be433180812202439a8c1c46b0e56193c32984e3192a00ac84050e78a32439c7c2c4731f0a150a26cc51908d61cac3c687911032205c3fb87e70a7a11b423984e50816136432750c9892a104423581ad1906347c28c86f90cc61cac0c687b50be217cc0408057082611b43f187e71032205c3fb87910a864324880c1b3017e0c0c18a9182a1931b043508c2c835b10440c685230a4e06b468780390f6a034c208818d0a46465c0d6c411031a149c0d68d1300721ed40698411035a344c853c3e107da33fa0d6c18d0a4e1cb439790c90dba104468f81ad0622125428f85230a0e02040d580570df2198c853868121ea02fc0d98a6b985a1a8453550a780ae337c32790a6a1eb1e4440b87e721ab125402b90d4a1af02fc3c888170fce125486ac41308d94326208818d035a147c06987b52192435468883e107da33ea86ac18d0a4e148c37c86630822347c06987b50d02299432990d4a19310440c685271a3e06b4188850701a6020402b81b3017e1e4440b87bd215e460a0d6c18d0a4e1cb439781ad0dba12542088d1f0a3e148c28380d30356) (q (ReplayFast.packedGroup 6 0x194c3b7433f83620b4401c81b105a2130c19f82c50102015c05f846b0df2198c396872f0dba12543f187791966327c65c851f078643d43278c2c8fc70b140d884c30ef21fb464f47798102015c05f878f10361e943c688190eea06340d584c700da194c0028d1f227206f2261c871147e02c219fc72f0362034c0d5849505a21de416c82dd04de0c0416f802b0102015c05f878d0f22206440b87750fee1f9c19f87e3098645a46a847e3892a11ac39584e109ca13dc29f86c722c91de623586f90cc61cb439786dd147a334a19fcc9920ae33c41318c8485a3034c24a81b10f6a015c29382d1017208042088cb319d20f841f1833f22ae333219fc0d305ba0b6413082df20bd0b460d882d1058a0cfc26cd0ff061a326219fc2d10a42020402b80bf0f22205c3de90910102015c86b42d181a61ed426c83e107c6148424a81b10102015c16882dd05b209bc16f8ca319f20c1c6548c77006a01b43ba87791032205c3f187d120fe0cfc323912699f3034c0d8805719be415c2098035196f01b4658c77510321f8c2364ca381a612543da83e107c60b4416c82df00ae02fc3c888170f7a406c638d0ad19310b4602b8cbd192a0c1c05f84c705a21e3226cc52101a612540d8808100ae136463882dd04de2f5c64f8cd919020c1c8be4bd7892a06c40408057237e2f5a26cc521018e034c24a81b10102015c8ad80bf0f1a09b440c86470fee1adc360853f09b213946888cd909d2139c80c8bc522e63432638c5210362020402b8cbd19820c245ebc4d9017d2f0e2928d3a965b149c6aa4b2ba02a08c23c5c1bd000a01b2208c1ff0402345a136c791102e1f9c3c7881b0f4a41fc8d484111a2106c63da86fd03620c6c1f083ed073609b42838b2b165a320c2c2878a965b02c48a5851921a12cae283850b23921d02136cbc304da06c418d87b507c2411c0c687310e561cb48e4860d17ae314c65985f91656464c35d8b2d0d3602c25ebd04715220c6c3da83e1079e2f5c68f83590d7509b61368bc383620c6c3da90a684db06c418d87b507c20fb47fb9047178609b40fa8a91176a318a136cbc3036209b4058831b0f6a0f841f68c9b06361ed41f083ed1fee2f5c5da8cf897af317482387310e5a18345eb91ac98bb1ed418d83e107da411c62e4bd78102015c18a818d0e5617e459586a513612f0e0d887b506360f841f69047178607d462e4bc384da06c4058831b0f6a0f841f68c9b0102015c18a91b684db1ed40d8831b07c20fb467f81b1208e149c548852506361ed41f083ed04da33e2548c20103ea31b2136c1b106361ed41f083ed1936149c0d8831b0f6a0f841f6826d1a05133e186902684db06c4290831b0f6a0f841f6808104da0c345488cfb0826133c83f4a918c8e193435b835305b23342267c31b0f6a0f841f6818d01021f9440d87f1099213a465f82f3178509b624a8057017e1e343c88819102e1fdc3f387bd04da46a400a82ae84db411c18d86470c9a1adc63886c1229d06c60d88d1303621ed437e84cf0a0e09b465191d70a323572136c72b0f16452c6b685190a2a09b484f478b8a0e1cac6418fbb202e3552267c4cf03622a440ff808100ae1ed46518871017e1e4440b87e70f361e2c65885db203e47523c5c05723a2471c3c54a91831a1cac37c80d30a46149c28f90771ac632b46a486630ca62cdc527868107a21a6c87c8a9116720d4c16c44cf83fe02040d884cf17ae1ed4641831d0d76018c1aa8cad19920c4c134919c899f06c42678bd7a28e3552267c1ff0362020402b85210a4a35246568d3b08260c4c05f8791102e1f9c23a83c58c9a35620d8c3c50362141c285850f0a123e1c80541b18362327c1e2818d01021ed402b872b099e17c47c385f310e2347c8dc872b0df211ac24a85290ca6198c3f18b3710321a6c3fb8542899f063404085230a4e147c6878d1f1a22194c209907f1abe1f9420ac81b0fe106c61e287b50362141c285850f0a12328c80541b183fe0f140c680810f6a015c398872b0e5a10542f88ca310e202fc3c787911036205c3d287c70fe21f9c3cd8529099e47440318fbb0b0a407c8c58611036243e25e3c31901a9133e39587b5194602040ff8057017e1e4440b87e70a521e3c40d87f10f1a20643fb87750be217cc6a38d3f095614f427284cf09be34da267c18d0102463427484cf178e0bcc662452980ae12543c5441583fe0f1404080570a46149c28f8871017e1e4440b87e7082a329486a8ca8882b02040ff8057017e1e3c40d87f10f8e1e3440c87810a3e148c069818d082a12548e68d371a42133426486810012403220ac08103fe015c05f878f10361fc43e3878d10321dd429385230a3e063420a8d371a4246342644415810207fc02b80bf0f22205c3f3878f10361e940c68415078646540de4415810207fc02b80bf2356430a1e2c18d0102015c3958529078a1d0420a8d17193e343c10080631f76344465b88711a3e02fc3c6878f1032206c3ba87f11abe102c00a918d090e2f5a65bc7b5063a1aec35f83550c8e346c66084ad061a131a3a0c72b0a1a142484a4415878a14a420a8871213e1d04516ccb30fdb1d1465c41b1863206c23a0c72b1f7602040ff8057017e1e3c40d87f1031a1d042558cb7145a1fb46b34cb7890e018c04081ff00ae102c00a8bd7a33612123a0c72b1f76) (ReplayFast.packedGroup 6 0x41d2527c0e50a0e034c0c682c700ae1cac6208c4d1f76442c62182f105e60b640428c33175e0b7c05f803509d243c40474a3f8e82445c0c68c4d062e12540728507058e30d43298a3f221628f628f8a3c947f063402b82f321c22eba51ec18d189a1d146244741831a1ed4398872b063a2f5c3a08c3d1a2640ac0e58021020a28fc0c68aa1187a1cac3da81cb020a2fc40bb911d00ae141c29085251a22343c2098a3c8e830c740c687b50e621cac5278c5d149e0c743da8b3d190632140318bb50e81321618e8a4f0d761afc3238bd7031a1ed402b86fd1906018c5da8355067e0e7c8128c350626450a59ec46b1905293e0c686fb0a4e149459e8a4f18ef31dc6224b3d831a149c19f85250a0e2f5c18e80570fe2020c18780bf0f1a20643ba8b3c98ef40942c74a4f831a149c19f85210a0e2f5c18e87b50e5631dc654877318860c4c0418a4e98ef0634293833f0a0e0c743da872b18ee072c01382dd190a0c3c651c313192932162098085092a2f5c02b904e98ef0634293833f0a0e2f5c61a8313036231c63268c4a98bb31145fed02b039600840828a3f947e03525ebc18d0f6a038406c80e518d22f348168c449787401c5fe4b3d831a1ed402b872b188240940e58c1f020a2fdc019817700d12cb68038bf8949f40940e58c2101f602aa51fc0f101ee07c251ec495196201aa42fd0530ee90f160c687b50e5630f41e28cc08fe306343da872b18820f146624773831a1ed43958c43198e0f1685881ca867f080c1038c29204a31220d8c057010a1dcc83f418d8362038c0728ce3031a06c40708c5c84db327c68f872b0df2198c6878653166d06360c681b101c60364072826d0e561be46718d131aba352c1e18a510d021a946a48a4f1f76198a136c1b101ca036407180d7031a1ed43958ce31a26352c18e83c310be03542928bc30e561be465683c50cbe293a0d8c1b104da0cfc01c47e380ae3eba19fc1b1067e09b428391b28a530f9450f426d8a520cfc136872b0dfa344c3f18d3b1f76352428990ec8fc70cfc13685110a2e35246938d548a5314a43f147ed87560e5a3f1c33f04da1cac6ae85190a2a34ec7dd8d488c9f428c6784529867e06c41b48cc1198642fc25f8513212633321b4c507235d0cfe0d88369007209b4656833f0a520c143da836906460f841f1826d0102015c81387c10f72201c40c87950f9a02fc19e82010d822cb435d452986d20c8c19f826d0f6a0f841f180571992408c16e8cad05be0984183905e86d309b4689852904da193c040805706d221c405f8791102e1e6c3f68cb923461f8a3f6c26d0c9e020402b836910e206c40c6872d0e5e1b746ae89b10c8e1a843bc452984da0da40d8818d0a511f9e16d82df20311f8e3a28cb28a531be423586630e561cb43978cad0dba3574329852916710da6136864f0102015c0d8836922b602fc3c888170f7a409c656464f83fe344a1b4c26d195a3324689831306420b740ff826122810cfe0d88ce304db06c4396872f04da141c285850f0a12402c8d986e10a161d0437e91cb0a12142c287900b0a0e1ad419ac6f90cbd0b4639590a084db06c41688039067e06c4396872f05a21b74136818d0fc60da40ff81fd066a10421b4c2d110e20cfc0d8872d0e5e1b74136818d0102015c3f38d1f193e193c363878b0c8e406460e82df06d11f9e16888710102015c05f878d10321f3419f81b10e5a1cbc36e818d0e561f9c3638a5307a20cf23f3c2d110e2020402b80bf0f1a20643ba8cb90fce01b42558d668fcf001c8a0464f8e56347c6878cc10d8e3eec32747e38df2351c331878a867f06c4168826d0102015c66c8cdd19e207fc18b80bf0f22205c3cd833f099b1d14674433f8b0a339a168c26d05a206c419f91b30102015c2938525194a35041838201217602fc8378cc4867f337429291b285a309b416881ff03fa104468783358b0a3062168c26d05a21f9c0d8818d0102015c39583351a1e327c7dd91af060e344466080bf04d21e3c8e9881b0d7e1ad43d287f1018a1b0480c82df05c60b845e28c81009a029405084e5039a133416481ba866b06c4396872f0dc2020402b826d05a20c2405f878f10361fc43d2878d10321dd43f3818d0e561ad43f183c3067e06f45298013002214d48e984c906691f8e13682d10fce1aec19087e3095a33423f3c08100ae034c2938525082232946878313017e1e4440b87bd0fce191c35b86c120320b7c16c902719891f9e6528057138a4292168c1b101021cb43978cd919ba07fc29291af197a32648df826923a61b8435a426d8362063439586f90e5a1cbc235826d0dba0b4405886630f161de464c86530a531a6c59b42d183621cb4397826d0dba0b44235818d0102015c37c88710cc614a405f81ff1a3e1e2c66c45298f22205c3f385288f171b1c3bc426d85a206c4396872f22b20b443da872b04da07fc20885f10be64402136c4950362020402b826d22b6439a136c1b10f1609b48df8307193d09b616884950102015c05f87e323420c848b5826c8fc7020402b80bf0f22205c3de878d10321dd464a806d000e0a9a3c5c1b119b232f48d08bd68c9f34443408b3c867f063404080570f150b4624a846b0362063437c872d0e5e0b4436e866309860cfc0ff8d1f0ef21b1c3278cd88ef31cac59e86a51671193e02b8c9918e2))))) (q (q (q (ReplayFast.packedGroup 6 0xb46168830f061a327a168cca31981063629290b70a4e141c83d80bf05a20632356cb73056e30ea168c5070a4a42dc05f8791102e1ef418e82d10d5a30d2168c6fd05a20e5a26cc4d905990b462838525216e02fc3c888170f7a1e3c40d87a50a4e02dc16883c309b20adc1538b7a89b3004413481bd195216ac65943c5a23e1ada168c0b7056e2e2a0c6c7931022200c2838cc7186e33246668c550b56056e2fc85e4816f056c3da872b016e0b4481281cb0052138c069851f07c222a41f1818c85a3136405bc0b705a2056c01c815b0f6a4094168832307c222a41f1818d0a4e46ca0c6c72b0f6a072c07d902b039a40941e2818d20760814636418d981607ec61440b785a20f1405680b902b606343da8057186a30e405b9023063e0b7416f83e104c2419a05bc18d18860f1405680b902b61ed451f8c3706460f841f187e3016e1b043e086bb0d6e201c29286470fd6311483f8c408987149c64143c597ae0f143da872b05a21e0c0e5802909c6034c283852109861d023c1c3c509b30b440ad818d186a30e4183879d00710f160ad86fd078a136481288d50ee7444489244d981c603840ad818d1f6230c21e2c15b0f6a1cac37e83c506060f841f18773204a40ac0e588a90736073401380fb07da0b7426c87f08ee7056c3da830307c2063461a8307139230e21e2c2d102b600e41e2850702b60b448d943c582b60f1488a87418e561ed40e580fb004e40ac0e6902502b6015c1f088a905ba0f8c5f087f1010602fc3c687911032205c3d6879b0456056460543c585a2063461c8c43186a0f142848c44878b0634621808502b6015c05f90bb0f2241b461b42d182b606343da86fd06360f841f68a5f0735056e0c687b500ae1cac3a082d1187a3364550902503962354013802901f604140ad8d111f76138c2708d0f01a6141c290851f09ca0f1416e91551a3e345c04182050ee602fa0adc2d1193e02140c682d1154230f439587b5039604145f88177205607343a088d5223a203c3bb881b0f06056c0fb8c5f1a2640b45e284e90119056e3a082d1031a2a8461e872b0f6a072c0828bf102ee2354407877510321e6407d805702b51dce02b878d0f22206440b87f70f361dcc5e18c248ee71254328c6c70a7d0b4639587731f76063402b82d1015a02ec19f851f23063fd4205841b204a30fc6208d31006e32da168c741237e1cac3b98fbb097e06343da865105a2310465280e3204a072c0828a4e8ca31d043b9872b1f761ed437d8651204a072c01487b989c6147c2c74651a37e1e7425f818d00ae313461c8c350ca214640718a3d2306106c61f848f098e1dbc00682a88f3b1cac7dd818d0f6a015c29091a1230600a420d8ffd187e30e46208c35186e00dc24780e300da1dd440c87b918e227123b9c77310e21d043ce9117031a313451f8c391886310461a80850a2a1f9c101833f0b0a30223f3c0e3031a0b1c02b80bf0f22205c3de89b1054e1a6413087e6976b0f941154b3d99be32f43408cf08f3b1d043b98871222e11ac37c866321b60634396872f189a310c61a86530f3a1b74596c3d918591e763298085031a30e4071914d18951dce3b987410f3a445c5964a4f983e293c5fb4b2da37e063461c8c43188230d40718b2d0b0a3024623820323892cb60c691af186e021461c80e300ae0cfc624911920e11e76235879d204a3fd2527c177136523563da80e101c642ac828479d8ee6063462184130a221d040c68c390612038c61a9109064230dc134879d188e1cac3da85f10be6063402b849908da4324622479d831a30d40428309067e31245ed8c4a8ee71d042938773204a1bec46a4773831a149c19f8bd70a4a141c02b8c39188631146208309010a435a3a0c18d058e1ed402b872b0e821dcc61e8aa11a3e072c88e8029020a2fc40bb879d01060c443408d111f76138c68785070a3e2f5c6898d17092a08145ee479d8ee60f1418c8cc08ee71dcc0c687b50e562cb43ce8fbb09c6310401481ca8f3b2cb43a088710ee6063416387b500ae1cac5da90250396293c07d810506322cf45f38681195230845fc826902ee05743ce88110f7e34b41574be7a04a331c608820317cd2cf602b8c2f19a632e4101903516792f9e39587b50396041407d9025031a0b1c02b80850a2a1a045f38c1102ee05643ce88110f2602fc07080d918aa40b45de4bb5831a1ed46208a3f00c60c6416c834d01a92cb63a088710ee606343da80570e562cb425f84e3005600a42058ffd189a30d4328851908ea1fac40387c12102063402b89c5186d2cb63a088710dfa448c23590db031a015c6268c35188628fc329841305e211d461987eb04c6201c3e082a8949f1cc43958bfc947f06348bb47f1982240ec62a4773831a1fc4527833f01a61d043da872b10e228fc62290250396009c07d810505ba432c5eb8772949f034c0c682c70f6a1cac83b851f188a35240e58681004e0b746644a3f88d61fc40c686fb18ed1fc60c68a3f0fe20cfc3a08871149d1fc606980cd031a0b1c3da91cd176a147c3f886811a6d293e072850701a61ed402b872b149e40940e5802701f6041416e8773097e3eec85f8c1f17ee020c0bb903e8ee7141c0c682c700ae1dcc04180bf0f22205c3cd8b3d0d022cb46104b3d80ae30bc8038c068ee7141c069805700ca1dcc04280bf2106) (ReplayFast.packedGroup 6 0x44bc678886314a21d141358ce910360e7c3dd8585215e3372136c18d0e5e09b419082d905ba008c137830106d203bc3c1918f06d11e66105820f0b111e0e06a852b8a4a1be4396872f0dc21e621b4c26d06420b6416f818d237e07fc040852b1952337c632805b07ca039c1b4901a8a57063413683210a56034445f452b8e5e0c8416c82dd04de0c04130802305be46fc0ff8081016e0da4295852701aa03b446a8b828a571cb420391bf03fe0204398872b0a56235407680d50a4a183485b8871195a314c3c18cb290e302040ff91bf10e21e4440b87bd0e5a1cbc1548647130f1b8435b48d5816e2dec5ba832f00b60f9480d452b8e621cac3968c5919d216ac3068ce30bf22a341e88a4c84db09b406880cf0a561aea3dac219073d1dae6298987177114ae396818d233d1366396818d080e1ed2136c18d237e07fc04080b70e561cbc1368b971952331c02d826907861dac29584d90a4e17c44e282fb056a33ea26cc3c31952016c66f91bf03fe02046a684d910361e3c3ec8d489153067467d47d981d6143405f44d9816e2e5c07980810f4a1f1c26c82df21d2403c0e688d517f114ae6638cdf016e2e5c398872f05fa2f2417180dd059a1f1c40d878f017e3524280850b131634dc29584ed131212c4691476b998e0f0c66f87310e561cb42038c6507ca1dac3958a1f0e621cb46a685dd0c1628823cac793017d14a6398872f05fa07b429483c30f2a1f2c2d58c6d130e2f4a3e5c72b143e26341f282e317611e563958c59178233a40e885ab127114a63958cbd177a315466681d107ca16ac49f43db816e1cac5bf8b8316ea3df41e1852884db0634395872f07b609b464a83c30f2a1f6429385f10f96271417d82b519351f2e64c8c95195a1cc439782fd0a022ee427482e313151e561368c950786063464c87310e561cb42038c5307ca287c2d5876b196509b60c683db237e07fc040872b0e5e016c13687d90a4e17c44548991078609a44e282df05f6268c16682b50f96201c3ca8cff0ebf14243af49c5808603cc02f87310df21cb439790e9014a091427d807d09621b8432f86b493471cbc17d82b519ad26468df81ff010232f46648ccb01d6268a454c5270e5617c42f985db00b646fc398872f05fa14044e283c31152338c5e682e313222634262898a9153016c0ff80810a1227245e08bd101d602fc80f8791175a205c45490ce939314241e180f300b6017c0ff808101be13a405f901f13161e3417182e51032305463f87f70326011c29e848700f927168df81ff010232f45de8cc9199603744d1c509017e46ec3c88cc5102e22a6209849120991f66454804301e6017c398872f0df624dc0ce82b500fa0bec3ec80a491ab03fc0db48a98e621cac39782fd0a0222a41e189a311aa338c6aa82e30b5626324d1c72f05fa1cac5e08bd30b56263463d82b5126f1bf41cb48d58e5613a44c58a3905c616ac67448a98e5e0bf439586fd197a2ef46668cc90b5613a44d18c7b056a0e5a136c18d07b646fc398872b0e5a101c136876b037703b402d81ff01021ed41e1826910e21e3c40d87a50f8e0b3416f90e90fe207340dd81b702024602438c80f19c631a46aa80e7227d203e28480bf01d603a462c47f1808603b4398872f0df643a405290e30fb313ec25885868f6b1cb4398860d0e5632f462a8ccd19921e0e1f285ab0bf22a32136c72d031a101c398872b0e5e14040f6826d0ed7149c356c6110be109b639782fd0e621cac396860d0d5a0f0c13685ab127228e45268a1f131a02241128bb08d5b1cb4398860d197a2ef462a8ccd199213a41f285f914f90f6e8df81ff010202dc5bd8b9b16fe2e0c02d80eb0a120f0c13480bf0f1e1e4c40d88110f4a1f1c3ec82cd05be0b8c1708b6916ee01341ed900f01de2db405080ff039a06da1edc1ff016e2dd41f283da86ab16ac3a287b4831b1bf40c6839e85a3016c4d8426d97a631b46aa81d109d224da0c6c171031a02dc356418d831a02dc3c1418d81020d540c6831905b20b7c17982f103fe0b4405b8b97016e2e9c28a8b7b00b609b21aac0b706aa0b445b94355831a0d5429280b70ed61e0e1688b8a86ab0c6416e802306aa1aea3b5c0810ed6063418c82d905be0bcc17890b723860b4405b8b9704db02dc5bd8b9b16ee2da4189803b09d2037c899808e831b1be40c6876b22ee07fc0fe84111a22327c6608d1f1832161434086631a1e09b432981b314c91dae3c18c3d04060cfc3b58c088f0707fc0fe841118321dae2c284c28cff0f042d687430cfd06360c6876a861f149406a418d861e06343c191768f6b35b4398872d0f691f9e1a280d48fc70d1c06a47b58c1a1ed46ae47838f060b4637e82d08f6b1cac1e18745149a17e46394783816e1cac37c8b7b17162e5c5d383c30d0229447be85850cc646d45c9418d80c20c740c680f70f0603523d6c5270f3b14942c347998cbe1ada168c2b7072d063618e806105a202dc3cc8b73188a30c407a80e9031a03523ccc31d061e0b4483d878319061afc2c286470f3232cc6a68c6d1aaa016c134850901d230723ccc585063a018405b87990f363df23ccc72d0e621614306831d00c202dc3cc83c317161e6e07a80d48f330c7403080b70e56293406a80f5173a17d45cd47838a4e149484e4741816e2dd40748b9a861f02dc5bf82b7197d)) (q (ReplayFast.packedGroup 6 0x43a427d81eb036a01ec22581510206162a0dac6fb21c6162a0d9c47f0b1506360c68c6901be2ec20c6c0e901b62f320adc72d0e5e06340ad8c3d188630e48df8085036a09ac622850901d606cc36e8c3b189a30d402d80b716e61be415a8c330cba312c131864b165a30720d9cc390e5631140758509041e30d402d8085187a46fc29385f10be6311c0dd81b30ebe080c60485851882104c2488f8508da0c848648269186d06ce62280eb0a12083c05b8b730f1a20643fb81b3187606741ed41bb8e56083c29385f1188e17cc61c8c4501d6142405b8b7301e6016c0428c3d0e5a0f8c201824b056a30cc13181bb040630242c28369188106ee05b8b73203606ec16f90e9175d09ae0da815b188602140c68c3d189209ac3a28c4c84d7312488c8c3d067e30d402d91bf187202dc5b9872d0e5e311407587d90f1a20643fb826b1876067415a8c330dc2312c13186c9183a0f6c32380cf0d6d09ae61e833f1872016c62487d90f1a20643e680eb07c606cc19e41b582b6310c0c68c3d237e30e461881b5187a30d437e826b0a22472c620426b810a09ac0d98c4484d7039c0fc805b202106d60c6815b187a1cb42038c35237e30e461880e7188602140fc805b1892446405f878d10321fdc1f28c491862039c62182c70e621cac3968c450c1a17e454684c51f2206ce3648c4a82b70634396872f010206d46888c9f19b2056c1358d1f223609b468986dd01d606cc1aa8cf28367347c64f86f903fa30642c286631a1e1e2c32981b318590d5605b8b8b056a3204131830700b645d460e426d84da09ae64f8cd9016e2e2c135820f1a2634541aa8c81056a33ca1aac72b0a4e17c42f980eb0a120c1c02d808104c60d540fe8c190b0a343c1b4c41309224324236435584c603ac284830700b61d7c60e878d0c8e206435a86bf0f9a1b041909029067109ae64f80810822345c2898cf319b202dc5c582b51902098c183805b0e5a1cbc68980eb183a191c1358321130d09ae66c80eb19023304170826b2031056e0da818d1a22317c0ad911b1a3e336407381f5193e0c1c02d80811a36192c4d8426d9a2e16ac68f8cd90df21cb439786d90cba346c362877882b7327c0ad85270e5a1cbc13680cf21f909b6398872b0e5a1ab2135c6c91a35056e62f81f501023364073805b060e345c28980bf0f26204440185ab02b6344a0dac081031a02dc0ff91bf04da06d4135820f06aa2e5c6548cdf1aa2352402d850f01d61b1c05f878d10321f343fb836911520f6e079805f04aa097486f85f309990da685c8cde86ab1bf41cb818d04da06d4135820f06d213641aa85150e5a1cbc36e91bf03fe020405b852907b62dec8628cad00be03cc0ce86c704aa097486f85f300fa121c2a187fd0fb61e5c3af83d110cd0f6e0c6826d036a09ac396872f0dba0da410784d906aa14a437e86f90cba0e7c2c290bd07b514a637c865d213642121aac35519ad13668df81ff010233c465c8d5d00b6142407580bf0f1a20643fb8d0b01d602dc5d380f300be067412a825d1ae2437c2f986c9099b01f4243854286d31cb443243558e5a1cbc36e80b70de21be45c18c9919c60ad463f865d0c7e33b432586c3185a2d543bc83c10e8618ac2d686ee84d709b413591871aa109ae13581b504da06341b483550e8a32cc37c872d0e5e1b6432e8d6b0d8a192c84283db87a230b21b4d1bf03fe02dc37e8ba7197235b4079805b229616ac49b819d056a0e7c649820b04c6097415385f30f82201c40285e484d71cb40c6886483770b9c06e901a836b09b437e826b037606d43da8d4c837709ac37e87b5031a09b40dd836906ab1334678426b8e5a063413691bf03fe0204398872b04d632a466f8c6507ca039c1aa81b51a9a1ab4283852886ab337c63283e51aa21cb4203872f198e0f0c512869b0dba289a135c72d031a101c13691bf03fe0204395826b06aa0da41ed8c5318e613640d685f089b3016c8b880d305b231a416f80eb17d50f6e8df87310e561cb41f284d90d5a32e437c872d0e5e148c36e8cad0cc60f6a26cc0e707ca07fc04087310e561cb426c85150d5a14a602d80d305b20b7c80d44d987ca07fc04087310e561cb4356805b01a641dc16c82df20250da60c6826d06d214a426c8a2c8a5331cc3a28c6c89b3136407387450a2a016c0ff808123091366073805b237e07fc0408d6d229602fc49b8791102e1ef415a82a704c6324a1b4c0b7174e1d145cf43558e5a46fc0ff80810e621cac64c864f19e21d1467483550d590aa602d82a886ab016c62c80d30a460b746718cdd04c203a48de42cd8e5e416416c426b8e5a0634203826d237e07fc04086f90e5e0c941b481bb06aa017c16680ed01aa148c36e90b70cc614a41e184d90ebe1e3c40d87a50f8e15040088269037a09ac65c454185a61a0463983e50a82289a294ccd318aa33241f283db8d8e4212166c18d04da1cb420383690e621cbc17e81ed07b61dac0c6826d0e5a101c1b4873103da0f6c1e1872f05fa1f2c0dd872b0d5a09a402d83c3237e07fc0408523059a206c3c7880f09b31f1469d42cd878602043e3826b059a0b8c5ec43db8e56334c62a8bbd07ca074449f89350cfe25121aac0b7174e2dfc5ba8681078635120ddc18d04da1cb420384d90a520f6c8df81bb06aa32ca1b4d1bf0e561bf459e8c99197a) (q (ReplayFast.packedGroup 6 0x16d62a485b4974f016c3f590cd2062434c00682a89747021428a87c0973f03bc06a4b9d8b96170a5cdc4df09c6106c12f4b9788de217e42f806c972700dc07184a700d92e3e2e981f09717217c0354b878086028a5c1c5ed0ab216f25bfc2110216070a5bdc6950a052dde2dc8f6a8d5f031c06286ba8c1f1b0c32486ae8c13183c39b860890231c14138881096eb15642e385e70b79077e082820903be070a5b9c08100b60c4c0ff903296e300d40364b6d8cb21c125b4c6270e092d4e2eb873e967b10942118704966f44d42364b2d908e0aa2550c81508c12a4e1ff873e952315442ba4a7d8a9216ba535c06301a9219e131886722c529961b6838494bf018410b80d494a31e5c2a14a4f861a09a4041906284db01841364a4d8c2a18d251fc5d50e7d28f610d89c4947715447f54a39881a11b2516c05508c1289e40a8464944b0aa400a846e94430e5438249c9860e192c36286ae938b0c8c7cc49b1a0020ab24d2c363078d268e276808c932317542bb498f8bf608b24c6c1591f4a1da24c5d0870f150fc61f8873e9313106423049878056118a4bdc7c1208525d63e091a6928b0c8c35e4937804e0a9249ac131051a00b246ac4e50a7d22fe13882a491531494438c4190909219e3ba8863a07a0a9a40dc323061d0b3e182908b059d2066013810d070e0a922a7c44d0d22153c31e48178832119240ac41f083a1c12409c0dd00760b9c4024811854a203e30f802c866f0374183803b04c60b9c15387bb207a43643e6808b066e07341f18f9c901b421c0b047bf8f7e3e940b0480ba1320a9a404d0c108dd201e08081608823016c208406f80ae01ba225c3050895201603f908e9007016c60e40db81b643ca0d8c51103611dbe02e876e9003020c89447fd81ca47023fac50d229d1fc618491528fdf0c4c80f47df80c63fe2295c0d30a551f6e0fb91788fb307dc8b747cb89563ea23e3c72b1f4101b602b806c80d3015c034406b80ae01aa0dbc081036d0a9e02d82a6811f01fc04742cf81060b3a0dcc081037106f604081bc88e30174238446f80ba11ba045c07f0115132e04284ca88db0174236447580ba11d2239c05d08e50aae02d82aa855b016c156416180b205820aec05902b9057e02c815e82b301640ac44c9810a1322046c07f0119024603f80908f8b14dc27742d381060b4a3b2c8170ec91f0640c8c168ebb20643ae47bd90321fba3dbc7db10291ec63ed880c8f4b1f6c40447a38fb620023cbc7db0ff91e4e40388128f23201c405478f90221ec23b0c81b0ec11e3640d87de8ee3206c3db40178ee2005a3b6c76d002d1da63b480168ecb1d9400b47618ec2005a3aec75d002d133e02d84ce8f17040402c90208e531c1c394478380a23ef23c0c7071f2518fe384863e87131c341c4438b8e1a0e2a2bbc70b0aed16fe39585be8b831cac2e045c38e56170a2dec72b0b791216031848480fb017c03e463d8e1218f2322c7090c89190638486408c871c24321457d8e1615f22bcc70b0af115d638585748af71c2c2bd43878e1a0e1a1c6c70d07190e1638683848e4f1c1c39345c58e56171205fc4bf017d0cfe0ff833e8ef302dc4c74773816e2e9a3b5c0b7173d1d7e05b8b9c8e8702dc5cd4741816e2e5a356c0b7172519fe05b8b8e8c9f02dc5c1462b816e2dfa2f1c0b716e916b605b8b708a8302dc5b44529816e2dca26cc0b71715130e05b8ba28897178c16743c58d221cfa037c5fb095601ba179c69505f50b1e2ec81ea84c31a5427d41b58be215642e1418d8e6e100a05fc15b0dfa02fc8128772817f056c18d86fd04c20e6c10b83e1017e0d2c81140bf85e6056c18d86fd04c20e6c10b83e1208e1cc437c818d03da02fc16381b50b0a130c33180b106b21cac2258a6b035e25d44bd41b5858e0c6c10b83e106361cac37c835905660f1432e80b1036a16ac225c7790d422cda0daccb3199a2f4c6458d6b061a0b943258b52831b056c37e839b208e1bc4021818d0fe216141598385036906360ad821720d102fe0ad86fd04c20e6c82387310e561be439781ed017e16142618663016245dc3408c9518aa2ef466281d10ca62584262850112a502fe398815b208e0c6c37e82610736085c1f0872d0e5e02fc6188c49186e2ebc2808c450c1a17e42748a3b05920d2c4d240bf82b6411c54882f301ea1bf4130839b042e3fdc18d808501aa141c2258c5318da31545d8805b061a16ac34080b10a4a06346348c63017e13a42098797099213363ed87f48897056c18d86fd04c20e6c10b83e10df2112c1ac83c50cba02c434d877888970c6c8238a9107c216ac6598bd300b6036c8d242f386aa098615b826102b60c6c1f683e104360c9c1e780b70e563df41f38a9284c3112c0ad831b07da0f8410d904707264374042826105e20bcc81182df056e02dc5b98b751efa2ddc5b481010076074406d808b03721e0440c87a284c3056c823839321ba0adc05b8b7b16fe0c343408261174d112e0ad8393016e0adc5b84411a04e0b2482a43db81ce02143af85fb208a1e321b4c02908cd056e88b815a86ab02dc5c342af80b2016c6074261810a016c05b831d17361d0428480bf0f22205c3de8355055e098413482dd16fd0d5618e80b70c8e1afc2928ba30c9a2e4a136c20b01a909ae01584668377058c08a41b581da1cc439786fb014a) (ReplayFast.packedGroup 6 0x3fde8af83389f7b018c03085510b153ec638986a10e8d3ebe6ce817d1b093e867128fa11af6018402f8fa982ea36127d0c0611c4a017c6c74e259c4a05ec0c08e189c4b38940bb8e5c8f7f1efc1544f99875a032c0648061073a1e041f04f938032008c34886950549210643b8825044e21b241fc83f10813e462e6873e9f0f01841b6839a9f0b018402f8e6d1b3605ec7534f7d8d2619127b5c61d0cbd38863bd87e9092a11b4004806a9c070c1c401476f8ede0aa26c6c5cd03e1361e206848b08d935b61318d6b862a0aa2400c1510296175c2ba47ab808603b403e47899f4612123c3c525090916e62dc81ca836f0f0c1718787036e001400887888f0f1eac3d4913d0f0e2004003808a9acf16ac0de4789860a1e22403c1fd100d358e07781e10141357e2ad84290e091b7e02984bb08c51b6e36d87350dbd134e2e584d31705357610e83e89ab304842b64d5584420fa26a8c52108521372426c84d1a9e22c409289589a9f047c09488fc909b231c496812113e9210640f882b0252208a41fc84d107e0494420484d8242047c4264d4d811207726a5c5510e0935263ac873e9a8f1ba431a4d45886e350630b86309a7f1b942b64d3b8ba6183269bc3a51fb134d631986e30e3534c610681009a2b3454696c6e90d0502c605883230d6d349e38787188acf1ba42b386349a4707b40f5804b0149348630e863c9a3f18543184c378c7e18f402a8c369a37022427a4d178d3640ba68ac5dd0b5d344e34c861b0d05344634a809f05f9343e221845500590da600d83689a1b013c0544d03864e1b3267fc47f0cbd2cb6596806c99f701ec1614cf985ce380a679c5350d9533c629b85fc99db09442044ce980f6069a673c5d90a0107467128e2103a2371a671c11719b1337e71181d11b7d337630b863299b3164c5f04cd7898a1a0a669c5490b2a04942b64cd18c3a1c12666c61b19970b243424cc98a9217747bb4cc785661022662c5dd0b61330e2ac85c29983090c2024cbd8a9215b265cc6a51ffd32de16483c68a2b1454209865308e932ce32984729963137427185cb17ad32b604285130f8132a607b8c5e994b03dc10780d49947011c03e4c9f8cea19c45704c9b8cd619bc3338ada99331a8457446378ce218da64ac477005931fe0308c7e9927174c5d6c5511759322e30b8634990b1bfc32f4c8389d2139c6e54c8186620f9a5c5cb8b08d913366e9817f1b71005e266801698ff018c2c64c7b81de374263bc2e1221931ce0188c7189d202323c4c2e30f1131b602881508f13022c3c4910c98d315247bb4c65a25a022a080c31f01a903f607e81011b75318e08881ca98bf083406a4c5d9b1a1a046c34c5980b240fa62ac2e304d24432629c0550059313613282e52219312e3a88fca9893188c382435186a21a5404b82fc988f1464324846e988b1b1c19e4c438a3a310a620c1f72112057a610c6e30e8d2ee607880a483cf10140f3873e9763176404f81f0914f149c7c048a589ce17f2451c2511137173c30848978c2a18ca437c34b0811210e2e7873e906f173c2ba4155820a070a0a7c1550036053a2dac69b0e910ef62da88a718421d4444d88371086020403f83bd03b120de41b8c41113520de0428081106e16cc44b48378b9a1cac0428083114620dc60a88a4906f16d445387070e9e2ec439f43bd8b6a229c5dc822310de20dc3a983bd1f19310e2108484988316d44538751184130fe3a7873e987b0a141764c3b8dd618d2234c68b0dc1117e22f801f08d130e602784f7186f106c2304c35877e3e32610c5b51f96229a60ec5dd0bfd227e2e485530aed16d645185b5113d2f4e2a9857a90f7027c282485188ae15ea2dac85110f61c3c2da889b1793167438e488d8eae0d6436c48518b6a226c428870f0e3a164c446888788a220762a885788b6b214460e85b51792223440e884317ee221c2cd8836979311442be4887848a308240ec81d183a16d45e98837110e21443878bc90afa2234619c59b0e3930c63ac86069793021403f8bc8985f03dc303820f1f352f4e5e98c20985b1d5439f4c2980f606a2612c7550c213086428807b075606a260ec70f10f6307438e4c1f8dfe18fc31e8055083a118260ec8510b2e223460cc5cf182f15442bb481d90a217445fb881d10f6165c44684570af920765fb86910ba2214440e844d09f615f4446859b106e12f4259863d0c8a011c23d84770c42138c01685e702ca3e52604c4570c8521860b5839890a3302444d8117010201fc0ed884310a2218260ac69b0d0d21460408083079a0f2c1b183cf07a2214443783a118231d641258404981330244468c0f8b262fda604c117010201fc60481db1085302e0b5858898131c3c09d88370b421c72603c36106f509d613a82770e092ff6310802c8b6717742d94bf980f612f25fbc70f0e392fc63ab835908112fae18f83e0878b172c38483c497cf1d5c39f4be18ada1b9438e4bdd8dc618c25edc1450af5203e310880e97b3154c2de4bd78ab216fa5e9c21d010201fc0ec4239849208e406a4bd1827615da5e6c12903b52f2621684f2978b0a741c245b5810202142e385cf0b692f0e1e783e88b6b22342da8896913f227c5e0c08501062eba5dec34b080513c629b84f09773020403f822503b12ec604280830d16227c4518baf8c2e1a225d6c1470aed)))) (q (q (ReplayFast.packedGroup 6 0x1b8289dd13b0dc1488e0678254a4430d64879521f850a451a8cdd19b06f948767e58a1aa43708741f547e386b61f8a90cc47f0b0d485e81786970dad485634b8660a4270944305521188722ebc27982e52185483e30d86a50d05483634b888ca417045c5f05209809a028a900d20106f9481e1a791e8a40b10e4901c12922154806376856ea3ff10a431351fd825233628fdc2c3170e0c028fcc5210db947de0438300a3eb15642c3510ba21615ba8f9c4390ae147c62998602a3df108428e84dca3db12cc02484baa3d7148435f51e985320bea8d4c0c5018e46a28f3c225044224228f2c5510b0d47462ea91d0a3c719c433a89e8a1db00b40a590eca25344a44a051e1a3be2b3c2d18908a3bf16742d088e8a3bb040c2c451db8ce219cc57351d98baa11645ed51d7874e0e728eac1050295474e0ef860aa3a3115c2ba48839b5e220a436cdaf10d921f66d7887ca39f116428251cd804e00a416e80d309c5472e10983e0a393045c3b151c78356265a8e2c029003e05428e1c44d10f547063878c32a37f091430451bd8ab600b28ddc32707d546e61628baea36f049455651b5822e0dea8d9c24b0eb234ea11ac23501a946c638785970e3946be216887a9f3b181c2c686090eb23e728d6c5d10eaa181a8d5c1290ec5465e214919684ef09dc137863ea3530b7401584e2a34f19ac38d51a58aba00b28d1c66b1ff546861e78748a33f113469041c58422042c0e2519d885a34828cdc6ed0ad9465e20d863ca32b148435d5193a07e1c6a8c8c44d227d463e11281dca31b1bfc2c3518b8c2a19943185187825246162a4856ea25b0d2c8965181964a1a8458f517d8d361a9457051798d361a945905177869e1b727d9c55d0e091f2e7d987caa2eb15740b7858ea2e72d3c2ee8b3ea2e303ac4ba4c3f8e0e30fa8b7c7370dc145a60908aaca2cb1d54306515f819e09728adc3cf134945661e88a62a2af0d2c1805155a1722b92720c1290ad938ee71d8e430e8a39028a9c6eb06f5453e4bf8129165145363508ffea1430d4c850514b84f60dfa8a4c12906f5310602c8c40a28f04a41bf5143844a45061e883e8a27f0a643225139929e19c44a651338b22164c56e512f8b22164c573512d85320c02894c22311b9449e16e912386421b6a88fc1290ae144766d788749a8b19cc6a2511b825208947145119818a030c16e80270385445e104825aa2230d341804b7f96fe1622886c56d22171bb41bd51098b22164c4f551018b26165446741b7861206da49ac29b126901be072806e9033040c40c480581ba2012225c083089543f62908cb0a1f7199c84d46558e261952710c0e51c4143e62ac8c0a988b03ac622460f8a32183a0d8c0e5036141c601d90709a2b1a6c68a4d678402359a6a5c70b1a9532ce28c8cb2993f199c64f49a381be268a654c31b195143d63aa86e0a1e71a3437047f581d21fd23f8c0e70fe121ee2ec887a8f8f199444b40b7816e1f1a69bc72b039200a40e380d109c6084c0ad4113842a044a09cc1391a6d2dde10a8b76a1e3137c26e855321db106c2bd50e9856e1b6a873c6530edd43960408083132d438e1258d3aa1c319c438f50df8206006c01484652056118a5cbcb9705554376380865ea1b705ec8b050d781c61dba86ac7030735434629090cf86421ae23b7cb970edd432e29390c9843617c2862c05102a52976338866b14b9430e21c8c8a915b04a44618597119d22ae45688ab0b2e22d285fc5cf0aed42f6339866d0cee2d5a85dc0f105ee0d7a85cc6a10d362b7a81dc8ef0cd623aa7d9d03b1f651f2e81d8db30f9636d2828c9e3157e04a44a4503ba0a240ea85bcb2308722c0264dc6650ce619c457145b995ba326c56b4113822616e24e2c05f01da2712857d00102bd42b61318313054d2e1e0768b86a157154c2df50a7842a0552852c705102a428e312802ca1431d5c36e509f84ea0b7284ec041093e18bc21e504f8ba61d5482746b7803e106c6af836d10011ad635a80d30d6d3e0e3648f82a1371c4438d5095905e164c7cc883c9ad7194c6b550938bb207c2848c5d50af5423e0f080a2990b045c60c480b990a162a3c2c703073d022e13183070116202c3c2408b85ce022a845c5d70af9422619883eaa10b0ac431f508384064582840c5cb0a0141f62eb8c16a0f718f483bc6ff0af541d6031865ea0e30b9c047506f8d163482836c3fb0e7d41a68c487a50bc9419e13182a68cab1a8432a5063844a180a82ac0e3060e1f0462c8775000a01a2298c53102b536be82a8daea0bf09a44015059850a0dfa82bc30d20f9415682880632075414624a849b09323d6a6d7c06300be3ecc6d7806300be3ecc6da806300be3ecc2488db28ee31dc43e7504f8d1e1cfa7fac06300c23fd2826c17d03ee08c2822c02100321c343858150817f02fc3a05043804a0064232869108c141062ea8a90a07f1b9c1bd503ba07612ac2568f52a0773d3c2578f50a06f17542be50358c3a18fa819c6ff0b15036e04080daa05b07dc4d9502b8baa305a814c03120d521462a885d510a1409e387874690f71a5443d502184c6380a80fc02500321a343458462a02f0f447ed44c98826132280ac1fd2081404e2a4856aa0231c0c2c74b97802a001c5cb500d8d1618f27d0c06100be3e82805c1250ae1401e417853b10713fe6031805f0975) (q (ReplayFast.packedGroup 6 0x6ac1e553ab889215542bd53a98dce0f2277ac2e113493b4e345863e99f33bd467c8ed2a74f4dd436d53a38e564e8a9d2c3d107914e8e9af92c8a6ab07049aa53a186320b62883c73f220e07b2923d24709b94e7e02a863c8fe7408c3f982e30c55268e01e89a29ccb0b241744e298426072a70dcd7d104936267fa81ed03e240e4082906500a6056c517c41b005928ae5158a2f0b2e290a515c5931455036e27480da9afb36247148d7d02f6386a6c9c15900161f026c4c1751b120604732417582ea05dc6c9539da6fe261281cc02b004e1cac0e5903901a2460e8c1815a83c3018401641a983c2078c0d4539b86461afa9ccc52309094e5e10d85f101a60f829cac36d072d4e4e7d1802d0196499a9c8c7870db54e2e2e6938aa71f157408a538b8ac207049c5938da58e170a9c5c5cd26ba16fc26e81c11f4506fe0df85bea3f347e426f5389a6be1c12515c59d14554e1e54583d114954e161cd810f0e094e0e06280c307c14e061e88cb8a6ff27541648a1aa6fb124c2568d96a6f718fc3808384a6f304c4016499b933a164c4cd437186de0dc4016535f86e64d7a9abc0cb26ad3f5e8ba8fd71a954dde4d089b90b2226ba9bac0c5018e1afa9b9c55926b945962f59164a6e3118420c8586a6bf0dd401652e38db23fcc0ad4abda5c623942d08abca5c7166c2c988e6a5471d1c3a6871314d20f44555505580b64152950c5d70aa6170c0f1889e9e2b4d7c9494e8da5464a849718b1483633cb47948ee71e2a3c846ce8f351d1a0c5432981ff03614dbe1cb839b26db085c1f0427784ee0b729b5c55d06ea1c129b4c5d71ed200b40998576985b174c61647b5a1961ed42f853678e9a3ffc59d85dd1699339e04f8ce694e705ac1ce4a7194e229ec5458591153929c653885970b2629ca9b2c3d1078d4d8e06380d104b908d61208234a6c308341f0535f841e07aa9aec5cd0b794d6e08281eca6b30f448a6535780c203241f0839ca6ab15842df535382e2163a9a8c5d31a914d3e1dd8728a69b0914674c16b075633a2268cf97173613447cf534b8cce19c450a5349943a19cc4f553478582328c15d53458cd22d8a9a1c3b117e14d0698c8384a66f10e499b533f939a0a1450e533d885a12ca99dc7590496174c30853398bb6459299bc43715754c3e3328699261d4cd62eb8576a667186c34253318b4223f2997c7571f8e102298ac24326294cb6240865aa6571c14851c62321454ca6312865ea64f01ec15f4bad8bae2eb2992c4450af54c8e92f8c16a6430e9c913c757244d4c7e2d08bf6a63b0a1497a531b8bb617fa97ac37f06f2045c37592f50af54c66146829b00594c5e31184790cbd4c561dc8bf0a62717744835311858a4bc2987ccdd0d9a0b84978530d887210dc55c409b8136424a985c5db0e954c260d581ea926f014449b530789ce18c2610cc210d094c162629210a60711fc33053018e6e2a4297fc5370c054bf659e8d5f0ab62054311842aa5f71654092910ca5f304941bf52f7876e1c9a959c33125654bd62168634a5e71a6c97851b5a36a07aa81fd03f0e954bc630b8684861f018c18752ef850a0de2976c6e1056612da975c4391a814ba62c4858b0a4617c2973c1eb03da4b960258150a5c7167c56252db8b2a4b6a970c51f09bd4b7e2ad8704a5bb48f458152db844e17fa96cd2af009e07ba96bcd0f0c794b5619886cca5a71cf40f552d1898a483a967c6a10d994b36092837aa5971cd420452c98ab21c12963c51f09b94b1623f84baa5870eac7ef475d8b362f8221ec75d0fba10f2960c3a910c14afe23f865aa57b13a436752bb8d1640d295cc5db204d4ade3458644a56b0ee40d452b3844e0faa958c12511dd4abe0f581ef01de0292956c01d00561182955c049057933463848cd0a553131427752a7853e1912951d2a325414a962c985970b36239a951c5950b322b52538ca711509442688489eb141216444fe5109a54644242ce89dea54727842cb89f294e3167453852a1921e23bc2c88902a53f36bc412529d8b421674461529b8c361a64342529980be018c25b52978cee279294aca190cee279a949c1eb03de03bc12e52918d36409a947c4c51a29490e09d9242a51b187432e528b8d6a3cc2944c5d715214a1e08b914aa50b1a8433586caa33f1a448cf52838dd60de2940c69b0d061b8c3a4527f875a1c9a93ec6770da149ee03d84b6a4f302248c752778662489293ac3310d9d49ce30e8640a4e349c4338867715b149c65ac867515c949be39e85748c6f0a1431b526d88ae49ae348863ca4d317743a552678d7e1b6a932c2852495498e3128704a0f704ec83d52618baa115c548525f822e494a92ec4a90946125c79e524b86fa492c31a525b883649660298462a4af1884147863ea4ab154c2e48574a4a740fc38e52518c420a4c31f524f885a322a926c62504f1492e21681170af527b64f680891301492602a80510af5491e3459196a1431a3c850521b864e486a922c4350c61490e12181f0987730ec1bc524180aa119291fc7110e3948f6219859120252f860928be0a477074c27952398a9204a491bc4390add48d61428cdca4671bcc32d5231a26247aa917cfbb0b0d48b634b86daa4570d6436d522986b61b825fec6450c7e116c5fe4bc98e1e2f22913c359080548863ab9220a44b08941f55131a262) (ReplayFast.packedGroup 6 0x4f3e37f85bf0b8610a496348b98e06162245bd3cf1172164c45b53d1935e26e42ca88c0a79f16842cd89a89e730d6485a4e139e723c1c70982d505c63c029e6cf690ae94f2e16289a4a79308ec1ef8400a78f0a749cb53c58aba162a9ddc3a9048610029d9c3a11fb14e5e1d08a649c43185c7108632880f0d4c3ab8406a45f3e7c917539380aa28ba9aac5fd0d861d1a928c6530c963c8a86bc30721ad194607586508ed3103c0208768a2ff015c8bf4d8781d60ce429f87970fad11b62858d8683731444209846c81ff03fc0fa81b8a18314dc30050ab8b9242aa5e8c0e300d91f6e28c82630fb522762eb8bd0912b0d8c1e4488b8ca6409a427c451201920be1f982c083c30ee40d340239f3222747fa806300c2006401190330b163ef437a87030ab2222c0f0889507560e8c41791b7109d41c6380839a9c434bc413d82c505f531161858c4498131a4c89f4bd78d2230224e2c21b1389037606e90709717171c5eb48ad8b9a4d52451c69324a11ade3a88c34884f109c35b408b81b2022a404c75911451046165841089ff048445644fd89fe1cf427e41e1a70a0e6c96f81e08a2b194c28a90c105591f6e32988091ad5004e00382a8800b05ec71084951f4a1f6c0098005171540560409014a6f70a6481a51eb808a01f28b2c63d24ae343a89dc3631c7f047c1bd486d863a329242ed13b0dad1ee603d81bb82d606920bbce3f1b3a05dc73740cd819e034435d40cb8d16032c14e83a326f5032e06685d90d16032c3aa91050dae1a5c3dc81bb10da220c6d7885d0e1e386e1e887488f731a2c3aa91310dae41bc8f584fa83771a2c06685d901961d54370835b22621b5c8af9257088e00b40dd85e90a4a45d20ddc23922ca0352065c0cd22be17643459257220a06ec22b887d0c7a1bfc380857b026600b403080c901960f841cf41bb83760334882915f0f72008402f8061018203240a8825d223a220c6d792a51c351ee6066915f0bb21a2c92b87b920de18f430f91cb206605bc01651cb988613ea3dcc0cd22be1a2c92b84470f7218748e5538182de40ca8e5c6ff005a41ee0b7858b273216223dcc7b9019a457c223870927453dbe0b7839a8f731a2c92b80cd22be4414223802d0e1205bc2ae87b90b124e5c0ad938890ef4d7c7d941bb819a176434581bb08ae41ea0ddc1bb110621dc5fb41bb819a457c34592571ede18f437f87010c3e472c3458f6f0c7a187c38086ff24ae03348af802d025606ec345863d0bb2042c30f86ff0d161ee427d51cb805a04ac0e081ba9edf1a2c06691cb0c72111c5fe812b0e021bfc0dd868b019a472c31c844717fa1c040858f6e8f733eec3dc535d8e060e62923c3470d661b6a8e5c0cd22be1a2c92b8447005a04ac88287090aba05941d5935f07323ecc08a91152395457e345845b254d44163458fef8eae3fba066c68b24ae1c240668299069e40d4322863f06021be4380861f009e2a849c9802126d130de07680a490fb187c224863c836f03740db48118b9a4d72066c68b019a30dc83784490c3a1b5492b907526d1033634592570e121a2c61b85d7019a4f0443e86e10e5a1b547b491050c8a18f42bd870102662042882c68b186e03349e0887d0daa11249b4487d9b5e21f236ac68b04f3117495340cd8d16033481a82b305620d5461b861d0bae1c2439f86d50cb903369d080cd0c420a3c1b98278819b0d6c3458359068e44148778c370bae033422e84490e12457c0998fa3248e30b46c4936fa08e056a8afc68b06b20d1c88280cd183230da882c6450c7a0ac49dd40cda7420d6c1ac8c37089211740668485220a04cc09d807d0f9621f49af915f005921f6436887d10ba4e0443c40cd88ba11241a38359019a03449af83e122be0334224845d26be3e8c9abc16f073d441622e835b06b2175c7e89104a2bf18841478278a20b029495781f10412097261bc68b220a43d43458c37254e41bc882936f0c8a4f04370873726ae457c9da80c527654dbe9d380a4a6af1a2c61b91050e12307c95386450c7a1be49e0870107564d5c408912782c60e6a882c68b186e18f4380864506b20d1c158936e986f1a2c8828755186e1b825c7c24b171d009600c802508c130de882868b0e12449c31c82b3186e02fc6165127a20a1a2c384863f0df230b2882c989220a4e9c893537182d6162a893c68b1312441489393c1183e43bc9e2829f22be0eac230802526e21b6c51e8a72a2bf4ed48af93b2a78b1a2c370872d0e1218fc38092ab15414416893835b21de44124c4c68b206a187432f829f131144161ad83590d16307c882829f08c210642c5817102d609749da53c384360f82882c34706b60d6434587090c7e1be43808aa1003201240299105075605ac1cc9361033d4416882936303e1441606a910503dd4f063ab86e0a6bb4d742e18b83042a0352893c68b0e6e1b843458737183e0d1c9e0829f0c72118420c865f224e4dc29e0c3470d161cdc60f90350c7e187c89393c10f0e161a9e0c737277f1a2c36b53bd97d6083410981eca7771c049b753b9818a457a9dbc20903954ed60f881ed020a31b29d9d36324cd4ec60298150a24f1b5c29386be9f530bc4893434385fe0c041a182dc9c4b0b244cb4877a23a36bc2c9887697af179c5eb47f39c4a363c7d48d7a8a83193c3f98540a75f115c28253ad858a))) (q (ReplayFast.packedGroup 6 0x44cc04a88ab28861c2c094946111ca20b441494710236049c3868709109a34d41408647196a0aac3dd87610c3210bc3185443a26622ac0949471012a1c2c094909ba13623fa455c70b0e1a1c244268707116a22aca3090fb116513fea1084fea8831cec399947701a950863868707119e518487d88c8a7bb1c1c386859b024a048449952b59a5e0154120513387560254682505185021f1a3eed0530fb93e6e27b84669a5717ac3054cfd92d604a458a465b963a44cc5a442398b2e196a0ddc3ab037506565679133157d025611c8095032a045c39987390dc20d6c67e879d8e661ce436b913128aa1bd47cd879d01a933f60b4945b0f320adc0d1465b8b3a2c320cac239032a0254385865b157a2536a2a8c2e8cb71c24385859728d9065604a8195092e12a425784a30e121c2c6928b991a72012440b42418e121c2c40b4195822e1c1c385870d158a27ac0948125129e23bca2c94550e661ce437a81950482161c29286d68483034439987391f350656a2a86f70e661ce40ca9421068e1b6419187ec832b1bd46054095a8aa045c38487070e1a1bd49ee894d20a215a4a208ae913d62b7464d8129129e512c56a80950cb6176c2fb85f50b12319c0ca8cfc812b1cec38487070e16031406180c700ee0904a2192b503e229c4049809526ee117c1988cda8cb71cec384870b0dea196c2c385891a5612042328073009e01540f88195057d196ea2a86f328ca508424185270cb5508611a80d5042a5082a32c6f30dee197c32e858506460e7aa25c7070e761ccc122860b2842176c2f381ab1fa62b32a20c94d20a215949ee81170e761c2439987070e1a1644a208a11169204a44b982450c1650842ed85e703563f4c59a5441a0a2045c39d87330e0e1c343398a1d16a204a44bf82450c1650842ed85e7035616c45a050518e121c1c385944a929b1c24385894d28ca19d433b8b1a929b4f740b981170e121c2c38685650b2e164c4a68acf20a2510412285db0bce508456381ab0b61253608b873b0e661c348f186710252253456982450c1650842ed85e7035616c4565547b8d2e409a9eec70927ba51ec2cb859b11da19c4474547b8e121c2ca32946d8b4619d447e54658e121c2ca23cabf0ce22b0a9eec7090e0e1c2c9ee944728972c7459486731589511e0928598a7bb1c243838917124619cc47745998e0e1c34467859913d508e6a2a87090e0e1c34a2f9461266208e48ae9465288d457638487070e16519a11cc2390e661ce48984239a8aa5184998823928da5164a2594550dea03449ee86f728f616148ae547ba8b2512c37a945382e216223ccc6f50f31512ea2a944b01a908e6a2a873b0e6630bca299463047251de2f48606a8c71cec3998610a6631c24998859b28ee30bca31891128f319ac48a54778b36164ca37866712114cc6384870b28ba30bca3a866726622c32a3acb0f0b4223faa32d4651422199450e5473919e0a1448b54718e0e1c2c38689fd1206047c4ae546f8b26166c485546d8e121c1c38594670e0e1c34a3291011411514e38487070e161c34426946328a622d4a35c95d024a24caa31d45d0ce2199ca3154698b26166c4865467963a2ca43328b22a8cb1c243839447024a248c3328916a8c7166c48d54618de633faa2fc1170f714ad612192b48f730eac3dc545d8e121c2ca2e866b0ce22c5aa2ec7090e162c6c3338b20a8b71bd40b48589041e0682a2cc7330e7248a2a2bc47b0975515637a806100c6162aa29c7070e161c34a298665165204a450e54538e0e1c2c3868b230252285aa28c9790cca25faa27c347058130be39d87330e7230baa26c86d0dad30be87a8c2f1849512e39987390dea031c23d8f9b0b0d51260928922a88f1c1c3869445923a049450b54438e7608d406a80f103e1510639d87090e661c2c38688e9159e4144122860a9c430c9c7104b538e162d4a7b2c2c91ec950fe85385bca87b0a1469a4987803a261aa1dc04b015150e614c94378d2618faa1ac0f304ad21de43b802c90db149c436543386ca0deaa18c67112d950be2a89370a85b1c2c39585c90e7d4f362eb93cc986f010c61b542ba306106c0ad54298aa2302aa13cc190b9e507e0298574a6f71a4c9bd54178a4e504a6f4d41f282e37a2a12c6910c89508e2eb857a94cb0e8c53254218e7607aaa0fc1d51bd1507618982aca837135421553f98c9a4fe2a0cd32927aa00b2873c51921cd462606c806c9bdf07e407491889bd337bc0e78de8a82f074c73e541587061022a09c3230d753ebe3c787d29cdf3ebc0c3817b1cdd5046013814aa81f107c2314e5983f23962a06c4130a2211baa05c0891181501e00d9406a8131f543f854078052118a595c1f716560562a02c6930c79500e079820b04b9263e074898e9f6b01147da5401808a05429ffc0f304b94ff65a18b170b262d5a9fdc64b1ada1f0c3d88678a7f32e9c23793f7801e4fd600a8802a7e7106c96353f18d1622329f7c3b90696100c9f6c73505f54fae3d582b8a7d31a3c17d46a38d46177c3a353e782d6069a9f2c3a7072e0e6c16083dd06ae297a9f1c0e31fee01b2135c05504d60a929f0d3d526be3f7a9efc61d19fd4f762c3858b043203549edc07909754f6602a82a49f1b1ac432e43b7876e0a741c287011f1a1cd431f53d780f64b129eac6230902197a9e9c1471fb1) (q (ReplayFast.packedGroup 6 0x37040f982190436083c6dc8dc921b636f2403c73d0dc11ede07380e30f2336f40078d728ee3374c3b88d73001e36f40be8db91b8e084415b82b51b7637046e28dbf04c6039c5b947719ba613340c3820b1b79178603180d502020c6c6e18dc11b8a020c134881b01c61edc7014543895a3742144c3150a0e148c28e8dd51ba2373c25680e50f2217842a1426d893619345cb400f9ba637449fd91a91b82375c079805f001e373429288071b860c34134828901aa09b41048db91b7645ac8004289a35237046eb831d1b8a03ac364948904d20c346e58dbf17120104170905f0ee20a228d4d1a927f7522c6e980491bae03cc03e84b11ba2003c6e651a99bae37046ec8dcb27f6374c251948923514fee6eb86c5292146a66df8b8927f526c64d8815e9a63121c25384850832372a403c52501e6017c69883211b9203541368313041236e46dd88070f3e40c48338d92903719343258dcd103637623dfcdd90a1e03ac3238303290236e46e080118406016400590d301564264008400b801600343df50018552400440351718d8e45c28a8cdd10a1614346228dcc908f211c03651198a1a4542433c18722550f6e031821b0a46040406b83db1b8a03d41788d731b7e05ec4338dc087b7148c10d810107b6373c2dd91a887b7148c10d81011ba601640be83db039a4462843c64b1bad364ea448dbe8023004415447f78ff21fdc8438d928f37017c3cd549b8932374a156c8470559314e40a8c52a93319346eb54978a1e3762a49c0e500d9522e0ce8dc6801f003ca4594930c9a3702a4ac7a30b4d524ea25850b08e5003e6ec800f2921522e079944b00be142c3f590cd20621fe4a49948f1b8a522ca465493a19a1fe4a25850b0a4e37542fa948d29233714a47c2b71b8d523607586c90a85522e2fa8dd5041e035418183211b863704134864d0551512e2488dd2a0bf0b8419c4bc18106417a4e4c6530a32433484c846f002a35aa3dbc64b20ae1f0c3db89c90d022f046e749c99392143c6e847938c961e4ca255489856a371a5e0cdd1001e37347dd948917823722a44c20703fe37542dd8dba978337440078dcd178236ec0fe8201290f36e4622c5851ba92f062dd8dd5040a36e4596c3931b8d26ce6de80f903f228f46e44793800600345964791810a1424263467d8b0a36e233ccdb90c1f13344d9400fa90e003c62243d587ca3722007c64909260c2c36380eb0a160174007846f0fd643343c887930ff219e433e860f0a862f041ea90d2801f1b1c18580eb0c92124c285805d001e11cc3f590cd0f221fe4869867d0a860f561ea85e11fb5521e32484930a161f448668472a90b374c24b8dd6a90735ac6e642cf8d8e0b3aa40c585254b1d146ea4e8d9d1a369c24a8f449d1b12242478db0957b3a3447dcabd254a168c2ce88faa8ff0284282547d80ea12f29b3c3851fb201440a64e378e921c3c9b34de98b36168458641d19bd20742716ce2d1c660b8471b5471a2b22a92167c0eb059d39767548d8f02fe397270bc17f030a061c70b476781c21d9a9e8ca8b128e04a44ee48b7916e4f420dfc5cd037d51b62ec84fa9907320c7234e4fa8da393c2758dd0a8db13b42738dcea8cb2d3c2ca8b26a8b701542334f9b809e1c243858f9aa8b3014c0a94f9b88363e6aa25c315098d24be11e8608916722cc4ad8125125d16de10a85b7038d044608881c2a893089c8a05443893e3d3aa10c61b19ad500e1128fdca7bb174c1228c24a56b17640f6513399b244b608b8f78a137173466150778bb650a2828c089025207727bcc3a31fb139ee08f92529c471a4c8964e1f88a22a426f5c5cb0b81360e34686d699e70b249784cdf8296306262ec6951ef12f161d1836d178930fe66f8e1e985f37ac73d81d31c452ff615a863e971336fc3178dca96df31746c148e58cbe231638083969007098c18988028b8b15642e248ab8d222ff2449c34f0d1e0aec15e83ab0f560c02448c68f187d20b62ea845720ee2f5a414c2ff01e2028a3ffc62105262f5a3ccc67319e5046e1b3811b06f51d86487853711f10aae15589fc8cab1c1c385870d143a5124594461981e6328a2ccc495094216622d2c7330e721b822ccd2b51a8515a61f9839689ff1c243868337a696282c3358a0e855710e44f8424988f6162a093c0e501c6338208cc2630555025608c8095226615a409381251ff61c1c38489171a822482093c7090e0e1c3409385991422518468f8a16824f1c3438485970b36230ca1088c682330254383870b0e1a04647fd89fc8233046489980950e0e1c2c09386191205049e04a81790306061468281190be644cc04a8c2b18de2e841d394028233515408c870b22661c1c58a88fb0b462af4a308b0f0e1243ec5864119a266025408c81270e0e1c2c1244127824e44cc04a81170e0e1c2c0bc818509fe0cdc3d58b8516de0e9c1c9938717110cde39d81f11a0a2e8415b82b5185633ac6468bd5066e32d208cd133012a1c1c385811904933fec4814123a8c61e64124944082331c2c617870728c2048c08c8487012a1c2427f8893163a2ca42d28b2311221ffc41487611a3e1854206865490531c1c384870b20a22c7227fc0951ff5049e8998095024e4f747fd9470824f44cc385870d0e12213438388ab024e13fc46246198b3a2394a30909a885f1bd42f79452824f) (ReplayFast.packedGroup 6 0x37346e086530a5e042c6dc8303002607dc6de800f098d02ae6e0852f021636e410280071b9a0c0c035d49900272e9c9fb8474801706ac0858375271d001e0858db9060603ec00385070a4614746ea8dcf1ba2081404287910155001e6e88029000e1214323810b1b720c0c3c8800b1baa374c0418d73021e1334255879f1f4a40c43bd8dc1002601aa041c00f016605f46de400b8f2200a400384850c8e042c6dc830301f6081428680ab00163702003cdc102c235cc0868fa50ef61e7c8188487060605740038dc5015e020a0b0c10d0f421e5c243800f096236f46e88dcb1ba617ec1ea82311b8a020c1689496800f121c181800700d905765e88007800e0a9a086c10b1b7204340fb8dbd001e35cc087c10b1b7203ec266815c821b042c6dc80fb02c1020e0858db900b20c0c07d810d06360c646e48dc30406020c406852f21a504360858db9060603ec010800501aa1e6c06b80f71ba235cc6de817b03ee056462c8fa500061dec2d3806a82170c0c07d8029021636ec040810f040204346ec831d06460c846e28dc91b8637043db83c300b606f46e685851baa43f46e78d670a26412a0dec10f021a37646e083211b8609a418181bd29320aa20dec10f021a37646e0805b021636ec1918dc90642370c1e1831d1b8a1edc10080d301020c0c07d80290f76426483087e121a504360de87bb021e10846e28dc10632370c1349483021e10846e2810b06363724086857f254906f60858dbb021e10846e2831b1b920c646e183c31b8209a410080d3060603ec0148afd20c20b4c0de86810fa510866e087b70402042c6dd80810842375428d85f91ae6421c3db90211b2517e610087a30f26375a210c42100b61edc100810f021636ec0408303154e1f5481885f91b9219f46b9800f1b7a1fc43628dd68cfb080402d810b1b76020418190d30b0a3734a4d89c88bf30c7c6e182691ad617e2100c10f018a042c6dd8303004202b410081f503fe37546de8dc9147a003c6ec8d731b8216146e6949b21cd131ea2590e71ae5043e087846d965a3722087c10b1b7603ec013846d0cfa1ea408785270a4237546e78d670786131a087c67d0f5211b4297810b1b763704087810d004e2eac5d487a50c8e2db46e684c703fe0c0c07d802907862f043f0c1bd0a221f4e2d484e31b9d1e9635f846c8cfb14bc0858dbb03fe370402d8081060645443ca45f98b0a37322f2c50d1ba111b6236852f8f223742263c2dd1b8511b66ec810b1b7607fc6e0805b01020c0c21090d3219a52046e6865327ea11d2210c10d0216146c28c8dd50afe3732186c49308e50c0e6e0830d1b860c0c85843e5840e0e4c6e442898c960c5415487c30f2e0a221edc50f062e434a118c7a5226a372c118846d1b9908c624385fb0f220c4c6ea850d03f614f427282311efd0c4e24385fb1bae523428783131bb10f563c88dcf1c9e142429e4313843a018c19383d513660c4a1eacdd700c60f546e4807914790f5636485fb0f220f943f887d30f1e413433e4313843a0c9c6b980f9030e28f41ea806e85a31494002831d0f3508c62d485e48167375c05984211b9e10646e5840b1ba213f472785091ba2127c3c8800f1b7a374c2fd8ab30a7a1fe43f0909d1b7e0acc6e286c915721d5407ec8070c2102ce6e080b31ba2148c0078dbd000a03f418183070f36371207ed3990c8e16146dc81f7002237243c88bc1202a370c1ed8dba8167003c6de85851b7207dc9cc8647017a26c2008d0af283900160f98dc11ba21e4400887ef1ae6003c6de80051baa086410d82151b7237246dd80fd062602040598c590a5e131a059c0051baa08646dc87ef1ae6003c5c48dbc800b1fbc6b98011090e3744061800502e601f40248dcb093e375a002cdd10fde35cc0078dbd0bf214343c88dc100b607cc0028db9042e08446e48dbb062602043ca878f05a208c2002cdd10a1a1fbc6b9800f1b7a00442438791000a37346e0881b0426372418980b30c8e310c6e780851881206e3f78d731b82206c1839490903736ec6e8850d0f2240523f7c0110f4737442d3c4ad1bad00466e88791002214346ea85a7103635ca2d3cdd31ba200442868dd50436372410c8db9041e36f410a80fd0f2217ec0be84c785a22caa008cdd10f2237040f987ef098e36f40088b731b92085c109821b1b7203f46ea85f91712374c62c8159062a1e843d190050b4d2e260be8dd296e71fbc05942d187ca5242059cdc11ba21e4400881f306260b42008cdd10f22370404080b31b7608441098db900223722263cdd10f221fbc6e081f3001e08241068d731b7637240408313098d1e4607280e90f211fbe3238dc101a2033c6eb864b0d7e3762002c7ef00091dc62448a38800b37440028db9041636f410c8dd50bf2374c3048771092205a447347ef9ba2142c0028db9042236ec04081f31b82016c1058dbd01d2085c6e4831321a6433410c8dd501a2033c24391190d8211cc65986470d7a37623b8c0051b72085c6e48dd10a161dc2002cdd10fde36f4074850b1b82016c0f98b891b92084c6dd8081172e001486990cd289611ca002cdc1060e37146e887ef1b7a142c074800516e52e5ea4c8dc0971337443f78dbd0a1603a46e08313293200423f7cdd10a1637040078209041a35cc6dd8dc901ca1fba5b9d48f1ae51e4e18a87929037)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9347f1448587560f745394475875605ac1548f71073629cc2c586fd0dee1c041ef848125d24e241288073034d11ce347942c88e350fc661446d81de108602580a285533f7c539816b0e061bf437b87010b12162c9c185230436120406a9389063601cc15482b8800b001485e84210cea19bc5aa4421a17a2d7431490bd26890f963a78c3487ab14dc36543a58d1a1d547b9438b8eaa210a1c4d16524ae203c68792a6867b1d5c34783530dc10c4e320870107150c0e22c909085e34e5c02893b2827b0db41d2813d07110b4e1b683a510c10b46311932c8553014402381a4854f0db41d28fde852b0d3c34790f48513168c38f426d852a2992118c695060106f61b6817787420e5a0b0c029003e052a0afc9cd137214dc4d3415da8de51d208cc97f023e2872087c735080504369ae858e817708540e540b982ee02e470c81851b0902e60bf81791af502d61a9840281673a342508dac815719943654083942619ac50c406b9cde3972034c363050a38941648c3d03a60df200ad11507c1004622885790dfe4032007c42d04f6322a006c69519cd002628682070f81001e1918c5e800b16e464f8c9b15d1000e6e08dc70006001c6dc800f1ae600146de817b001a035c0048dbf22c61dd483980b902bd0026001830705623712002c00d01ee371400183071b81000e0018dc10176001c6dc800d01ae003c3078d72800737040048011000e36e400680d7001e35cc02b800507c6000c3ba877b01061e3c6de81f70ece1f0404081da8007003406b800f1ae601a403580030029020e1f78dc6800b004400680c5000a0f82035c00d000e36e40fb8dbd18f6035c0078d730b4e44aa00ac0151b8a001c6dc800f20aa35ca00ac0071b72003406b800f1ae603dc8168dbc802337040038db91b92080c00680d7001e35cc8b08009801e35cc2668007801a001c1ab8dc1001240f42678dc3001a001c1788dbf215a4e0c6e440098eea003400380f71b7a374406b800f1ae6374c2558866800f374c0078d73000e12bc6eb4007800e37342c28dd51ba6003c6b98dc51b82042c3fc8dd10a1a17d405940079b8a370418380070eea414c81e948529320aa400a8470800f003c6b98dc51b82003406b80c1000e2eac5d480091baa16046e98499021a01b46df803702c209c46298dca80130c1c0078d73001a145c00881fb1b7a31eca25808302ba002459b87c28023003406b806a801b043c6e6800d0022148c05a8dd4802306f46e4800d0156043c6e68063001e35cc00280111b7208146ea8a3d02323762008cdd10156043c6e68dc10022003c6b985851ba6375425585f502161fe405941bd801a043c0de8dcc801b374405580111b820c1c0078d730f6e08c46e58037094208048bf8775001a218a118c26d1b863744055810f1b9a018c0088dc1060e003c6b987b700ae001420c823121a602146e7851d020203546e483211bb21efc6e09087077908c61368dc31ba2043c6e68063002200141188289090a040406a8dc906421efa144c00f1ae6015c00887b71b820c1c0878dcd0a3a373c2918dd5195a1f346e885251bb21b1c19e83e304da370c002828917d63722144c10f1b9a148c6ea85250e8a3762136c0ab002237043db8a4e8463003c6b980111b82121c0854201806e1284a4941bd8406081ca4341618722371a08cc5e11bad02ae6e885e51baa00446e083070f6e003c6b98119015637240878dcd00c6143c51e8dd88233043c6e685850bca3752087cdd100223704183800f1ae61edc24a850b29321dba05acdc707ca08146dc401180223712041c495292500466eb8dc100220014325864d1bb2373418e830e8023003c6b9801100c614bc6e08dcd0936371c1588dbf04c600d4036877520a640f415480bd08e5016e08c8035108d004602d8dd9001e35cc00280831b82198405a8bc701aa370c008831b20ae372481e8775021e003c2a18d728107370402d8dd9001e35cc0028315016a2f1c06a8dc300220c6c82b8dc9207a1dd40b08dcd0a32020a0b0c00f1ae634c40078d73021f44aca4084cc816b0c540078d730a0e14bc0418dcd1ba21b0c14482691b860bc41318dbe8107126c3b7405b801e35cc002831d1ba203543c885070a4a14846e68dcf20fe1fac8188dc1001e09b46b9400fa92237446e08dd70d92003c6de805b1b72043c0418dcd016a1f5c3cb8dd309521fd462240b5801e36f43f8846c81070c1c28584930c9a52343fc90cd2132289202dc3070f6e375c0078dbd03ee016c6e6850b09264fe202dc10f1ba602d40078dbd03ee0c1c02d8dd70d921edc02f84a922323754041807902c2143c6ec8a3d06263724a0487fa82c30c1c02d8f82816b003c6de81f7060e016c3db8dd7016a374c254817d0fee5232087c00f1b7a17ec6e9410d806a035c036410b860e270c84c815c816752346eb40ab9b72080c33c40119ae61edc6e2831d063237646e08dc30c96415c3e191350022373424d8cb2802335cc3db8dc5063a376418d8dc9290236e426687b71b8a370418d8dc9063a376432580ad0021004e01a906a8017126c62340078052001c6e6800b1b76004c28385170a2237546e785bb09c5004e6e8852f1b82001c6e6810b1b720c0c0098dbd03ee01aa009c0071b9a3704a258021002637640558dd510da37140078d732932435a009cdd1000e) (ReplayFast.packedGroup 6 0x516262ac551106d311e0778254988b3114a358121023e27f2622c903116a04a44674c41822a428a61eca490cd6291a08cc119124530d6380865c9823323c51b4beba3c64d225ecc4330a6616442b8860303aa13d25e3c36325992f065e08e9d0d8a3b325e0c6c90d863a825d5c70106ea4b5a5d4cb510b2a2ca25d3c3910b152e5e10e9140971709ec6474b89839e45025b9c299256d2cde5c585e723a52cb61e88894965727445228a57127647f45314ab38dee1bf4381909e954f04bc09f802c949f0c1c62a44c78772131a4e4c1f722891d9e0fb87668ca3143c3284511804e27220dbc1ff036d132628884c8944b1a548c844738eae11ca3b8c50b0ee1286e2ea93248a8341742a04a19831e3ed2509d45d22b928361a993e8940f00c48c440ff839e03fa4ffc3a9279127e62e48bd888db079423649ef8aa2509a108c2112039279e37c86b50cbe14943958fbb2826056a4edc26f1f51274e81392a29023156440847b586ea4e121a1c68f0685145629387b4862b0c5428a49c980364e2a037c18700dd206600d881882eb05e40ba49b38e564b224d8c5d10c211f0e34992068ca70dcc93144238832108c2bd451981de423a186c0511fa9098e1318d6b0f8644d43298519061a3cca27bc04f083613dc23143f587ea1cfa4c4c5bb1f3d1266358847d0cc102ce0598e8d093212442458da4816702cc4c484a5093a36aa4c4cf3d0956368a059c0b31e7d22960a281332145218e2e887518d22113427d463b8a92404c45285ae802749fc50d870f0e3a004c503863b0bba27fc2ac927f14361d44431859d0b26279c4fc92190b92284c70f8667141918ee93f863b1435218e93f886293071a5c94649318f361c92465c66d0fe922ce3478b5290bf11fca17485586ae091c20447fb86b211a23fbc26f23311d462ed863b8e1e1d44465863b0e42286c5fb8013140e16744f3859313f215443f78855285e11dc9af92c28fdf04fc22985788ea318ec0098a07263e1c8450d463b9432004c503863b13ce3fb493f8a1a8c7728647d88a1308fe48543a34013802618ea0c9c4410ae9020e0d785b08027064c50c80130bb63fec0418671141a51ec94647198a4e1aea2d1c549197a16c41f2c11726110cae1d38c108027064c0098751143628643ac89db06560cc44c18ffb1432020c33883e48657004c3ac89db07ce004c3ac87ef13b50bbe11091408027217c4ed87fb0fee064c50c832b05de232c42f89db21c624c43fb80130e32349c2d189e710cf11fc8f247198e1e232c4fc859b0e31004e0c98a19269e286c94a80830ce228348cf937b13de260c68d80132339217e0c9885f10ce487450c80830ce228349bd90891305219e7e588639ff6286a42fc2ef11960874110860b0ba624c23fac6a10d950bbe42f89db05de182c10e87f490bf484c177c7f70e7a173c2e985d113f224c44f7885f13b609441dc8409064e0d2c4c182ef1a3609ec21684390c8a283242fc19314321fbc8a68a130b8e215423a47f7832628643fb88571262182410e86070ba2171c4f789ff0a6a279c4e9945f1fb9215e1228d3a8fef1fdc4fc88538b9e181a3fbc8cb0c0e174c2e3893113fe048465e859b24390f969bd8a0c83270f9450d88531196064c4f387f717ee165ca1489f887cb214c1f288ca90a7064c4f38c4b1436211e2d18bf68c77312c50d458d931241ba199c1ab1715064e3fb875503261cf430341938e421d543fb86070b8e27fc2e989310b9e27e430490f50dae44c407b8a1b0c1221548b488cb125e035429284bb03261632009cbf70e7a217c465801317f10cae9428a128027211c31d88cb1432214c42b807b27ae284c04186b5259e4a147d886a1229a3b7c6db832b066614b4103801290bf166c2d189f91c3e279a423c68f13061a344f7873d108e281c5fb85930b4227e44658a91182e3f4421681171262022468d85fb03b9211e39e87350fee181a1c5c70b0715210e2168d1a8fef1fdc3aa86d70d2e312c95c8a1a901b115c83747f78fee1cf461247f78bb61d5442a821d041e17a43fb8fc7101a0f3c20183bb1436206ea3d86da901b3f6c3fdd34f14351fde4ed87f587d21fbe1e889d2816702cc7a747e18d260d2c8f440b58eae02d23e9c285112d1f363e68b630d4a2d923e6c69b0d422d8203fc07f00ae036481441bf8bde06fa177c08905dd1efe31282dc81571a8405547b7a89a1b823d2c5d50ae91e8e2a985e716fe2e2a3cfc0f704b91e6e2a88c170aea014c231841f083610642c583930722056c6a547939fb62fdc2fb83e88edf4a0c319474f8d4a4cca1c7c38f0e661e4c51e876f074e3f92369d30d158610d4577438f84361d3c0f6876f03e204147148793147a419429386af06461d5c997873f071e1afc36992c88f27018c030903320ea1e46293939a8da7428c35780450da603e23b7c32327851d3e2e685d321951d16380837506e6343c806467d82c2189c7e2801d029519e63a791768c1f1134a1245f98b12161c0b78c948387070c0e482150b79179602991c508c9178604382e319f1053600e8027029916e606292228b4f009c01592ad115611922c7c38318d916064598581024204a4464458191fe047c4fb457f81de029a2a1c04f144d14be1d48cc08a37123c28d451d80a201340f7451b90be06e228bc2c92535133608491bc898f)) (q (ReplayFast.packedGroup 6 0x21da62fc0191c05314e00c8dd697bb00646b9430d80320c325d5c01918bd2a9e00c8aa6973f006464d4a3d803231ea51ac019192928be00c8baa914b006445247b780321eda3f1c0190fc51d1600c874488eb006423a45a78032169a266c019099924d600c90a29157006499545f9803217e2154c0190551228600c93e0911f0064629488b80324e4a003c019000d220e00c944090ff00649c4480f8032203a091c01902451f9e00c87e690f300649e6487580325062439c019266121b600c886c871300641c44235803208d2408c0191021212e00c8a2e908b00649d1483f80324da241ec0191fad0dc600c8370907300649af483580324c62418c019115520ae00c90ec904f0064852482580323292080c0190201208e00c8ca8904300645cf481f803224d233cc019147918de00c8fc681ab006406a402d803200b227cc0191ed10fd60d582c5132d0eee2cd8d58871728c43388a34837701cc0dd42338d2a027c17f41e79c421b320bccbdd0e35054e347867881930f3c1e440c18e6e3f2a05ccac5266e2b72035c5c9279d018e00c934080c30ee4200405fa76e07c2012c4450f49008e23681e50296053c0848fea804300640a1937880330e2c00c83bb1069006600c8fbd071638c4011802102f20542011c38b02a621e41a580c90182008400c805f0046029473f81f08047008c02f9455004a0e2c0a988791fea176484984f920d9008e030805f004a10b41c5887906960d647188fa1107a20e44108823004618dc41840239f7a38c402f8fa110560094011815310f20e2c1a580c1003211340528b8f18fd01869d9838a80bf0e2c43c806107f2223a012d299004708cc1c581530046092c7a9402387160e9c441887907160d647188327004620e4412900724f9008e6d7887907160d640118153004a175c3858ff500be21fc03183f307ea3e147d08537028e21cc7c982be80c701841ce40259106054c43c838b1c623fd4031806100be08cc40f8023004a01ac05c83f307fe045c82281e7208602cc66c8874804b38c440f888311f621e41c583590466054c7fa806300be209480380b31aa6410c012888b0bb20fd479d481f9c624a7c0a982330716092c718802100323e847c3815082a70e2c0a9817987623e1a0a9c019004238c40a5838b02a620f41d3806100be02e20a9cfbd02f238c443c838b0696208c40f8845003200840a580c1014220ac41f8cd90006054c011808907f60fe44d8882682f33ef443c838b00320084718814b00c2017c41f80b911420fe40bc484580320084718814b10f20e2c1a5884b104222842cd8fbd10892f4e206843a91430e2c030805f01720fe46be488f87e60e7243cc05f058208ce1d3838a845f1d6485940ad846602b411741799c2e349c0bc48418b922f4a405d03d0eea2f42040c0850102396a1c5c06300c2202c1c5805f00c636bc25d887882f3018402f8e171b0205e46bc438b80c6017c25d838b1f32220a1c5c71121f60e2c8d3888e87173fe4388871d1c624a7c420859b0716315488e438b9fea407c88e838b108338c46d780c90182018c011884104ba168474b8ebf0c9a3b3a447ce311b5e018c02f883910fe228425c84511866223a718c3ab106908c604f823098ff20f484a8bf6911701847a7483580c6018486a858a82a731fc2ed806300c240cc1bb856300be3364011883502a6069a41ac063004200640a88e3d1c6241d444588349ea7018402f8f53034e4a7a7a9c06100be01aa0a9c24502a53d3e1e7839c9e7b173c6124f3587723f9a796c24d08113c8618f8ab29e1b05047ec4f099b8a1b2a773c3750fd930fe01480211ef224d45324b45968a0b2452b41cf839e30fa76fc6c30d923c32617ca6f0ce628da0ead27116b6476c5b241cf985e07540e78de69db71ccc39d86069d431ccc2044e9d966a17745a44e7f8b9a39fa746c089000539fe0e581e89cbf0b846ff4e5d9cba305c815873d206a118a72ec46508c21a4481a448d891a510a72ccf491ea612247ad46fb8b1640cc37d870310ed39567b4857a9c3310e427a4877a5be21da701caa70af1376639587051bab15846ea4dd78366156c8d24dd58abe00b2620c6ff1881374e34a825e931f07dc4c74dd181ee0fcc1af4dcf8c22083c3034dcd924629bc1778ab0859f44ec507426984d20b3a0ffc1ff03fa07dc1018e7e83ff37340fa81ff1cbd373672c8e549b971bfc8c691ef0b79372681183969b8f084c0884b9381c63fdc5c94dc589ce1a0a51fc70b147d327e64f8f94933b165c2c9899c9b870a146474dc1825607a26dfc5590b1136f60028f329b773cdc9288ee89b73143c8b84dad9eba1b147844d8d938e273433289c0842307a46c6821084c73cd476d8f2d1e42098c7734d0f8eaa1744370850101e236aa64dc6931936228c68741138226429c2db85769b5714048bd84fa9b4706ac2e190ab0a3e43c26c9d1d10dfe2f5a6c2c215038d35de2a88575285e35dca144d7b80f64f9a06ec0dd211a43aa6bbc419273135ce2a88c17285e2a9c20c85749ad70d3c2344d3b8d8a0f9a698c5eb28a5349e0be8d7699830c8c1f04c9b993618f2659d1c9183132b60b7811482a70064010805f02a5327e9cc90329937203c1518644992b228c96b498b93161eba3d0d4950f4131ee9af839a82a7054c0d24c5f85160a5c0164c599f7e) (q (ReplayFast.packedGroup 6 0x33638a80cd06fa2524002896d047a26042e785511522305c4f78441107226fc55183a71376052c013816f0bf20e642ed89b6937f25c448a8221228229824c0c91516aa1c446198b1a847b05ac1d5807b27ce094411e839d221e0b024b7c0d508f63f3a4b6c0cd0e2a2524002837d16aa174c9a6891512da2c6ca2e8a3b15222bdc220896f16664b445ac496f93de20e42f38dcb136525b62cd923e92930df4066892715b611d4423891486fb033438a8949000a26041be896d0b9e2a4460b844112de26ee09a8f9e92df045c335896f141525b6335896c936f0f3c7ed496d9222470458b437d8cd625244c0891106fa2a7c110896c930319ac4a480cd0e2a00141d5807b27ce094454f821d12db450452e494986fa19dc066871508ea249c47493d5129229d41d38b191c160e2a4a8c8391ede052a4a4c927019a19dc23a88e906fa08848a08a308beb4d9c0a6816f0df50df61be866b019a1c54002896d0bea24444a48b310ba6254458b8c93182e282c08b896f86f60d8c52e4951a36e2ab48968a0a929319ac5ba881f08f611dc5fb859b162e28ec26e437d8e2a033433b866b0bea249c4a488e906fa278c49d9447178e28c249dd3d50e16154460c89ef114a21fc4f3865c924f11fc98b8cff26064ca49c0918d005a1c6403a831d122712e402a82bc903f179c8fa45f582d611d4002896d075601ec12281a688eb05ac78b8474859f04d4016414186ea449a066c0cd02822d1c7d2866b16860df45018cff027a1c0458692c30eba24220a0c0cd059e05047bc8147181e2c6a1becf7914ca4f5440f4141859e283c0668715028200141be89150b422f8458d85d726450df616780cd06fa164c7e88b1a86fb0b3c0668fd10f72482c58d4141859e03345fb85930b3a050458d885f15b50b3e06682cf02720db4386866b1ef2299408b881f028e4f5458b815d0e1e156c2b6854926aa2cc42ed872b0b9a357c2de42cf86fa19ac2fa80cd06fa19dc167437d86fa033412183a90e2a244c6bd80049227090c1d4816b114204dc039819e86fb19ac066837d14ba282c48989110ec6045c092907d162d244e38a80050cd63f443dc8ce3162d231e099801886fb19dc066837d0cee03341678a730cee033438a88c7071629d45fb8e970329231e98b807b05820afc9c1831b208e44941af90bb1b822eaa1bec3ab059f2fdc0a0c7150b2637642d088fd027b175c67f88a5182d033606689711276259c4b786770cd625244b6931702822504167836d074609b41cd89271b9204f416482591162089c74c42cf92ce24b41b1892d06f6045c3dc88b1109a16841138a3b25fe25420a0c0cd12e219ac4b6867712920e9c67f93030dfe2314a0b9218819b03340a08b470cd62d0a0a0c715019a00141678b550e220df438e85930b422c6c48a81410f710b3e3358a5d059e282c13689bb118e49dc54f48c78cd64ecc7cc81410beb4c7c48842cf8ec6045c08f87b91221033616780cd168e2a8c11285f51f0a283c1be8adb0b3a39ec2ff9077122917d61b683a317860e5a1becf8714c1033616787150cee03347d2838b228629d2066c2cf262e033452b8a9906fa280c1b683a304da0e6c4db8dc9027a2d1412c890904423a621bec36306f60df408f83ab12110df61b18c8f06f609ec08f8fa0819b0b3c1be83a301990df6167837d019a0eac2fa89d9118e16846eb45f5991e1d8c13d81171a9e047c46e8225244a33fc9818c1721120c9c312873d1176466417d437d8e2a288c59589131bad033667f9303118a033466042cf86fa2d1c1678bc915b50b3e1d3837d14c226fc98b807b16320b3c48a437d874e1c5433b837d17ee06546ec88a102d604fc03981a486fb0e9c98b8b190bea295c501836306fa38fc484437d94060e9c1be45f58bea274438791fd0e3a2914489c5a110be23422fac9811f6a1d8c2fa811f12253ed698f88c68beb323c13d90b5064e1a6c5fb92910bea1b3a4c0c3a700f60df416082bf00260c9c1a5827b1cca260209ec07b027a3ed258cc36d27663e7c3f7c10307350df61b1807b05820afc1a5834504f60df40948fc70dfe1be437988c5117e0f3c3f789a513560b2458c4fc78cba197c23e86ba937f2d6416082bf064e0d2c13d8e65137d3ed67da816300593ef61ef80d49f6b0a3415f413d853604f27d4c83910ed3e965678677168d3e8699389089f3f20d49cb4f998cd63e4e38a93fd17ed3e2e19891029f0f283c1b18e3f122a517c1bd4f8592e22c6c8fe8a0e9f07156c4554f7384a63f927b8cdb71ed31eac70a4f5d8d360f527a9c5371a353d3e1dc8cec9e7745245624cc58a9206bc6624407879e0874203406184a2018278bc5e71b7d39fe1f4821d1cfd3afe3aa89b09d2f2b3ca248fd111d139fe985860a9cb7027c95a4e5585924bca71ec34b27d6455a676c75919d938c634d81e69c4309d416d4e0ba276278a703c7e70801380e2a888aa9bb32b748ef8ace9baf489436490629bab0d041a680d49b5f03146b9c07d057933660628f8a89d713ac66c84e909ce381a66ccf1709da3822275ce0b1e4e13ac78c405f80be07ba654c67111da16845694ca59762486c1184c95857e325415d4c9b857e0aec0248c9581ea01f21c5c38b146d1f9e1ab87e68033006472a46fb80321bea63fc0191bb131ee00c8dd49883006462048778032) (ReplayFast.packedGroup 6 0x259c48482212282295a468c8fb0f4617dc5fb85a111a20f443c948fb8f4608d44b4866f0bee274453a8a2311f6175c60b8117028e1d8c4ec48fb947629fc2a888dd0b4209644a0913b044627641368995011223ea3d1ca33046a25a433785f713a21e8ca1489f5146128ce11a89690cde17dc4e887a314e908d64b4866f0bee27440668715146637a40ca823511fb24242c988fc946748fc4b44a0f82de4d9a11ac3ab00f6513c11a49698bee27440388b4312d22fdc2d0859d12221e8c56b4a058e161e8c51949698bee01c47c9490b888220fa2fbca0f0cce274403885f714b22a6c48583d117ee05742a88d5512d2175c2bb8117028e1d8c50245f7941e199c0388a5d17ee168446983d107d217dc7ed4a5d8cce2744038931f11bd23ee6fc88fb015129160ae8bf6941f03341d58a0f00f6513c4e8823580f60eac0b587a30f724f9c9b082d31dce4d742c5847b17f208d4a2c4a0f80e2199c33a8ad1141e4c7c4754a33a85250bc59e9398941f01c433a866715a228cc33a866700e2274453b8bf70b262b04a1489f58bb6405a4f0c5c70e7d2746066875700e227444fa83590dc21b6c39e87910eae181a4e8c0cd00e2283c4fa83dd1fe2274438682f1272e0db414686bf0a4a149c8c6887693a303344fa89e1141e01c41ee89d10aa21eb63d686be93a30e9c19e835907ba1d5c370873d0d1a2fc435f93750a4a149c2908fab22ea20449db934713a24abc0f792d9008612da4fad321019927861d480cd00e20d644ff8a0f0d2e1c5424289e1079e27d429390f91c6d283e91580cc941742ac28f89de837f15640df49f58eae18dc79680d493c31d5c20149df8aa6172423849d1a762500425b49bfa762500425e49bb8186031c2f849b78e161c14398857693031c2c39585530e0925be0d78f6c91f7114c47d84bc924f13fc01648fb808a15e236fc6df096d0b3e0a482ce91cb175447285770aea111455348e58baa155427c8aa708b215f22a1c4fb0a861402461c02103e1201e3aa8d8289ff507c2bb40fd8eaa0fa41f3821d064e03f227ec8070c0d0aa63aa865880e303349ea807700e20e9c1ac8b19067a0aec160804710720a941cb839b0c4a4ca41ef83dd0b0633fc24180d50c32402475088be80e32fdc06682a9118601c403b84fd09fd230e03b838a89ff4a7427f44fd80e20aa4066807727aa1d541c588c311ca13f2461c59b0b2e230a472c9ef18aa118c32cc68d235a1edc75f4071819a1964038865d0cc21bfc2418d31124d01c634b92b9019a196434b8bf70e2e468435893d5230601c41cf85830b0e3b6c5b64071a7aa20e403888b88cb32fdc1bb82a9019a01dc47d8659186a198447284830b0a0e7c10d89268cb32fdc15480cd00ee23ec34b92b90d62154438593d50b12514c2c389490cb22db443f8a2100e124ee39e87370db101c61c88070924f1f8c36d491393de118c62a48e58cc2120c32e86f30dfe400c9ea858928a605bc3f189350a2a20740a2830d14320af22c1c6ff0b06197a450c30d0af5145602a92aa80e31acc358839d02e203543f1807105810aa6066847f2606126486e86b3055214549ed80d48a2b17ac2f78514855333fc37f849908fe45d49a988750fc601d4489407782d60eac96188a114e601dc61a80730d660afc9b08051033d01de1d38359058242d40238141055227fc03b893507ba3e3406a438b86da0e8c1c544ff93c219d450144fd93be19d44fa4475897e27e21c5c39707364e0c10b910f268d0aa61d587ed11ca0e7461a852502ce1acc06a87e300ee0b02066c715019a199c33882a9000a0e2c11e8475155213fc5908c1918aa045c22089bb09f913fe3388667074e4cec4bb891b0ac6166c73d934b06da4d9c0b78d591e2e152459c44758cce19c411e891b08ea2c8427f89771aaa0f4453344ff8cce19c460c8117192613f69a5876314cd11d63338671047a246c27e859b08ea25da27ec6710cce4d341ddd1c112350e2e38a82a9000a0334338866716960e2c1d3892712360eec2d08b210aa213f44bb82231cf64d2c9cb82f1051a4c6c2fc44fd8bae4f4c60b925f26950eee06686670ce20aa438a80050716249c48d83a71696158c2c984fd12ee088c8fe934b06da4ecc9b38029020a0eec2ff85490bb62ce48ba85c508f632c227ec2a9019a199c3388b4b0b261c54002838b124e246c1d3893b269613fc1b69397276630fc031811709fa32f459c44fd851a09ec39585cd111e357c5af8cc32186078c27e8af692772f1c5334927874e05ac03d8485098e4f9c11d896e8717199c3388b4b15520e2c59087a312361684113892712ee096473d8ea907464d2a493c5d7182e045c0a3925326951e8e1d5807b285e3f44a1493e708f6336441282c0871719c4333838b169511d638e81211a7d0e2e2c986710cce0e2c48d8be122664d2a1c5d20b0f710aa63d18715019a19d415484750ce20e9c4b693d5071623b458c8beb178e2b0c60c89ef127625423d1c715019a19d415484750ce2249c53c88ed23822b0c60c893b022e44e411087a3159619d438a8fdd07150aa615480cd0ce219d44b68ad313024c7c4764981874e12149618a73186a43741ef84830d5e0352154c0cd0cea25b45fb8ca907560aa24b6ccff0df21bfc23f90dd28c24e048f688aa929300548c1437d8bae1c0c41c845317b5)))) (q (q (ReplayFast.packedGroup 6 0x4b44482428f87762c82124c07100ee06943a282490cd62912124c077034a2fdc11ed4691626168448041a582d60eac0388709034a0a7c1478641047a01ec3dc81a7099a1bec2c4824908ee083c41c85f1136618e425e464180e20694147829f02d601dc3a287090c823c5c09086fb0fbe18f4935872f10ee22e42ed87fb0cd619dc56f8ac9158231a455b47fb8ff62b2c5618ae518d22ae23fdc66f23622c823efc7df08323ea2320c07100ee1d14320869110c6190487c85db0bda17bc7ed88a117ee1c5451583d114e1190603b807102d61d1432087fb085a048431e47fb8ff619ac33b8ad11592217456047fb8ff62b2c5698ac310bb15242c9856a8ff719bc5a58b2116721674809464180ee01c43a2816b024201c40d2828f053e05ac384884511e618f20d2c3ab264e05ac1d5807100ee1d14384885d0e5e1a4453287fb0242190495681a500e623ec550486391ba234a3fdc86302d61fec038486380e2217434880770e8a1ad41d58641255a218c469866b0cee42e45688ab70a6e3cc2469c8d315a62b0c5658ae519922ae2431c0710e1219040b589b310c623ee41c88f388321bea46ec66b0cee2b4455b8adf251e2b22469c66f16962c8457f923d1671228639a84851e6a0352431c3ab00e60afa42ec16b00e218fc3fdc07702421d16384861d251a33fc7b593d513ce120c9b5874510361fec35d481b853e0a3c01647fb863a49cc28a8dae8e8b3dac241928d0756504c539458d82b64dbc2a04499889a218c7dd84b2834b05ac9f381a5048a3162199c6410c8a1bfc93743138c820c4c30f8621059d05b63498a3480ef01c43458077066643d41c487450eaa44c40b687550d1615740b785890bd221720b6c35b0d160e2495d8499056205b406a43338b1a01c403b87550d161b5c199852710a50cce3aa868b0dae217434585cf0666495c27c87fb10fa1ac440d433380361174403833290371c2430e887f0f5a2522403c87d0e1218f437f86f911411eb62a88d308b1b01c403b87551ad601c434580770eaa44c49df8715019616344038c1f0f5905b60b6839a8ff71d543fd458da0de163422392bb0d161d54370889920de015430e8f8d0e12206c4228b9b1a1d23461cf8167952217240b38588917701ec1d582c2909b00847bc483182de00a400d8a3c80ef2fdc03b80710d160e240b7855d0b12176c38b874522da1d2a18cc2d70632448a0b3c21b25d1058e8b380f1274d04561d483df02ce0e72066c4b11ed501de03b80cd17ee01c434592570e2a2af443e86d509f241ec01640cd80e21a2c92b80770e2a032c88280cd10fa1b5427c8aa7107200b40b181151a6e2812066c07100ee03343458c1f02d6302c9b8812127321064806481b8d164034516863e8f0f1544605939926e11c46081814b00a20cca2dcd20905f915b62a889b689b721f431e86ff0c42317a199c6450c7e117440740cd80ee1c5403880cb0d16495c8af80cd02de00b44078447201903368af868b24ae1c2409086fb201a1064066425b8c8a111c41842358c422a9a090c61f193d033662193910f0e1b5c1ad834f0e6e36aa05fc0c701a2096a03bc71500e2033483792bb00aa187434587091f1a08d403b812110fa154442284db10fe1cb4a1593830dc201f405f42358c3a3e34066906f2576015422b8447107201dc55e823528561d7c9c18ca2846b015430e8709051e21da066c75720de4aec02a861d0d161c247c680cd024221f42a8887f28560f7c31b86e082434f5423040cd8c3a3e3483792bb00aa115c22380cd157a04843af942b056a40246514121a0de4aec02a844710721d5c3458cd10b060e6c1cf83ed0dc103361d4816b147901c6066823500e21d542a88d3110a6176c2f487e3103503f62e787550aa234c430385e90fc63cf436d85b90d7d01c6066823500e21c4446989d1046a0334388829511a208f4154812111f621341b683a301fa0f3c507839882432a1c4a0899511ba29fc2cd8121011215b42a481db06662a3a426c84d029e000c45d88f30eba25644d5808915d523ce4f6892c917722c44798089117523ee6868c370979234606682350e2201c446888d38ba64f7414a8755184a0aa44a686071b9e179c2f487b70fc61cbc36d85f72736072c46989bf07464e52469d2d928fa4aba468c8d10cce08d43888071047a234c4ad88ff1aaa0f4452348d3846a08f40388667019a08d45fb859b01fa0f4446948d18cce1c444e880711512250c4e880710cce033411a823d0552237c540859b024247ca388c07113a2234447d80cd046a1d54484866f0e222afc4b48bf70b3623a416983cf0e920f9c73f8697064e24ea4b4c66f157e033411a89e30eba23a40b582a91e2e2ad456392d115b1242603888d115ae46c458b48fb953e19bc53a48d18cea01c43338ac1046a234447d89e507460db409c8f79187e0e14475811700c609ec56f8aad21862b2455b84d516e923ee33a80710cce08d406682a9156e10e43ae88eb075605ac122910b022e068a468c67500e2199c56080cd046a252c46889e504da2b7c4cf8807156e484498284bf16ea2b22403c755100e1a349188d0e91a319d40388667046a03343ae88eb02d60aa478b8ab724722b223d1c36d26ce17de7e2936a846b17dc11a88d10f462eb450185d7182e472452b47a38bee23444e88a990f46) (q (ReplayFast.packedGroup 6 0x1d7e5d68abd0ebd128647b84a1095e128c2548da4933b3ecc7c1802c921b393c6418e4491ef128447b84a5093a36ca47bcda909563d1a476c5750e7a190a256c6191339128625688ed093e12846da48ed9b62129c7ad48e795d22aec29b8ad491c723b4471853711cd23c647b890d0a6a23c226bc4d701a927664918673122d274630e8cd10e5e18f24dfcf61135745f48aa48f78a6614ec47b464b9356192c3268f2493573b843248eea933f3cbc78d84ed1c191d4e55c8ab70f8e2ad21dac3b50ea610224cecfa70719266e7678db502f639e2256cf491e8a12b46d343b380a611920cbc3b30eae065c7ec45058a0a137a4cac0c5019e095a4bdc54108051ab67aa8f4d0d023c0233fc7430cfe122435645818eb23dca24ac581092925de7988f270d023be21b7c5d511a21e942bb8445026a0dbc03149718d2228fa464c8c91ec23c2c3638f5a892b367c79784951e4510ae380842a92d30b244d749678a662c12416cf251dd6193479b4197832e331a374c56b0dd218c23ffc16b1e2d028640788391a95006641684570baa1a449d58505009a00643ff80a1018e138c7e144d18ba21d5475f84d11b9e311a268c4d1235919be347834f0cde0c024adcb2d17121d8a4acc42d09e925360388ffa929720b422b87ff054600624a1c80f280925065cf80ca82c74dec0b1493b88ae2102496c553271a42aa48fd1c3019524660a28133101d22c645891e722522a621b7c70306dd048630e81208b33121c2cc49098c4a1972482c31b1ba11446014851092031cc46c442498c3e092247fc555143523f616f8e12884f00a4213408b8062022a47dc36d26cd23d61858db88a3700dc28d45e1864e17822d3c01d0b4d11c62ac84708b3312b42cc4769810a1da2475c8eb26ed22c64a088b1044e259a479cf1b1e46122479748eb933626742ce89a891bf1a5404b91108293052438742ff86020bfc1a082dc89bb277c26e80d102aa282a46ec3410575235e40a838b80a6119a10bc38b06da0e8c1cb839b042e0f741ac9343058203cc14f8a5e842f0e2c1b683a3072e0e6c10b83e1a48e0f82466d3a105750e2e1b683a31fbe23341c583a327aa2c6241ac36d07460e6c386816f25fa20d21b8c2cf106a0e321b7c36f059e0c0c1b848cd919a33fc3129317109a234e1b683a3073605ac50748d187621c0c2ab855500c513e62298441059e13e485f48cd86da0e8c1cb9303282e219a464cedf1b5922f612585d326b62e3a2afc5d703d511e63118479087e157ca0d48b985ee2ee2335c8b90cd650c245cc9770cce25c2227c34b1e9d059623f927b265210fc227802d02ca314a450c451181121d62208a90832713e40c9814b005a110400c41938aee064c553486388fe21d20aec15d0cce37a447e485d9b8e084c0aa8386908f1a2c3848be690870e1414d828d106520de2ed9372870b0e141c6814306e120ce0108371070d207e1dc8cfa851f115c14741638d1e0d3c89f829902c60c02403c68f08ae44fa3fdc16502411f7e2dc82fa8f0f1a5c9f8475d81de0bf223ac5db08e91d160d783cc8e3b277c44f47178d2a28fa38ac61d24d91c4629988428e1f1c2c701466f8f560af22c0d37d1b36126c78f41118aa217242de85c3130217bc08844db829e000a1dec43315f10c4e49a865c853f1ac4241866084b70ad41cd4249888e49aa0d2c69104b501de014855d20f501c603881a500ee1144124829e840f11441de4077840e01dc0388bc50e8a0c4c3359296862727a43378a1484930a741894207840e19dc3358377034a01dc0388745053e092426d858108ba112441c870f107e188492b872f1a951c3e2a88377129639ec2d0907b19be2b422c0c07109b61c3c38e85a118aa2b4214fc551053d136e12488ea893306ac712428f8bae1a4442894250266201a103c1a500e2081c2288887250e0cca103c28f00ee069403882070cde126422b8ae515724b4498f8acb0eba2b4a24cc077034a4c7c62a8ad2840f0a3c1038077108e2b82147c20706ee0a3a1dec837066615542ab881a851f06940388551051e0a7e22888871c3e3f0441b873d0bae1c0426d871111a10a3e0d2807700e2092448d866f11d909266bb87870e7a21f2103c0770e8a01c20d2c1a500e201dc3a28207049219ac5e289f6834b01c403b8745034a081c124866b23822f14464424980e201dc103874504921ad44fd8b2522f20e8c1b6826d135a372452482c91df909260388077034a09241038745051e0a7c2cd807100ee1d140d2923f051d0a7e33788cd053a0a7a1ddc3a7069608ba103c07100ee1d141dd866b0cee09241038bf70e2e166c5608b1f22f21264576875d160e13142da8f750d061ba47b683c3148d081e03880770e8a0eec33586770492069435a87152076246424c88f52522176c10388bd0d2650e41c4816f1f29081e34d870f0e920f3c94882070bb620cc1de85f30b0207348d988df24ea42241e9850d0a7225ea2c0c8ff0d360ddc0a7858106f6442c71d86eb1b8a0e9c93a88de8c831a4c6a444998d2212641c4816f1e2d0eee03883bb04f601dc0d287450c8248fc3ef859b191e30f23efcc8f11ad1d765ba91ef103d1906590875d12350eee1248071034a01dc3a2828f0cde48fc14f859b15862c94307920f15de12fc9688b7516110a7e48f88ed241e183c25f88f716ea) (ReplayFast.packedGroup 6 0x1a341b683a300421d5436b8ff3072d02c6010894d14ca09ec1368bc50cb60ed4058812d06650ed61678a65051a2f140318005076a2132199ca6313823d945ad42cf91a60a9e532828d059e018a0c6c32723ed053627c82bc80c749fc03140fd8f9601f2031c3a304da018c532836b051a09ec7bc8117178a2eb409c836d129a1c3407e884308ee053439588d70965053699e885c81fb02e422f885d0ea62af42b38efe80c7018c1d1836d01fa3f645e28fdf06da1c340a687a308e103f6031872b06da1c344688f7880c70a9c1d1878907460db407e8fd9026a0ccc0c6806286673f6409a836d0882018a0dec451066503f62a883a306da03f41db87250e5a1cdc27f8d4b281e2a4207ec3a31e1a0084136836d129a1c347ec8117178a1ab40de80fd0cee20d435e88e70c2a0b4c33488e291cf29a44bc8fdd16750b4e5738abb25a22b320dec6b50f9a001432d8d71037a096441a86bd1da102e616980b890bb217435648e3a48a2bd44aa8a4128062bca1b8c3711609135e26b8b5a91a313746af89de916326bc578808912b921d6361868290bb18d4645861516c120d647088c111f222d493c890e90672c742ca8b488cb72ac4552865b155520be4c388150c4d19de4cc8947150619dc6a64829805a13348ee481991e2238a3e5d383072d0e36346843f08ee51b41c692ec8f471c3439887a28a87357c2a14015802a056a3a9c9b323fe2dd2238c9b323fe11c2369c633116112e602784b88d7b089c110896a85370a6c33b822712d51ab65ad8afb16ae4b4459a42cf8aa20094167902a8cef238414d89468ceb2b9c55d84c51599196e557930f1331188e6ea82bc8ad3248434d8922832f065c45a45678ae212b227cc049245201f226bca630592270225cc4b900bd0ed623b83b48973029406181ca877b1b4c1de44ad964e25a4525449da2f24602215c7030855123633281e689171cac7c844118ae2159c2b543f7818a031c35e435f863a0d7a11cc01f005631fc26f4195832a08e432d43b5887e12ca1d8c3b524ba0ec47a384911e810ed672c848d1e8a124c79f43b1893a122c7a843818d362ca218ac82905f50b4e1698b1d086610dc57d42d3886a10dc578429d9ec6239a14dc22304422a7212bc6651245065e487822511c104c609889d882ef1cac4f041318cee19d448a412d99ba1f1c5b040b196ca33745ae4021804201ac1d88fd9025a29941b6826d00f64f9c169900f07ee15a44bd819680434ecc010933b14ca0e041d880210b0202c4507839d07be0f7406a81310ba217a46184131876202c447d806b004229941c08a0f073a0f741ef858101aa0a741b4813081630084532828d016104c623d84b2816301ac2e784f911a215d2010d3b3272e01ac05883b1244e0f7c5f8835902ee095c7f7872f051a04c41c0870d0042223c0c6c477096505de03c82c081630634098806b1f9a4e5c1c0829b051a1c340bb83dd062a0ed40388f9f016212b21dac06b272e0a3414d818d026205dc1ee8315053a0e0438683b50822189c256c477102a12ca208d39702ee01ac146829b031a04c41ee8315076a0e0420840b18f9a02c2208c70d10ed0ed635a80390566130a18ac47f19fe19843118fa30d7505de9cb838102ed065e146806b0e1a0ed20c6d39707020ec43a9939705360a340358551032e3eac0c683df062a17e42e485f0831b0ec49cb83810ad20a340c68314832f04d414683b1032e102439b8314832f01ac14d828d056600b42208196876b3e7c4478196871b1cb46af43879752248a1b8c43916510c561d8806b026a21d41b842d5837e135c40842698e6e0ffc0f6419788ee12e2035c1970dfa1cb403583b11f720e1c1598fa72829065e1d8806b07c61c340cb939727660bc41b682b31f4e10041da82a707360f3c3d5807d02de2f14136828d018e035c031888f05aa20d44a28b3d1abe00141c683150d5a3c047778f551e0e23f41344315862a1dc424487e51356206457e8f031de63c3c70a8411149d0c567768f43062a3d2a1c6cf5f1de23d5c18a8f50832f4d0c0358fa7095a065c1c64385967a162a035c06b267601ac09c83851f9a1d7a1c2c38506da0ec43e59342870b4f1c178836d00d60ec49e9870d144e4e5c09c8843106a2cf47e6838481c7038c28d481995be453457243858d6a2af400280b3137d0a861c28291054220ca1dec3bd163506f662a8815122501ae1d8806b037a1d64204825319da4d1a0dec81907e606f240cc06b0eb20ec444d93e70f130db43a9ca0f0735198e4e08673139901ae1d8835500d51416164893c86df1cc4395872f02b650ac282406b91ee0db417893b3272e01ac1d8870d178a0a341b785f711f60b4c0b583df10ba21dc26691ff173a4ba21b7c06b07620dba035cfcd076201ac1b6870d167a0bc49cb8bc504da0a3447b87892732157440c85888beb1ad4331406b85e24e5c386828d00d605ac37d406b978a01ac1d888f7000a0bc49d987530be91f2e41783968ea74ecc09a836d178a01ac13687cb272e444c146827b07621c343a9888f133d23de41a93968bdf17bc06a466393563cda035c35900d517d61b6870d0be916b649a866280d70ec4035836d1fbd01ae3ab83b1080610241068fab0e1a4e5c9d982f106da077c1cd8f8f02de15446a5830d084a01ac863452983ea07dc29490250b59))) (q (ReplayFast.packedGroup 6 0x291c16381cd06ae0d141f180d50a46149c03f81ff03c602043b381f91bba39d46398e7681030c5c04082031cc20f6e7318c731bb502067588eaf0826002c75a407f87720d1452383570486035429385230a0e05cc895877b0f1e1ddc86c87750f7a414c032819f00ae0b1c0e683e3045602040f1831700fe3ac47578eb31be22e8c209940d09d21a9c26543179d8e37f40188c711d9901fe02b831700fe2e8c6fa408182e644ac3bd878f039a0f8c11583b9068a291c1ab8243080a035429385070efe1e5c4e18065033e04dc02b82c7069609a405284e5149229140408e6307b639a2524ceb31d6e3ad4361853e948f019412183b9034f08640d34a4587c644ac3bd878f04561dd4839878b1cf928fe07080e51d4d0b1e28f8115822a1f9a0f4c18f058e063c0f4496792ce261218cc3191da528d651a927f1ff62ba251ad27f00e22ba2519cc9915c528be08f82231fb928b61668d10945730444f542a394f60f4451b429385460a4c0164a2781de4822511cae30d4a2b9a50dc30720cd227e567822714e9155e0f881ed020a5002031c05500c502c62eb889f266a422c2ab80b0942b01c469a4a0f82fa05fc6ca431984de0c62505c26f00420a92502c69b25021d342d58b2c9407430c13d90a1141a1a5c98849fb8df250e2246c699091925d68e38cc292d30a1452648df91820b2446c489d913a25a44b5489d8aa2227446f4969804a17542a884ff12d2008481581cd029620e49614969a05604bc46fc021141215443d2842d205649845a485d509fe009451d883912d2009c86f88290b160e7c10d8523169e322c13d82851372375446f8d7292d3008450485510f4a10b481592611692175427f802502962d3c4ba89b9175627ec119896916a125d6142897493f70d3c5d5823092eb322c5a7418381d640644ba82df09ca30da0bacd7d1c2e27ec0ba81831b0127ee70b8d271af108260f8820903dd25460b0895093ef0dd47e448cd86d623324fad473118127b639b84089363009c00d82a490ef2f047658ed10d8e3a7a3b0c761124518f622886770c791886310869305fd105e20b84048fbf20e401688771a6e238a321c3f30eb9188634986210526190a3aec75d0fbd0ae614c860f0d260d2c71e88310572239c4d849e9a85e11dc553499f9e420bf2104c2090f3d093612689ff133d27965d582f893c30b1494d48d191a221ea4ecd47701a9238e1ba88e2937f2d8c5a08b0525a22d924d8c073136126ce2e78bdc846b08d4460460d84a21d643a385db0c1917be3e686b51ca108d647c814f188a029c74688b480231a2c427801110fa08d2126cce9049a08ec2f784b2933f267c25949b1849200b24cfc72b0e161724465c7031aed1ed630e928d0cbe14943da893b0fcd1ed630e8709251a279c3da865f0a4a0aec40d84190c7a504c087445b8a76232a223c5dd0bf90526223845b107104d609a8148930325f40948b2692f72c8c094897892d30b149794967935e04a44944417882e100a4a2c28525f11c0e2a8865317b90ece381837306ea13fc2bb83b3029524ee1ef8171073924d6494811f118124b60d78a0092334ac44f5420f957a02e422f829d1e8904360b8820f02191fbe0b088fe896f0ecc23ec14508a6508a1fbc3750fdd0c8650e8665142d093603d8021090a196c3dc8ce9047609342f7832101aa516423d84b4828301ec010814105824c9c08a87e708fa4ca49ec84b686bf0fdc1af490b8e6e101214ec29d16a2259c57448fd84ea0c5247dc051054917be0b584851b7e131c2f685ee91ef114c40e442b890210aa478c16b0f7204ac09b802d099a11dc2c548e786e63f7a3eec7dd17a5238e2ae8cac91af156c016414182824c5c5d5932691a728ec2ea8d7688cb42a41cb40cf819e034435f43b3921621e204dc4650766026a468c09f0bb22ec446881ec918f0a2c14b88c717551ab61a586ac91a304149d843e58ec60f9444a48bf850a0ba245cc42d103921764c393d885bb0b7417f484d822e06bc0ed4843847612ca41ac3b9069633ea410c285011238023fdc57709fe15d4a03814a8aab172449640258aaa00920d6c72b1f764dbc0ad8523035a43220b3c55102cd1f2e01088be8f8718743fd40238096008a3d1c5c7166d1e261b98a2e8ebf07c40828e288ea71a6c78442bf897e13c207ad2bb05764a3415f80f506bd0c860b7855d25d109de1a787c3057a09dc25c832121d107a661b81e88e3b112422e88390a22203c4c042dd80960b7235ec55118bd11c62e78d7708e11ab61d48243081119de37f89192845196e1d482431af518563ac88648acf1a9466640b5874e02d22a1c45d0892028226ec71d113e495420d84dc89f3175c92144c98496174c69144b9a86e228c85488c4896715440b592e888e330644f7855102c241ec0a5442182d6068a1dbc34b0071078607a830082d305a40f043b58726056a16ec3150842031416e41778eaa05da1d1c75902ed0e3640a82a686673e5c41089b0859f241c26288f8854f09c45b440178826005c264428d8a3a4aba026c04d117109b63808c40842f045c00cc93b0031050e5a48973044a2a92010c217004104b621b84108163017c25c92d880c7013c17f4021a5ee018c010870d059e176415383a306da04e47bc8bc514ca050c14680b10d1a04b4426838d01fa1d7c2a1412d80c6) (q (ReplayFast.packedGroup 6 0x29a41b1812b06f6323c08f827b27de247205ac7cd026e02d44e341378d2e29a4647828527e22d5a08ac12b16c229a44bc83df07ba04dc3e686b502aa04ec0d78b3b022a285c1d081a31df90456534897916c204ac09b87cd0d6a055409d81af16762d8c1ee83df0229055609b8b6316c20f741ef812b14d205540e393b3142e045608a81a38592068c1a889c68347134c06a413b94d23a1c74782c907420fb44e38a1717160bca09bc3df02561a3409d888d14d22d844e382c912f24dd49cd86790a4236ac09b85cb0ba22cec0e38b4d0bba3a1209dca69141a09ec64780ac826f06ac0d78deb167504ae53482c50256285c8ad813716c61d5c09d834910c904ee09b8b63016a0b6209bc12b142e0b1408a412b86da0e849cb826f08c90456534897906c64524591811511a6247208ac97916c21a6c08f80afa2a61a12056c021142d0296010894d014a02b43aa86070e7a1b841588728815b02b43aa86070b8e174c42991ad015e18a405c811502562554579918715e104ae08a875510a646b405680af0c5202e4052827b0c0e174c09b812b2186260209bc12b1a8e48da095cc8b164d045605787550c0e171c42991ad140227c44fe81150a9248da057c0a50eaa181c2e991ad0c1208740578a11126627c408a8d4d0532261208ad1ad13e21d5442989fd015a27ac21986070b8e28042a485d31266004c262923b1ed902be3aa8853015a181c2e385d3235a02bc08a842d20de04ac09b897b027604a44aa8433129d04ee57892d1130104de8a580a482572c2c57984331599045605287550c0e171c2e98853022a2c2c4b28129229504563aa8853014a181c2e991ad0c12087434b914b188a09449e88115025215244aa8981098a3db41f583e90d0e06dc27941158ba6311412893d1043a4e1c1f440af817225cc59a91871639029605687550c0e1cf405292b70c7e40d4454918c814b312c3aa86070ba646b430480a5069e15fc056885308be171c05c80af0a4a3dfc3f1892f029e31147258e491c8e24342548aba815f0ec495b89eb15ba2aec4a789a101722082056c7550c0e1824057824f125e1cf487a8347015903a6106839c815f18243aa86070ba61cf487a835b06b20954106820b0f0a1622056c30f1f9d02963aa84fc81030084009407f86422842039c01d2821002e1ac83450e320d1400583570772121c03f807301020b1c1a5811501a202941d880af186e13e47df80ac815f0ee403f878106b2002c24380810cc20acc05780050d2218fc3e181a4815f01fc1dc8f2f0772002c0408f2309220ee40408136815b20440e540a58566090c0f484870486068c1d8812b0276169c7d1841d0b1502060058487056601cc1a2835707720b1c1a581a680ff02041dc8495001701fc005824307720d141ac8d8f1d4e01ec51a8eab0d861c64756407f80160ee4056807f0102365a03fc0ad00fe0214163824307720d2c1ab834506b201ec03982b3146a02bc4538647035202947888f1f1dc23b5c0fc850901d2200a0d4c9c5071d02be03d82b300e60b1c1dc834b06ae0d1405781a78a46029410d8a6a814b148c12184050e6a1cdc06a8fd1042a09a40f580a50256069440b946c815f3c7c79186c31e4902b603f800b07720d141ac84130e3202b423580af0566192c76e8ee90fb63cda057cda10c92367a056c359068a0ee403f871908d6002c0b981cd07c650343f487eb0f1e40c405680af0bf636742fd81378566098a057cd9b1e620acc7728d6d1db1020612183b90a46069c3f3407f80fe0b1c1dc8173039a0f8c7938f1d01d2148c3f381f3042a08641158e89131639aa03fc00b058e01fc1f18173039a02b43d987970f5e43341dc834b1b323c9c03d807301d2142c29e8f2b1dc613943268c3708de13e4275840b08c101fe16383b90101002e1638243077205cc0e683e3147e44ac3bd878f001602b403f80819e4e17ec794407f82e60ee41218a3f22561dec3c783e3039a002c056822b03ea1ddc86c877520a601fc0dc83b90b0a3c7c03281cd18e617ec70881a91d21002e1dc8243058e3a94523800b0102149c3f3408184860ee4756400b8772090c5238a3f00163a8c29187e6801705cc895877520a6090c1dc841300163aaa03fca4700ca0b1c12183b906960d5c0cf813700fe02bc07080d901ca3b0c6fb80a50fce139429185271d7a3b3420980810fca1054265868127423a6a040c00b1d9501fe12183b900ca067c52382c702e607341ab912b0eea1ddc82990d900fe02040fe81e30fce19e418b85231d4a07fc6398ea683ff37cc209800b1bf507f6040807f02e644ac3bb90d90eea0b1c12181cd06960d140ff838f04060c440fe83da86233a0c6398de483fb0c5c02b81fd17460c4416c8e9b18e637b2101c24307723a920ffc08100fe05cc895877520e6090c52382c706ae1f9c33c85070a4607fc740878b1cc107fe1a583b900ca090c0cf813706ae02940b9912b0efe1e5c3ba87bd20a60d147518ead09ca104ca0684cb0d321a0429f82d91d3502060b9912b0ef61e3c1dc81cd07c608ac3b381f51cae05cc895877b0f1e07341f1876700fe1ddc86c877520a6090c1dc8065033e291c163835703c61f9c33c85231cd602046f18ddf0826002c6f04081806202342748e6c80ff05cc895877b0f1e1ddc86c877520a60ee40328243033e) (ReplayFast.packedGroup 6 0x13fc8ea85768f170fbc7d591828f0b362c0c38e668e8b0b143a24781858e1d8c371435d818a031c1ae92668ee323e471f89f08ddf0b1c64786ee8ecf0ac436d467180421902335c76309e518062eb8601043a07c4845808712b1136e2a9884109ee170a12bc0e5004201fc09284db023e045c12b907d0cd5095e83e945112e5039612b891b1222037e33880ac81b3036407280df1ae903666c880d91bed1c6e02a87ca8ac70494885453d991e13ca0a0c3a90281142e0568d1f08772bec59a92d116b510364728b86807b00144d586b51eaa3d7c7a5850b147210343f290cd0f1a1fe429e85f30e36158c21d803d006e3dc229ec7fd0a7a36dc06f8f688e372af47b04169847605a2132c30504ca31da1a4c4570032364c02883488ddf312c2be46e3a4fe15f646c80711ff623621a4c3490af91b0e1f38c8f064e09ec9e582fa8d4f17743a6469fa4fe2534477469d93f625c2209c3830825122660b87370e4900f6244803c86a307e41a8420d875e1082086c20d0219199e1d593268c970eac4734641929a287207ec04701f9156e6e6897e89a31a3426843858ab60e1231fc73d2781059e62a81668c1b37a4419452f95222af224cc7370e5a232a0c6c27b031903d607a8630842f00d44058a1a81eb49fc07a894d0c7e28dc10b894f1966174c51b836306ee2b141bd852f022e2464349824503d6268424c8ae68a5f0d8c51a837706f6323c48c827b206a02b4519871326b2183453d421786c632cc79d40f58c7e28d44a68a3715ce0d8c34d80f5129e4524320837b158a085c29740f58c7e28d44a68ae7146e0d8c56a80f5051e2aec947837b159a045c39585110a86210207aca3515ce0d8c440888506ee2b14647837b12320474092827b007e0eac0b5864b061e4dec07a464b8d3602b435a87130c364a6c8a68e730dde09941ec854b131918fe39080cb220a18fa320c94d0c7918fe4a68a37129e18f64ad8a7a8c6318c453a894d1f9a2b72230c5510eb2306423089ef23663edc2c446318c62008451883d113c60d8c56783e306f60fa43c98117043a227c56e83ad084223a2318c94d18962b72305c3a7177917ae34580c88b4f045c294c3a90a51155e81793070d9512de2a884b68a7f253493f8a088a5f0e9c187829d251514a6121842089fb17544a544f3929a49fc52d44e39182261409289ae89b701c4a3344cb80e202b2254c5cf0f5a2762237c11f12d50b1e93f82c688d71a04009441d930a26bc4b3910a814b029420e8608859f0b3c4904469804227aa232d39f0c7d11862e7860a883b1d5423485e90bd61f8a20ac6a50025029634587550f6e1a2c3aa80a50dad104e028814a881723e4a0588b487eb264c1e8899887b7192c6dd4025804a249a1d8c8e50fdd0e8662284da871f1eac2ab43378e121902174c3cf0655078e025810503c6052a163c94d119d07be2ec809f03de08ca0a9c02b003e0a9203fc33700fd00ee0a9838f007626a43908b13058e3f2c9bd8735161a38c458842c7871e1c8458983ad02a62c3c35082c682a70ba4542815307a2290a174cfcd071d054e01089f3071e054c1d683e70e920c9c373837904f60aea0a9c38f007626a434b81531a762c4a01dc03b071d036e1069434807700ec7e68a8480772c441c7872114860b241f182df11122c4c198803b162a00841d689f3191e22fc94d827b161a03d4587403b86620b2403886cd05d21c6c368869d0d3e1b8c37390890d120bac1e6803b01b50e3e4a68b1482b33ccc7978e711d5617ec0fb87a102b10c7618e865c870f16a4271435181ce2ed21a3c0210295063e0818045031e0d1a01ec771007a13b43ee425784ae51e448b42578cce095a1a4c14f029604242ba423d847a0e1a1a3c02102a10c8620c8838862f300c600873e8623199496a430f874e1ed216cd05b08050b1e35a8f3683df0fd40f7426fa33e032a134c28b2499093e11887f71a210696124881b034902161e88a04802f01740428016849b20e41cb422b8a52178a105c5d91122247a101c09f0d260a6445182fe83ff0a6417f418d844a0fac0c6918e83fb0de41bf86eb03e7045c45c863483d312fc3e240ad815a29a20e3c4c5250106e62e981a6822b323c13d83e7134a0c9c16293e8816b47246ae8bb0815b02b464780b515560f444d2827b038e0c9c16282e1138e045417c823327d2021c17d8b0116c62d843498b57037242dc30b8b231c321b2431841c7816a440c55541b9816a2aac1e881150bae069e8a0821d07c9068e8818327171608c20aac6e524d104de1a785a4822b25e405a895b1555032631e80ca816b04dc06489c70e6e29a405a81150272285c1b1824306f6045c0f581ab1c4a2d82064c1370e6e29a405a81150272285c1b18243069646d49dd81ab019104de08a80b50a5e0f3c1d4824308120d2c4e380b5022a29a409c8a1706c632dc5b04115815a04543b18a6882570e9c4374115816a045c9d9944520fa2c8a05ac0b514d200843b18a16816b29a405a8021142e04544e3812b026e045c60c897a826f2d8c580836312f22d3429b837b1a36045c45c897a825704544e38a690042285c1b18379050a44145ab41158042285c534836312f20dec4bd811f123a20241a5824c816b29a45b08137138e0b2408a8021142e02d409583a7244e04ee35a8efc826f25e408a8021142e))))) (q (q (q (ReplayFast.packedGroup 6 0x2740a540bb903a028e074837306ea065c0168441083250bc22286fd0a860db40bc834f014615cc0b0879b01264d1a051c375032e03a41b9884b0e02028c9508110814703a41b98375005a106405f85510176157c0da80e906e60dd40cb802d083211142a880a31376161a0bcc1b501d20dcc1ba8197005a1064a178441088a1bf42a18087085a0db41b081b7029607840e1807117ee05e48f041c3853a13d43b88954836f175c074837306ea065c0168441088a1064a1787ab0dfa150c3cd82c105ee326a0dac0e906e60dd40cb802d08821064a1787ab088a1bf42a1836d0aa21c2c2e787fb0f36413c394849521ba04320cbc55101d20dcc1ba802d0832162c1c88197088206d493f93d5000a36f40868f2309223cba0dac3730d2607fa0cbc37306861a3c1a78196804b1754012419793b60bf2074c373013902fe1b980bf013b03a42a88695013a0c0c02882fe81d3007c2a884ff0e7a175c03186bd103a1e0c16e40bf86ea0dcc1b686fd0aa21c2c0748717005a02fc60c8c550f46173c4d984270766077c2368fa702c2150c20c89310f360734827858b0b0e12541ca8631021a16b48cc886d05f206dc13d8a150ce9043600285f4817f0dcc37e80e90e2e043405f873d0d262f7412c84b727721e6c0748725021a02fc34783730e7a2f7412c84b70dfa1c5c9b186930d76065c0028f2f1e6e0a7440c82891355065e1b9837505a200b205fc10d0dfa03a438b8b5304b2336405f9429156620943ae410d8dfa03a438b83a7021a50b45a98843132a2acc3218bbc821b0e9c1b98375005a03a41b686fd0aa21cf45ee82551056070c0a58fab032e108c08681b5202109561a58373048e1bf40748237074e0dd401687010aa21c2c2018a2107ba0b5497440e98aa203a462a86050642161a074c8390e6e1cd41b9836d0dfa1c2c5ee80e9152609541d8899515661d7212ac6fd0e6e1cd438580e915260dcc5ee8399096e091c9a340e98e6e0dcc5ee83990e6a096412a81e504ba05c407442558e6e0dcc5ee825907321cd42a888ff08460954086851904bb09743cf80c50e3d0e661ba8373005a0dcc1fe873717ba096425b83750dfa4c0422285430f350a6e15a839c82eb05d431890e11469095678a9353252502ee1ba80bb26a6072a0f0c551174e12220eac7ab03c201f20cbc171072a0e4420b417f888220720bacacd0d3e27ac51b8ad5145e253a09bcc5502de0dd42a893c50b12495429180fba1920e7a04bc0c11521006e0b78159003603ec2ae858901de238c01480270366065c38687390e161cec1b489890a02025c9ec8dab01e20af204bc73b0e72238c01489890a021c1c385870d02de04dc04b8d851e2e445c0d0817501ca3fec0bf419782de15740d9801b01de238c69b85f682ff096462281011c55056625893c4803705bc00d80270e12056425886fa82b303bc00d802700521c243ef87b900420dd44718d370aba33440b78613089a25342c4845101f610b493f8c4502b2179c05286b50f9a17bc6bf8e1d02fe1ed20accc4504b205d4163910b120503ee07d80ef2766238c2ae816f0b12085469b801b004e4f143d984b11b0a16ec0ac83dd01aa065c0ea86390e124daa0eac02706d24f6434a80972101065e3f382bc82b305bc1ba912081f703bc471855d02de34dc1ba88871a9606cc7e240ef81de05bc9e284b10036009c3d980fb06ea4f9207dc16f01f603bc3db8021029e081c385855d1a62006c01387b3036600a44a489f681f703bc0b793c50962006c01387b30aba06cc2c487b706ea00a407d8021029e1c2c228839f0436065c0ac83750aba00a40ea82a6832f03ec07787b702de4f142588021029e114413d8197074e39bc3718241991e0b1a0cbc7b706ea05bc2ae80ef036603ec010814f0e16006c01387b30b1200a41cf821b02b3252415340fb8042065c077816f278a12c400d80270f6615740d98589090e1edc0a78451129a03ec93f810081f725341d38fcd043a05bc1ba80fb073239bc0ac821b057a18dc072419781de05bc9e284b10aba06cc3db80290042053c3858451032e27dc0eac3550f16178a0cbc70b04b2178c0b7855d036627da080c29b032d03be3de80ef056220c2077c0ef01f30e9c1fb40ef8052006c01388290f7a01dc0b793c50482040410d87b70042053c2ae837501f23e9c12a80ef04b215043028cd10f961c5ca03410182de0dd41cf40f98f6e1ef40b793c500ee006c1208021029e00a42ae80271052148c13d8375043603e43d5894924fe33443e58b6d280e13dc38b82f50db61d6c377878500e20754515855b119221dc257817d16dd03e6014801b004e20a410d816f278a148c03b87bd0f6e0dd40a780f9003609042ae802912922db436d40f9803600a40138829282e03e400d802900ee4a3423140f98052006c0138829043605bc9e2852308ae4f641fb869505fa0ad407c81008f7b1edc0b7837500360fdc1cf83a70f7a4e0c03e47bd86ea05bc01483f7074e006c0138829073e1ef415e413182621a7a3dec21b221d1e164cd8a0f0f091ede1ba92c28f6b23e44908cd7120d06de77b8f131e0a38240db8e888e3f2acc17e45a180e2464c38f82c70b4214fa22acc8f1495110e22a844310721c2423f861d265226723d9c47b0f5f4f1446b858a8f432fb45f7873e8f2724d44c2478d96ee) (q (ReplayFast.packedGroup 6 0x1405686d9049e038a059c0b70bae027404b80c1002a03a401088c7056a09ec2a8870b1a962cf430980b30c6203e497a89ea807b03a405180150182025c04e85510e1600f41c6872f0e5a02ec15886e1000900f607480b70bae028c02d80150182025c04e85510e163154a1193b926c6079446382b101fa14c459e803c81fb357c2148a2d047100f615a80b30d7e1d9c01e40f980e218ca074c0b7002a03042a885d724921c2c04e805b01d209c4051838d10f1038e21d866905a50386088810c816f028c02d80150182025c04e85510e1602dc07c8d4b04e20a9c1c691ff084a315412c80e3004219f43f7857b10821cf439b80e10566328c3d5825b018a031c0e286e109d61ae40e883db12a5038612c80e1000a0d3c07e40e19d56367c7918f2b01c23c6a071c0b700b61c2c2a8809d01820054051809701f20e3462a8d4b054e109413891ff0c2617dc209857b056a096413d82b101fa1b4c7628d951d763b040718e9e81fb1cf48b7800481f30084238825901d20ad42f180bb00e20402074c0fd06a902de051805b00d611c405b872d074e04ac30580db06a902de02d8015018202742a8870b1a960e3433e80b68177341c15a84c2816f00542a8857b206e1cf439b80b68147005414b809d014602ec07481c3208103a604e80a31a961c2c05d871701d205bc1cf86950baa20c41f88097183209b410983e10eb503a6051809d0e1d02ee2a8809d0e16028c624801500b6030404b891308c602ec2bd852f061a03042a8809d0e16028c624891300b6025c09980f902de0e7c1e78bf702e902ee2a8809d0e16028c62480c108c6016c2eb80bb026e0d1a05dc551013a1c2c0518c490182118c40e40b782560e9c1a58a2705b1028e19a87310aa2120424185750042154400a87312492030423191830e563eec05190c90aa2005439892490df202744db828b1051028e2a880150e624924396872f00b634c460c8333017e0c6c18f8d1080b702749614015802a016c05180bb0c9627a202dc05b002a3f440b5809d0aa21c2c40e8575027e1cf43988315070a09d455340a380b60054a14942f0a4605ac060809d130e501c20c8bdd154e00b439e804f00921fb418088230341016e00a816b013a154451d86952082264422c80b703360e6a00ac55100b603a494480150b0e514c051401580b603a4944809d0aa200541cf858b0436028e23d84b10c45005602d80e92512154423e844101b216140d6824d002a0adc25d40158aa2016c06c80e902e2025c0608a3b01762eb49448441014611f4099802d0e164fcc00a8275022e06b42ed842d13ca4fa49f692a101261ad419284a9026a01c40568fb1137d06b61c988dd278504d62d0850a81d3016c05d855101d215d427f81e081d3016c05d80c1013a1cc42b98d4b01d20416010867c81d315440d9847f026a286425a40bb9476030404e85510e16305c0bf881d0ada4cd439e873108a6006c38780ba81b30d2c85a40a380b6028c37c8cfe8147016c2a881b302de28ec04e870b1892194c06c84b7115613fc39e80a281b32074229802c80b71544082805b01b215ec39e83a71c79036602d83a71935016e082881d01d2191c04e81051832025c2a8870b035a1cc42ea85d7189209644a68e5d0202013c024866f053a03647648ecb1b223a4c74a84af00b506b62a881050aed05d608083e9153a29ec8f88a8281d303a42a88105132103a608280c1012e1544074857b0e6205d40ea863081d306dc34781050182025c04e898703fe06b403180e883ff1c2c4178d4a83ab21044a68ae70cea288c81741b7820a30640608097000a06b40ba89ab0d6a3d7c0dac94d053906b62a8872f0e62130c2bd804903a905d608280c1013a15443858d4b105e508c2bd81750e7a2cf405d4175813a352c08280c10aa21c2ca11857b01661cf40ea801f017500f6002803d13561ad47ac8f4b09ce3d7a082c1050d2a1a3c0608551013a1cbc38581b51892244c92c81ad0cc21abc8f580b31a96354404b873d0a5e008415e83410d762e0c4528174836b030404e81050e5e352c34a80210cfa051439e879b192906b62a8809d0182041439786950e7a1c2c59e92590ae90416082801d00960bfa082c1b7036a075405b81ad018200b40998105012e12843189041129a0c542aa8ae70cea46e20d6c1b5013a06b46a581b70c4a327a0dbc09d035a06d4385838481c3038428d41ad836a075405b8551036d02de060809d0aa2162c2c484190bb6148c9cc846303861cb439581ad230602dc17d831f2192086c19941c38aa21c2c6a588ab114a03ba0dac0c1013a1544385816f036a014c0ea81c3102a118c01682750466078601080be83871cac0cb841b245d06d62a881b5036f1cc42ba41b5a512154438587a50147028c16e40e981d200120cbc3b506a905e60b78346818322843498279013a27ec6a5861f0aa2334403b80a0812f027404b816b075e0e6a04bc72301820eb404b41618cd614fa04bc09d0e16025c40a8d4b182e154427f8021017e04cc7e68725005a1cd41398275049a0bec838831b26d902fe077814a8177189c15380a3803a23f204ec0a3017e0dcc2a880bb013a05ac7e8904107564f9c2ba840d0e7a0b7414d82b3133d027605d80a306e602740a288788223001447940e98d1e0d3c0ea82bc813b02ec1b6837506e6) (ReplayFast.packedGroup 6 0x230413d8353046101a64908021058e003c06488e1002e1b8c1b188b500d22304647847306a609ec483874505e5005e00785d5124200841638569002e245c05d92351a8240bc08888c08177005c0078a3b0261005e2b4800f124203244708457002e080c33b8bd711be0dac38a83a70275005e00785d500420d22007c0c5118202ec2728021058e003c45a814f188a04dc086890306fe09ec4fa827d05061a443079035157a390465e911f0a9a241c00b842d0b96472c72640c580420b1c0078c45229602ec34a80c911c22484062891706960bec16292f10d2e42842b440c581761394010800f188a22d409b810d1206243c163883b0c52033c885837f2292103c02086ed04ce0d9c7208591087902ee01082c7001e31148a58021058e003c6228903221602ec46088f9120610b421c8f7d122d02ee47c8021001e053c62288b5026e0b7c0448235074203140788d0d222602a400e82d71c5a139c7178e3905c238d2007c1371206248406488e10042003c0848923017623e4167872b0b9a211c48b89f5218502ee2ec810912460084163800f0dc60d8c49088c10192238409b84bf196e0f3c0ad884713ea02ea084c00f1242043446f86e300420b1c09b84bf1206265c0d5929b015a058c2ec8cc3120e16ac0d0821d03d64b9c2d18103021206cc55e41a180420b1c0868921001e230437188df121e265c09b84bf0356058c2ec8cc3120e16ac2ff8abd0ea2395448b416380420b1c490800f0dc6237c4cb81ab026e12fc84d82ce801f03244708137001e080c16785cd0fc20b140d0400f826e12fc006810d001e248c48b82df019204dc481892100420b1c47c8761059e10e42e68163034315f409b84bf004225d416341638c2e073434086e3059618d427a8287100a1b3a007c917019223841a98137097e240c4908a0311f2176404f8231001e2dea09bc163026e248c064833d11c104de0d082c502c624845d7929b026e245a0d0c0c911c2058c481810d034209ec50681a3122e0d2c17982f911f21d840438e188347032447087e102c506860b181a101921f8447041a1819223840b18917069624844818021058e430c47c837f1a2231120b1c92111be24840108163034227d434486870c263b4c2b4416384f60682086c0c911c24cec2be810d00421d8c1634111897e10b413040fd80423d9c16340dd887230ea064c021058e0f8c0e180c901ba044407e81a30af904460e180dd036e248c01082c70eaa044447c81a30dc5044649080c9122e06dc49181c30d1e044448384c5242d037606489170386008416388b501ba23e490281ac81bb06dc49180dd02220f8c268410d8042045c60c8c4481bb070c00a83e300420b1c06488b5021a04041f5830901fa139448781b7120631148a380dd231d03260e181b71246008416383e3014a243c06488f9040622d412c88071206053c5128abd223503260888907036e248c052890f03861a3c49084c502c60324481931314f9058e0e181b7124613940b141c39242230401082c70dc60d8c1e88cb6836f248401081b7038a070c46089f5066239942be41c5836e245c360892102220b3c2b4902e8387008416381c3022e1b8c647827b194a005462241c380421e020dbc021036e070c3c08203022e13f462241c3836e248408882cf1a2604da0dbc9210222230419886e311be39940db82cf25361a1c4c180ac836f1a44490827b206a183c056869f0d3219b496a41ad802a240a0d0c6e3004209020bcc11703dd05d681784750e8d04de9bd80ac822304442be41358a222502088c021058e04444ad88b482230f4408885c90042069c163411180420b1c08885cd034d04464818021058e0d8c8a488b4821b238408083e8820b0bac95e868681fb243c47c89171242041448192050872430c07e88b5221609ec4918761022e1f1470c82cf010e17340df820903e24ffc15e4105922e24841bb8617002a27d40f9837e81fb245c1bb90c304f627d4347834f05f60b1491692f081f30ff446140f593e224cc044898481db1c5c0a7809f276903a6067856b0a9a152c82440cf929a033a071d21f0c61033e93f80ce81c311b430840db874e08ba067c02110b6439443540bb86fe323c46c8125149502de3858abd1a0101d61ee8fbc808f05cc03a80b7220a0cf41ac8f39008e02ec35886b3008e054c1528839004e189449d824d0736218c06a90090b061864750870481774a3448482a4816f0d64160407586b20b041ac82bb016e05cc03a833d06b21d5c5f886e1220a1b6c2d2872f021e054c15280cf0f22009c139832300f201d4910833d06b21d5c31f80070a4a21144ec883d0396036ca00828c816f05cc05b861917e102de1ac82ba816703d44f540a38832496204ecfa700fa03b40f64097925a275202dd137060100f68c58640802b154404e80c1002a016c01e809700aa028c37c89b700420a2c25b80be814700f404e80c1002a016c04b85510e1609c41c681b302de223a04bca91103a4a2439880511a9604142a88179036500f602d80150182025c04e85510e16028c05b803d01660a9c1c68b3d074e03843ab88b281671cb41d3812b0c320d5201ec0b7014600540608097013a154438580e9007a0ac4059838d0e5e1cb405d8901000a13dc97140b381d2005404b80c1014602dc15880b30e5e1cb439580bb00e2))) (q (ReplayFast.packedGroup 6 0x9d40338ce11702325c093808d0e161c340a7806719c2049c66a8191033233946098c57210607dc1f3806e84eb019c5f4809519c90236100877721b2019c0468be9030a3392046c17300ce1c24385870d238a053c0e68275177e00c44d1808d19b613941c5427582e61c2c386814f00ce4b940f2810318ae05ec609420180ce1c24385870d0402336c13a8b71140e01b48958c7d177e00cc0b98be919aa02ec8e2814f013e0e2a13ac06704db12ac672426380e2363206fc66501bd04260338109177e2ecc1708bba80470664011423987022c9a0f7c0670579061e32680ac83032fd43268be482d31c24383847f01c9048e4a68c6f0302003a07dc307055a2f4207bc4a7093e2e6204dca6f0d3629b2033c0670dee26f404d806707da03dc13a8b8481ef019c1f983ed013605ac62d87071a02061c05bc94d001d026e03386f707360fb41cf406780ce05c437b86f5073e086c2c4406780ce1bcc18e809b00ce0a7c3f1409b80ce1bcc04d80f701aa120c32f409b80ce1c2ca308019013601c4a3182391ac1026e37b80672586518439d87330c22006403387090e0e1c2c05b8abd041e0adc63593d50202026c250406784da1c2438380fb00ce0d140028169074e1c1c38482570e761ccc38587390e1a1e840a7812303dd03ee03383a71a09019e4a6826d00ce1c1c35a828680cf0a241a0834d00ce1bdc37a826301aa05c421780fb28a5098e384870704da0014033870b0dea11eca2b858726e20acc15b88a700d2098a144c26d0e121c1c00280670dee07bc67483ab120a21820f7ca130e1a1c24383807f0e1601a412b910c80cf253413686f500ce34c4144835f03dd0a261a68341110507be38687090e0e01fc37b8d8d03de0c6c1cb87cd0562324468e828528e107be39d87331f121842033cd050756341415b894d04da1c1c03394570511019e3838d05056e07bc4a6826d00ce0344144cf81050f1f346b740678e0e003c5d0801900ce00d465a873b0dee1ccc39c910f1a320e7c856816f0f7643641438317012a3582143c7090e0e1c2c386814f0bca4b940e68d2f17aa023427280b884f312f400c416980f605a4a2b87e684eb1c2c0c780c484db0d6c13681710f3909b639987390dae1bdc1cf835b0dea19e42c441ef991a0ac468241838b9a1a5404f84d5087e140a095c3d10bba16bc93486a70dce11ac1e340e387a21b0a00cc019075a1c9c00c40b38c2e155a00cc94d08d2060c51a80b3003209d43188ae70cea345a00cc0e3129e1734071894f003229ec51b82a3034d02ce51b80e3129e0ddc00c8a7b07a202d44d08c8f050a02ca071ca370c7a006603589eb0256253c0f789a100322b14071862904d900660f789a100d627ac51b827900d627ac51b81ef134204ac4a78183146a006455d8089050e19d43b184f1022e306456a428795ce01ac4f58a3706c607bc4d085c90aa60dec71281171b4500668e4801884db01ac05941ef80d627ac095894f146e46ac136412b946e060c51a806b13d604ac4d081ef15ce0a0e1b1837b1c4a323c08b81ab04f6145c056903524e61cf434892d883df09e44d0412b95ce01ac4f58363030628d4095837b191e045c13d81ef04fa0e9c00a819e84fb4dec3f089e1015904ae03589eb146e092c3ac8ae704e604ac4d0427386c60ba465b418383062684010827313d5060e01089eb146e060c13ccdc30c61060e010818284eb18a41bb80b284e728dc647827b112509b600a8ac484cf26041bd425d8a7e269427942398b2e08e212dc44f001d09566478a6c849f11bc29f424d94c60a144ea40c999f2032472f8e0484831d7c0f6420b8b9a4ed2031c61f11461a4c149802d00c619120fcc53f126627748a189d4826b1cac105813483a3253493f8a8a81e307e418483510f1e0742026c04d01e243bc322423d8ba227ec19b42398b3a00ea11ac4431a41084e9c1836e84231c2c138871b11f615e2104c691275d07fe010827b08aa27f20c1c6290165033e06781828013033c00441f3819e41a20f0c0cf11e907560678dee83a3033c3ca41c5819e1f020e1c0cf0ed906de0678764835b033c80c41a3819e0cea0d0c0cf203503160628d00833f117c14e80b91e31058e58189a7059229020aec7f3033e003a09dc243042104de2ac847b0bda161a098c015161504468a48b0a8213042417282e71975042663c82e318f903f62c7870b0619032667c85e105ca3b52062c09517d902ee2c78383126d01a6072823d02ba183433280ac802f25fc34d897c801f043448780691246005c3b088f9124215a4367800f097e1f142788c15205e1a0c21682e3122e184ca0288c0801f01a400b80210ad2003c05d85530b9227e42e185db0e8e03f492a878d002a1c744fa40bb821a243c0348923002e23e400782cf0f8a10b427880152512102a034c01711f20434487892100d2245c30b80bb120e0b3c98986891eee1b942d99269078615f205dc069122e003c06488e100420b1c2e4855308e64c744604069801e17ac00a88b51182005c47c800f021a243c49080690c26186c42780ad0d3e1c448374069802e248434580c911c21d5c007942d059e1e1c3414017801e248406488e1002e1d5c0348917101a02b430d86a50d3a237c342406980420b1c00780c911c2005c37183630d1a1d5c2ea89210c2e01a47bd92652496) (q (ReplayFast.packedGroup 6 0x63c5ff865d04ad00ce00187090de61c1c01a400980061c2437987070066002401acd610cba0012019c00300ce1ccc39c86d9006600043838d6100ca1c2401a807b00ad00d600186f30cb900ce0018d6500ce33946b086c5090e309c02c830b000207dc01984b11a52354c28781e109da033c5e740339ac2000c6b287071a7a48cc32484ca8063192405640238322006400180670e661ce436e873b0e121c1c3858005188635bc6758d571a5e13ec36383bc8007000401882b5000602546b0894d0066008c04a80028067000c01a894d000212c404a80670e661ce437087090e0e33940198c88800700d44a6800100ce1c2439987070e72000c6728c891ac2008c25886e10067354c69486c90c5e2d72011ccaf1ac21bcc3838d3d0cbe061a001c033000600d4000870d0e1601e4a008103004e471402286f7105219e41cf40038e72019c0118301006600d44a6873b0e121bcc39987070e160c5c00188b721ea33fc6c640238e0e2534019800f006a019c38486f30e161ce4024806900da008c5f1862f0c1a43d467f86b480470004021803500621c2c38691c5029e008ca00818f004e0154414406d800200d4018873b0e661c2c39c870d062e008c0c78c6f02fa30aa024c001006a1cec399870b0e721c3402483172802063c0ac4069800200d4018870b0e1a2fcc011818f18c205f460d4049800200c401a894d00ce1cec38486f30e661c1c38587390e1a12c4370865f00d202b43088023030100ce019803580620eac01a400380ce2f8c5f482e7000500d60248019129a00c400080670e761c2439987070e161ce438682b50f560e3c1808c45006a0e845f18be905ce01b418b814d0cc501264a680310002019c383870b0e721c34079819d056a3e9c03e87ab003a0124180806d09c6195c084406d8e72019c180873b0e121ccc383831717c62fa45f980030c5e0b9c4e0405784ae062c072405580021bdc0d4839e806b0004385870d0336053a018c0350062000403d8d011a0a000403387090e0e1c2c38686f5018a500408181b30b4a01a2019c07b000100c66828019006600640c8803119e900d6000873b0dee1ccc308860701e619e41cb403399ee125c680403189463402017c94d01710006000800980ce1692000c08f075600bc000808d003201bc00480310e0e00cc364812280671c2437987071aae33fc12b40318012023c0178001011a006403787090e161c340f7803118ce2fec6ab91c5029e31b405d810311a2308c36f817b02d100c639d87330e161ce438686c918de0c5c65a8c6d02061f646154009811e0004046806f0e161c340048cab00662fec0a78031039a0794643808b179500ce01980090e121c1c12b8d5680670234a3080188063019c09387090e161c340a780bb039a079416f80eb1795002604680190de633fc037802f0d8e1b2404780670002049c046873b0e661c2c39c870d196a35bc0048775140e01b45ea803304da0c5a004c30700ae00c46b4850d0012071468c8205072630aa018d03d0a4e133c8678cce805f019c16083a700de02340008055005e0c1c38383ab042e00d40188037929a2ac201ac73b0e121bc4399870b0e1a313c63780710caa2f7c8e280bb05be03b45c9945b18c100c64a687070e761ccc00782270c222d42017c067024e32ac6288035006e00c40178ca1176e05cc7cd912b195e329c3bf85fb0a12294201ac06d0eea1df483987d50fe232741c989c9181900be384870b0e1a00bc0198037006200d45f28ca1176e31d40a8814f03c602ec72d836880ab019c15e808f0e121c2c0488cb500aa0b7c05e80bb00e219545f240bd811e06645f28095195d01560478091196a32ac0338001024e023400c806f0e121c2c07b8173033244ac5f284bd09761dfc019805508321e5c9f18467017a235207bc70b0e1a01c432a8be5029e07340f28bb701d700c46328a068123019c0008127011a01bc18380910672042c3e8409180de023c13d87070e1a1904000808d012201c41d5865506fd0246384870d05be26c40a987070c8209ec39d86f10e661c2c39c86f5012250f458d83ab01fa2454092831681231c1c38686410e122d7404880fb00664162048c7090e0e225c5ae408f80ce0b02000c08d04f22e6403780010d922e82000c06f03de015407b8b6704022de41838b9901d60234384870b06721f3c3eb90d90f2e0244145800109ca13a41b4888b17290006033873901ee02345cc806f01d607bc5b3805504022de418383390f9e43643eb879701220bf46c3808f0ca214240008ba5172a191c86840918e0e1c3432087090e1609ac4d689cd09ca02448fe854484031c2416f82e314162df207bcba101ee2e647cd8b950a1207bc0378b79060e03ac04687090e161b246c3833909ca1f44a2d90cd08322e44326940c81ef07bc384870d05be26c407b806707560b0207bcb9900de1c2c3868c6d16d62e8436480710ca9023603382bd090e1c24385808d01ee2e345cc924108322e442498ba081ef02345cc849f1741023604682011a4a03dc6ab426d83ca053a100c08d090e064469c849b1aad0646384870b00ce145440b408d8b3207ba037c06719c22e04136806719c22e0409382010ef61e3c00c808d04ea01bc0e68cd503221c1c03387090de633ac67f80e48323019c0c8819919ca304c4c78c5680df) (ReplayFast.packedGroup 6 0x5ac5318139154a196c2428ce90f72131c4b9821d0476045c06a8fdd026e000a096c12d000504e60938a6307c6053409c8143228104e60a68a6307c6056409c414d87c651c453181b912b625ca0a3c973023e04c2096ccd302b903ce8a48b1c811b17340058aa5004228445319471034d01961e881a68017008439585cd028e03cc00580578d1a1d5c046400b80ae051c26b8b5b00ca0ea41218a6314220d8c4e08b5d0d3632dc1e7840100160d149d08efb1dfa465441b40f380ae2d240338a6280af03cc010805681e71734395809f019e1a54079806b02d2060c09683fb00b6230a079c0f304862ec408b814c825b298c39580cf07fa0ffc68882c5025a06ac0b48997142105a60358183054104b639580cf07fe3444162809f0d2a016c11885cd01922d7428e8c7b0b8612fc60a8b5a80af284457d80f30ab2298c1218147169203245ae85cd06960ee420092cb079e225402b81ab010e0afc2e140f3801e284400a8b1d024a04c2064c75702590196531800f169205442a989c10b9a1cac508836300ce28ec8ec8b5b196e0f3c1d384d300ca03cc06481bf0fcd03260648401201e358c26d415d802a2c720a3c3e302772a941dd8aa5004227045088b5b04e6298a09ccaa5138251c41f38021142202c677a8c8e80cf019c48b8151028e02c2033c9c1027228441b18c8f02762a94a38806707cd04ee09c8a1107561d8c08b85f3048604ec61b816b02b904ee98a824309f204ec0cf807b02b90566531915916920f8c0b4821d044e245c09c8a110ec61b0c0ac811725a505a68a08a6282b32a9450881ab165a298a0a3c117028e1d8c5084151963a008497d8a10829b2844098c76314c504b634780fc824f00845084123929a2ca2048c6950ba20242088cc8f0ec609ec0bc400180021262086c0010fbd042e0008702821300040bb410380020e8a07ec001091503ee0008fb281ef00049a840f380023882076c001144103ae00083a481cb000443f40cf80023172066c00126d5031600092de817b000488340bb800230b205cc0010ca502d60008826812b0004836409180023522047c00104e10236000873e811700043824079802628449ce8bae80e329bc2798a292566264a037c6970cba1f32036c5cb000501a6881806785c24d92032c00124921f2a001d27f00050166224845d1071015e0f693ad05f900ce34d8012806319b400c40238b3e0062002c3d10229000e4a68003166a00c413d8023000a2d04347834f05f60b1436d869725e22cfa002c03100062cd4019805700062cd40028af30c5a1d4c59f4033806200cc0018b350042280400c827b004618bc333800f0ac604c2019c03300062cd45a08673000a2bcc21a80579a822cfa019c00515e6000c59a843504f6008c347834f0602021c27a85330dc21d545974031967e000c59a8023000a2bcc861813080470084500800515e6000c59a89b5050a0de41bf86eb022e18d42168439103a2c2a004c2851875000e59f800305321a4c004827716810026001937b015a295413e9359152d000e0018021140226d452a800916820a0c59f40098d1626d40018a55001202b430e906f0632032c59f82c9019a18ac11a4009936a00cc52a4005800600145a08a5500122cd4101826f167e26d42b380ac801300040028b410d1a000c2ec80090eae1cfc01189b5013e0d4c82e860a8013295454b83d10006008c4da80b50011008e0118a54800b000c0028b3504061a4459f89b514aa015c018903480af145c056403184f6015a002c005136a00c452a4005804228040018059046609ec0024059858a4bcc59f40578042323c50040319caa2cfa004c0211401000e018894d00122594001895b14a900d629a80188007008401a8003129a1adc5004055825a0062004c009006a000c4a686b7152d00d601a894d0006312c0864043886e006201ac94d0062002454b89650442450452a40319896000e0188721000500c60048035008625340188a5480930a140fe4031804200c48a1892a806325344ad8964800701240018a5300122a548a189628007000c0048031006b253454b4031801200840018a1f127e275c1b187632292045c08f803503a1000e00180211256273c8a180488007012402a800312ca24e4018895722821d8c97d821d022e0834457403187a2005401889248007012402a8003234625845fb859d0b26006442f895680ab49fc1129141129a2952024c0210a7e00242798a8d12b6257a021c94d165d00d646d83bf091100c60048c81127d00267e6894d00120084500896514aa0d8c00a8110801300245a08a550062441459a40338ace2cfa018c9b5004700846e18a00801326d436080211402002459a8b3f061e02b428b8a5480130a14002cc8f14a9000e49c895f289222ba000c00500061bcc95f80050002000c03387330e721b7403d802300121c24383803119de34cc6ad8d6f1a121b2443982b516ba18bc648403180121c2c002800100f6000c03387330e721b7438387cd093a21cc2cd8ceb212e355a011c001000a000c258923300121cec39987070e161ce437a807b0b1602540c78c0517ea0c5c4398030800b000c37980050cba008a002c00300ce1ccc39c86dd003200243848707246600146a184911aad002600180670e661ce436c80090006000438486f30e0e1c2c0198d6100f6)))) (q (q (ReplayFast.packedGroup 6 0x2b465c80068027070400140078042001c040817302fa004c4ad8146810302040a88147000e05cc1e883e7004202c400940818102001c0b9814707a20454098426ba6f602b2133c3ab016d01764a6805c84b7253467e4239929a08e2000c94d000101c64a6807080f3253403c409b929a026a0ffc94d03fd09364a6824c84ab2534141424f929a09f2122c94d049d07e64a681f882c725340b140f5929a03d2120c94d0f25067e4a6819e847725344584017929a005a04bc94d012d04064a68100845725341d04217929a1072109c94d07e9083e4a68966815b2534056420d929a2272102c94d273908064a6933e83fb253410741f7929a453a0f8c94d055507be4a6837083cb253425641e3929a30ba0f0c94d188904664a68118838b25343e6415f929a057a0dfc94d27a106e64a69386836725349bf41a9929a21620d2c94d1091068e4a6867a833b2534514419b929a2a720ccc94d15e106564a689a6832325344f8418f929a2a0a0c5c94d1609061e4a68954830725344bf4181929a24a20bec94d12f905ee4a689dc82f325344ea4177929a27f20b9c94d155d05c64a689ae82d325344e6415d929a26e20acc94d133105464a689ca829b25345a84147929a29b20a1c94d148104e64a689928227253453740fd929a292a067c94d10d103264a6894680d7253449e405b929a2612008c94d1265003e4a6895c800f253407e8b27129a0044536805b0006003c4be81af000e3f4c2ed91ab00264e5c17893b3052213342fc400f8102253402d801107762d3c8b9806b16ca29b43b18111022e2c0c29b90c119e2180410e9465028e003a035c33d0021001e4a68a6d00b6000c008806b00260324003897d0286044a003c94d00b604e45a780c90eae00640018011000e22cc06792dd164d050e4a6801100d6004c0e68015130104e64a68011019201ac0098a6d00b6000c1dd897d0226047c12d4113835e3f74203889481932534536806b00260d8c06480fd04cd03264a68b650032016c00883bb169e45cc29d85fd225e04e202dc94d01fa016c01081130025016e4a68a6d002203240a1805b00d5050e0088111002503264a6801101922d9407e83bb169e17345938a6d160614dc0a182430042004c0a6808709ea38642168c09000105368e481f08287253407e8b2714da003c5e3808081fb0054008c94d0042004c4e5801100020a1412a4011929a03f40528b6500220f3c8a68142802303f4195801082870c3c05640fd929a2d3c0088a6d0042004c1b181430eae17ac3458b2701fa000c669837b0b4e003a0a3c3a90841050e4a68b4f00222d9418783a7015a45347d8845b079e176c8b9801900de22b408783888023253401080130022044e4c0876314d900464a68143022602940088b4f003249844a6897d139629b458180890a66346c21684dd103a21340014113929a050c4be8a6d13962d949308b03011220245a78f5309e210b425f81471522277c097873d0712044a0a1c94d12fa29b4010801306c6050a0a3c94d103a40ac2168f531605050e71f800e827719a400c4139802a2c9a098c94d14da2d9464083e913960874361873d07c9044e4a68b4f00062d9400c853b12fa06bc0108013198a28bc593800f2852044c1d58e8a825b2534010835900660d2c09b813100020a1409682392676451c00b4137929a273434d89ca825b04b4098c94d06b2260c3e6412d929a00841ac803304721f3434b812d022e04a409280170a52003a096c94d00020d2c8869303003223ac21b8285240100ce019864080df25341d388c523ae04b49ef80ad06b205c403786b5105a11ec3f3412d86b20c3c4a683a706b21f3435a8127073a05bc0d24127929a0a74798410b915a000a066c0cd034903c607380f081f3031c10940958d3613146968f6c80b717340038695013e033c0b48183012a016c07c40f38b8a000a06cc245185103561a788ba81a717548e74093897e02362de800280cf192c478405f8866006202ec967095a4e7409485051301001e00380d880171cc439782ff207207b2003c72d0d5a1cb400582b3056a10242018855076e14ac003400b86aa1cac1f18299001613640ad8fbb0696017400c805f09ee19fa02fc34b02b61cac397805b05fa0b348e680d3111621ec26f405d897e1de402e872b05be193c184907900be137c97087430a0e148419f81a30d8e1dca02fc7310e5628ec04f8d11239a163c02f400b8e621cac396872f05be0f8c1f7824107da0e4c1158093013e0bd432782af21fe43dc19786790ed6002c36091f90346144c3a0400b855e0f8ca09850703410006000800b027204ea005c973024e002c58e81290261002e09380d5000204e44048aa48003298c0938001001e023409c8aa500ce049c000800f1692002c0964067824e0ddc000800f1692298c09c8aa502a203cc00580671d3a28ec00c859f0bfa0e9c29d804716b903ce093800101ab051c007408da27625ca000c10b14c6049c1b18001011a25cc079808d11a61372000c139154a0ea406a81370966000411d83df080904de74e800300322d245318139154a2c740ca8cc51fd225cc98a8b5c821704e455283a902d6035400c8b4914c6042c00191d707360f7c63184b3163a065491e8cc5197a2bec4b981170bb23eb2085ca63024e0d8c046897301e61cac2e4810a81ab) (q (ReplayFast.packedGroup 6 0x74c38c928c83a7000482c813882a309ec010910b085a49cc0008439028d0416026802108c24d3c03f80b706960d64010805d061e092c003815100021d8c14280fd2186050a03fc7590ba201fc11f8d2a81ef010c000407f8ba209f461840618112050a026c34b00424d3c05b807f00c2081c12880f7020a0134125410586960d649a7802104c103de0568759041e00c4307844d04be153c44c404d84a24d3c05b807f00c2081c056804d01ee2f1c0a1404d869601341ac934f0042048c0188389117a08ec11540f786960184128807f009a4d3c1ac8021040e0c9c02e80070d6a07143b181d3022603dc082837f05ca08aa128d34f004202dc03f8061040e02b41a58359064e01743488007038a186c12581510ec603f408981430ac63714367424b82e2016c5e38138840f02b41ac802100ba081c01882690c81083e1ac802103d7190402e826880c34d3c1ac80610d6a07142e787591e6e0fe430841d38df24214685406186b24d3c0e286b5015a01840e980ad06b201743b18fb10225074e2ed802100ba46cc0a78e5280c30d64193934f0042018203fd34f06960d641938021000202b402e81d304c6416403f41d380c200043e992cf02d10186967864080bb07ac0108c8500ba09449a781e080bb4d3c64281eb00420784227820f07720184003815100ba02941ac800125964834978406183a607ac094806b06c6321401081e1089e083c003805d196e1d3c1e780ad00c2370c1ac830f0001074e64281eb004207842278177001e092c19380fd050e074c141428783d6008464281e1089e083c71280068507083c02e82ea8497008464281eb1e9e07820f5d1b3022e092c2e981eb042a0e9c117827d8bd21f9a0e4c51f039109e60c8811f030d09de30b86351a82079c100427581ae0232139c0010c2e18d465b824c84e3322c003426b8bb60232134c763022504ee056813b0001093e11a817b001a093c2e88c3084c3016c0a8c03302a1093e3ac885301ea1824128857f045508d611a83e9047b0f440bc423584160874304420b841605e2114c0bf0119082e00891430a7d068e24381a28033123c00c4209894a00620ffc53b003107a62c8801883cf19cc00c41cb8b5217c20e4c5a909bd06b62d484e0834316a40e541758b520722001c5bf000505562e08002826b170c001413189aa000a095c5ed000504262f380028207158400140eb8b9a000a06bc5c9000503062e38002817f156400140bb8e56000a04acfcd049d014e02980be81071c840ff404f87761322023c5d50411006e0108046801b0034320817900361a3c0038415015a013c0018109001a190419e801b0d561aa40bd83d105be06a429f914107ce08a410f81ac809f0034320833d02f60f44027853f02aa04aa027c01b0d2e0034320868f002a05dc2a49003017603ac008896f0321006e0068641067a05ec04a80010036000c0bc800707a21d2481786e70e9a16ac9d2401b800e0034320833d02f60254000817907a240bc3a484bf0181003604a80010d82020c0038033001a02b406f87132316079c0ba81f0801b1b0401980950002001c81784bf010600340c8817901ae0f4400d804f02f61cd436781030a6e14fa06bc5b501831d3437385db02620f22027c327000e025400086c100664bc4041800d02f20b2c0c8902f09820b1416f81a907b20f4400d81a102f61cd49f680d7018216e200dc3cf07a2182c0bd400d812a1b040008007006604d400c808308f2172c34a902f097e4bc4162800d210213ec027883904d2006c01641e78d2a079a09ac6c1006602540008007205e12fc04186731a8a1e646a08177032210b42e482608107001c04a80830006000434d902f098a064434a848d1c6202b433993030031020e001809500021a5c00380830e8e4bc4372874d0b620f0c0bc40838006176c36086b5000e1a5c041853f012a000481784bf098a064434a85d11c6219cc00c847f258a00347ce40838106000a060c3bb0a7e139404a80010f32006400a817703e215640608cf10bb607a49b940c188fe4dc488040979872250a04ac0950e5605e404b80a50b8e0cdc11e8640812f025c0c880c102ee025439581790d260b7c0d4853f026a00445ec80190416190429b914302f608d405687130d42453435186cf07ae0f640d080d71c46459c604420b867a450c0bd41358182025404b8191041604d4320420b8a7e082c29f90f90bb633c47d8910927be02b2105c53702ee440467886030bb608749b984bf0f8a13c421680870416188204ac015000605e40bb8549012a0cf4052817b025614fa04ac0970322000c04a8178847b05ec9ac826a812b19040038033038e02541e18f74812f080c0088271006609cc11e817b04ea05e404b83d127521d2213ac23d02f6080c3ff8011016e0bbc0bc427384e219040038273049e05ea139c2710c8214fc041800313f60f8c3ad83c484e3080c008833d014a05ec29f914302f10546102800704e205e4003827302f60814187815084e7386c1e886e7196d09c60199333015909be1d39315008e02da136c363165a0f240ac83cf2641020e003801502ee17742a4928f03221a5468a84bf02f2020c673801083834c74000417d830208940ac4173886a00620a8d2f10001051e0c88285032904c60d585c4822b06fc09293dd016d02c629980188103) (ReplayFast.packedGroup 6 0x1642b640498aa20094a1794290a4649840248731017607242ba815b0832086c4a44049804a00b40b581210aa2022c1b989b3005a00940b581210aa2045c7e880210a8623b413d837f03f100b601288871c3e1cc4016942f025e11dc050402d8aa200944438451004220040b7810702ce0e7a012c021004a1cdc7e580250baa035c2eb85cf0e6200542a88001005a023c02680490c960074054807300ae09640d581af00f2073a026c02d004e00740038551004a1cc405c80ad002a17542eb80a9011e000406b8175009201340a3864b074e508405b801b038900b601280150e621544108802500a600b202bc0b7020207640eb811f01e9014e2eb85510b6e2dfa016c0250baa00542eb802d1a1a50ec40e40498bae0054024402d804a00542eb8001005a014c024c01100920602029c015004a173c2eb80d70baa0004026814700a6016c0e08015022e06ec1204053850a022429f8057022e22e427a88f7016100b601285d70002014c0168049002100b601285cf0bae035c2ea801500a600040268147050a022429f8057022e22e4471802d09ea05fc058405783b606bc0bc4053802a016c0e08015022e0904471881d285e1064016404d804a175400a85d701ae173c026817909e601846ff82670446047c03f404d835e379c64780f4804b49fc60b85510002014c0998145009a28ec003802518aa10b422288391a8204ec154831313ce02d2012c001182e045c0298015004a3f4405b805704a214fa02bd05902ba0564a248138809b014c60b81450266005408b804d251210b402b40718ec601c202bc00110c602b402b89690381015e003805b03661054978404d8f36005460b8053028a3f44026805718a9013600a80531fa2305c0a281170aa200ac026805790ba3252026c00102e614bc01e809304ad00f6129815c804b014c0129288805701340c8402580a63f440158025000e04f4137810e804b00ac60b80532676009401e81df046e3f4405b8145022e154492c898724b6028c3cd8fa7083e1ebc09a8197018a03b40e583610a4e0dec0d880230a7d00f610e8fd1016e051408b85510b12161c0ab8419107200f451d820d0046062201ec247014611ec03a89bc804b0054029842d182e04cc0008551004a514c2c380070c2e00ac05191ef10ce09d405681a12316348c31a835d040100ae0298015085a001c0008a3b027d009600a8053182e04cc00081170aa2176c06180c7017600ac0128057017202b47d880da8057014c60b8133028a030c0638551017604ac2ed803d0056107c22084190f5e03b43cd8e06807b10b400a855108c620fc1be80b9015a26f403a835d000200f47d8896902d1030e00a8551018603441ef82150432348ca15858b1476111401280b92731031e0298c1702664cec0d081ed039610b402980150002031c8778a3b000e04fe137827680f3093409c4053982e014c548816b285e04fc20c83ab1479014e60b805318aa064c29780b7002a154403c811704af016c0e0c7630271064e60b8a9100a603bc2a884ff03250536301814d02b9064e325819280f3094c0e0801104463f8460e85db011a12fc03c4253800214fc6e184f284a305e4a24817a8027004c47140938382064405885fd0bb6177404984ee849f370c0004207840e02b2117c00d00b602941178001049e174c0bc800703664c1490883cb097e029a11dc00d0476016a11ec05b0e9608ee3738273000d08be1e7823d02f60d6430a422b80d604a407e41dd847603ac2e9822f04a208ac0ce84f30c764b6c0ee422b81d6174c11782511fa608ec010822b07a20f040bd819b19a60dec31d80b7022e1ee40f442518476175c11780eb01fa07441e8822a847f158c05b423b804217640c88143031e323c1b1873d26ca440c07182e1032908ae3a586e5045508be01085d301d6177439e84f303360f4429f825d07ce1b0c64782e102b908ae7bb8006841f07a42234207800e0714999414d833642240a641eba62a02da0f2c02102f5077605b81d380ce07a20a7c0ad038a3ffa087cfcd007207141d386b51e6e0084087800d029e1f8414c84b8829f000412b80df04d1043e05b81c50d6a3cdc0568021119a3bf40b1820525a2042406b8e1f15220004131842d12d10426102824b03ca0b2409284f30b2a4432082c3a7015a008435a8f37024e00c40f540db82d2416432040a78356055203fcfdd00c20772026c763028500e69a7804d0072008403f824e81230e9c00d407fa69e0134010804f007202dc02e83a7003601fc0e286b51c8611840a7407f804201741bf876302720c3c126404d809a036a027d34f0eb2182c1e78021001a0cf402e876306f6026c373874880730e9c0268759045e013c2e88039177a100408782531b56147c03f8387021101fe6d5801f083651fa01cc04d269e02dc00d804f00fe0244a0b803880ff4d3c05b801b0bb601fa027c581009d01fe1e7802100ba40fc130404f809a08bc9a780b70036013c03f86790042003405380f50066383a03fd34f009a013c1e785db00ba40fa027c22f004201743ac8bbd0802087403f804e80c3018409c407f8ec604e40a18d4d00d5013e00880f503b90136010934f00ba1d641a5835700fe0414026804f014e004407a822b03ba087444d404f86ae013c10a827c809b4d3c082834b06b201341a2805d0ec6))) (q (ReplayFast.packedGroup 6 0xc004800b0272026c009803700024b544b681e2806f1a4430e90350492119440d8839251a279c07d40138136067405683111ffe00041e792d50d2202b4018878926ae0e22005c0090406000400580ad01be1a843e3827b1a0608c2005c2030002027c0bc80fd0016014c2798007249e374a005c09f02f206740ee827b04664ef4118834104661efc193809f194a0fac08b821d0016301c1cf8583011500460bb910900a900260018671000600dc0ee806502250016010817880070084008806f00060014006805b02f214fc1e8820b02ee06a48a0910328920874073821f065202dc67480cb2212000411e85710822177c01f827f01d10016001806f0022008400280090026013410b914300ed004e037802100060024002801106c6323c009806902e1004e2b180b70ec6045c3dc80cb007a323c065800105021d8c08e803f06c607a4809856b25de152c0d2826d036e45043d380fe801300140018011001203f427981390ac602dc0e9910b022e404c2b580130dda4bbc000868b0712032a004c01100ea03f2002c00300220014004856309e602dc029827b00e50026030806e800b0014037400380de00840018177001205c4002c00501f90026001802102ee029400080110011000e03780110042000c0bc83d1008e06442e8817907a200343aa80a5047a176c11d823510ae01e405b4047801a029411785db0479000e03780470be6004436083d100fe158c59681ab000604a403b807c800715bc8c285470dca0304985800280ff029400085f30d8207343b18c8f024a0a1403ec3632282440c596936501ce07d418283391f5e08b2023c011052a04e4052804680eb480c035406f80de0674010817b03a204543b1406f833a00840bd81d10022158c05b806f0002323c13d828502b201ce06a889280df00840bd801103a2158c05b806f00e6447c0648067019501ce0e88565221501be010817b002207442b180b70ad615bca2f8a7080b3176c085404780120002008c021002205ec0ce8047002201640ac81d1235e01cc0c74059802200840bd842d033a0164647405782f6074406491ab033900462168021002203f40bb800502e203f4127868b01061912008c011004210b402b817907a201bc03a843900f901d6010817907a201d403ec00120de020203ac021001a016c0bc83d117f202dca2483e70a7e0c9c03a407987a24504a24874b043a4ce429f406f8086032c00040578022015c34791af00de01ce216843916e60002037c0e30285015e008806f00ae01cc03c80a50a7901e6000853d00e2251405b40758eaa1b6c87980070d2e33cc0a14073991e04e202bc01100de10b413d92b7000210e4142819500ae0572037c42d25f602dc0378139191e09ec95b800100ce010a037c42d00a6016613d8285256e0002029d2fb016e0de41b092c2802301640378075085a01cc010801100a601e402181e900024adc13d919b025201da03cc02100e6004497d8bf9016d01de035805106c601a2008c011046a08942ed85ff22022fe40f4407580de0294000843900b2008403880b703c201d405280010eaa0dfc32c814680eb1d540c8801121e608848dd4073804214fc12d866a80e310b40528bf901ed01be010800f02ee256c07e405980420034347805900c208ac035818d06fd0186010800500190166010800d0d1e038c14a84f280af04e45cb8ebe80a704e40ac815d02fa4502013c0bf0c3a009c0728149026210aa028cc8f04560dfa026c25b02c1012e8d58182809314dc97883d50d9e0b2c317881309e9011e0df8762808b079c374402d898a21d4954402b8d261bfc081816d183d00a609a92c70005009e05f8cd0804b0084006402380be346a00fc5db02a900760b481ff02b900661628206802b49fc0128023002a50a40b5942f0a4600642288871251a475c882941280330054a14942f0a46008c0128c551522035c0e583df00de27fa00ac025002a115c22880b70046024418781c50209005600a80230042154494483a7003225442bd4019804602dc0488c55000e00942ea801927be043a00cc5d5074e006494681c5024d006618786b4802b009400a8049110d00560138025003e012c01689ef002a00940258045003a0b6c22e8023036a0e9c00c8ef923de13ac0b1401f802a007416d802713de009422e801f00461544428857b01ae06b418781b5000e0e9c35a8976804f1b540124023804a0054011801d003e11744f786bd004e01140258145009a00ac0238028809b00940118027009301440de402b8202096436a845d005500b634880d280573ae46c88209029900a636a81b4804f0094011845d1039008e2a88023266a0094010802d0092008c60c885104b20404014802b0d16178c013887d014100ae05b81b51c4e364413c82450232061497f4029804e0054012802310a202a40248c1902020964016807d101e03e405085432756403439e81b517fa3a9a013c025004600b4013802902de04840864023804a15440118133020e03bc4e88023005a01da011c049004a00840a5828f0045006678c8d9b00323c7a011c025005a0124010814b0196077408b802318aa1eb422480a10e5e1cb405d8ffd01c202f404e81ad0b19008e00a8049016e00b4010802b00e205ec29f8641044e008c97f4049809a04bc024404d805a00940b58121103a) (q (ReplayFast.packedGroup 6 0x254000800925e609ec16282f905e6021c0a180111c31003e0078009801603f4004914700d5003e005800d09e6001407e800900d6003c0a1801120a2008c10e822319d202da007c00b001a13cc0028377049a09ec307869103fe40d400b400d8006013c1bb800300ba002c00286c106f60dfc1b08139049a00e418792c1079e053a005c36300160dec004800300ba096a005c00906ee002c0f087628017003c002800b02e20d8c3608003001a0dea007c00b000a00243608003235606043b1800d991e045c14287b9000207fc00c400b800600141dc800d001e00040058165015a1f1c13d88348017000400286c103fe002c0f382390d95003e15c8002801b000c1a583b900120034349829923f500362f9836300060ee400286c106f6517c0cf4009800a000c00483bb001a13cc07e800f04060a6471180110132004c22385fd01d602fc2ed808d02162e7c04b40138b2a07a441a80b6801f002400680fd00060eec279834b000a00040078143002202ac0568013016e0ee412189ed003605040f4401b8bfa176c00d85dd097e08a200dc4390f89004e0008009001a03f400781430872000c1dd84f30b2a402a007c009001a03f4001834b046209ec00792f9016d003e1a58695013e0ee4121905b0801003600481111716003400480030776003c1a581cd103e001c00080050d82000c1f180b7178e323c01d823900920662006c009000a1b0400183bb001e00041a582df07c6079c0fe800d005e117c0da86d10772090c1408d411d72039c225915b0801003e0018005012a001a004c0032676002400286c10006003c0098019861e005a009c0070026003c00286c10012095400e4017800a02b401887f48027003c00281cd01fa04e427980cf03d207fc30185fd041e176c2ef80eb017e023425f80070d364a0460a86cf01e20b8497c400f86ee00143608009001e09ec3078007002602dc125810904aa081c07e812502a1004e004800f04f6001c30780050d82000c1dc824300f60b0c1938357025a1b3c0af801106c6389465b81ab079e242c691401189e614dc0a1400f8006196c0084009801200340078011816e4be464780fc801f001400087c7015a0504001400d800a00040f3876e8013000c99d8001050a04e40028171000605745e380b70cb6002a002c003074e0024002800d04f60142002c003000a006c0f5400d801a00840bb80090006001419e836b040a003c052805d0072054c4d8931500e249048628e32801f00840018005067a0814004836b001e00340bb805b04f64424008800105da1a2c837861d019603d465f8465085a404c013400d801a003e05680050042000c19e8007040a1054999400d80420014001800904f64f7c000922103e209c2004c0051e72000a002c6710226048c0258113000a00240888670801300240008113004219041008c8e801300140898203004219043488c8f04f640d40568009000d00160c58123000e001400090c3001a0084100400d8042062c0038123000a0004861827b03de000c3208563009e02dc41a83b9033d00160038003000a1f849bd8018800b002400280ac801305a43a782c902250016187800380060024002867103ee09a2005c1e900860112002c009000a008402b400580060024005800d001e00140108032800b001400483d10e9a176c0108234801f001c007869b02520dfc00983d107a6033c8a49203023650cc05786eb00821a0c207876903861ea489e8c4d0dce2f346b3874680271d243739148801f001c0358017030e0f44596808525021d340d5806d097e007a005c00b001b03f401081d10012003c4ad81768017001c004869b0016033c035802102f2452411591472406046c3768365001a02bc0208431036e1b3c3e48264801b15bc1bd86eb1b89002e004800b019246ac0f2400b800e1a6c1e885b52502071c3a686e7097e176c9d281ab01e500260108007006e002c0ee8009032201940a14009805600a400080090d36004c21c90c3016609ec0f38667016e158c006824a805700dc0ee802a805300dc0ee8029005705dc07e81b9034d00a600480370026002c0ee802d0322050c0ca8085165a06ac349802b0052465c09a402d8d36077401a802d07a24a043a481c70e9a12fc37385db014e4e92016c139053200b201ac69b0d961b347ae852d0a7200d4193832d007a05e409c8c09053210b445d823e807b1a6c1e8914126b2071c3a681fb015a176c0f9861d021605b40d240378026002c00481d102b2063c0ce802102f62f1c64780b704f6001c34d80370d2600b47ae819b237e40d42ed89d2805b1a4c34d94370c8a40d43098063085a274c0168058806f05ec3b18117178e02dc64781cd00024bac1d5804903ce03640cd40138026002c0c7800903ba0674003869b05923dd4342868718421bac25f85db014e0f32009c0090026000c005908906620f9c1e983d10372050c01b8629007a017c067800701364b5493a852d09ce075468987b1034500f619883e707a2158c05b8067006a026c93a403786ee000412680dc802700247c5800480170084005801302220032009c007001600240098037000600f4309861700024a344f380cc807b002c004869b199500de00385170159004e0038003026e002400581590042016c042821303ba02fc94084bf04d61d32005c021033a) (ReplayFast.packedGroup 1 0x187270001000e1d68001802a008400080050d82098401280018006003c0058139001a001407e80070696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40503 : (runProg 6 (evenMask 217) (s40503,get4 s40503 0) p40503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h83 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z720 7),Z5395,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),(R Z6162 u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6951,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4505,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z873,Z5603,Z873,Z873⟩,⟨(R u107 Z1805 107),Z6368,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,Z7301,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z4865,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5745,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1974 u104 104),(R (R Z6554 u28 28) u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2962 121),(R Z7671 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,Z5202,Z557,Z557⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨(R u107 Z2228 107),Z6749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,(R Z5514 u93 93),Z770,Z770⟩,⟨(R u65 Z1698 65),Z6212,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7058 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4682,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z907,(R Z5639 u117 117),Z907,Z907⟩,⟨Z1831,(R Z6418 u83 83),Z1831,Z1831⟩,⟨(R u63 Z2830 63),Z7443,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z453,(R Z4899 u117 117),Z453,Z453⟩,⟨(R u71 Z1171 71),Z5780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6604,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R Z7750 u28 28) u108 108),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z594 u108 108),Z5256,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u91 Z1421 91),(R Z6022 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2261,(R Z6847 u28 28),Z2261,Z2261⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z795,(R Z5540 u93 93),Z795,Z795⟩,⟨Z1740,Z6268,Z1740,Z1740⟩,⟨(R Z2610 u116 116),(R Z7134 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u116 116),Z5667,(R (R u84 (R Z1021 u83 83) 84) u116 116),(R (R u84 (R Z1021 u83 83) 84) u116 116)⟩,⟨Z1874,Z6460,Z1874,Z1874⟩,⟨Z2878,(R Z7472 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z482,Z4985,Z482,Z482⟩,⟨(R u84 Z1209 84),Z5835,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,Z6644,Z2054,Z2054⟩,⟨(R u63 Z3228 63),(R Z7801 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z632,Z5301,Z632,Z632⟩,⟨Z1459,Z6060,Z1459,Z1459⟩,⟨Z2345,(R Z6888 u83 83),Z2345,Z2345⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4403 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,(R Z5574 u93 93),Z811,Z811⟩,⟨Z1760,Z6318,Z1760,Z1760⟩,⟨(R (R (R Z2664 u83 83) u116 116) u123 123),Z7196,(R (R (R Z2664 u83 83) u116 116) u123 123),(R (R (R Z2664 u83 83) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),Z4836,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z5699,Z1077,Z1077⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6514 u104 104),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7590 u28 28) u83 83),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5031,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1235,(R Z5864 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R (R Z7851 u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z680,Z5356,Z680,Z680⟩,⟨(R (R Z1603 u93 93) u127 127),Z6112,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),(R Z6915 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z5401,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),Z6172,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6995 u28 28),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z267,Z4561,Z267,Z267⟩,⟨(R Z887 u20 20),Z5612,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z6386 u108 108),Z1819,Z1819⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7356 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5765,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z6566 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7723 u104 104) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5223 u93 93),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1338,Z5994,Z1338,Z1338⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6760 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z778,(R Z5519 u93 93),Z778,Z778⟩,⟨(R u65 Z1704 65),Z6224,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z7078 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R Z298 u69 69),(R Z4709 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z940 u20 20),Z5644,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,(R Z6428 u83 83),Z1835,Z1835⟩,⟨(R u63 Z2839 63),(R (R Z7449 u28 28) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨Z1184,Z5786,Z1184,Z1184⟩,⟨(R Z2024 u104 104),(R Z6614 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7755 u28 28) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z598 u108 108),Z5270,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u91 Z1426 91),Z6030,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2295,(R Z6861 u116 116),Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z799,(R Z5548 u93 93),Z799,Z799⟩,⟨Z1746,Z6284,Z1746,Z1746⟩,⟨Z2619,(R Z7148 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),Z4794,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,Z5682,Z1032,Z1032⟩,⟨Z1893,(R Z6476 u104 104),Z1893,Z1893⟩,⟨Z2897,(R (R Z7479 u104 104) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z486,Z4996,Z486,Z486⟩,⟨Z1217,Z5841,Z1217,Z1217⟩,⟨(R u57 Z2089 57),(R Z6656 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7813 u108 108) u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5307 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6080,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),Z6892,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4413 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),(R Z5579 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z6332 u104 104),Z1764,Z1764⟩,⟨Z2669,Z7201,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z343 7),Z4843,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5705,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z6524,Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R (R Z7595 u28 28) u83 83) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z526 107),Z5037,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1253 57),Z5956,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,(R Z6702 u116 116),Z2151,Z2151⟩,Z3323⟩,⟨⟨(R Z699 u94 94),Z5360,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6126,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),(R Z6922 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),Z5406,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),Z6188,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z7018 u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨Z271,Z4581,Z271,Z271⟩,⟨Z895,Z5627,Z895,Z895⟩,⟨Z1823,Z6398,Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R Z7379 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4889,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R Z5770 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7734 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z575,(R (R Z5231 u93 93) u117 117),Z575,Z575⟩,⟨(R u91 Z1370 91),Z6002,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2253,(R Z6788 u104 104),Z2253,Z2253⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4026,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z783,(R Z5526 u93 93),Z783,Z783⟩,⟨Z1717,Z6236,Z1717,Z1717⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7097 u28 28) u83 83),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),Z4745,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1007 84),Z5650,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,(R (R Z6436 u83 83) u108 108),Z1848,Z1848⟩,⟨Z2857,Z7455,Z2857,Z2857⟩⟩,⟨⟨Z472,(R Z4948 u117 117),Z472,Z472⟩,⟨Z1197,Z5823,Z1197,Z1197⟩,⟨Z2036,(R Z6624 u116 116),Z2036,Z2036⟩,⟨(R u126 Z3198 126),(R (R Z7762 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z612,Z5287,Z612,Z612⟩,⟨(R u84 Z1431 84),Z6044,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6874 u104 104) u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z803,(R (R Z5562 u93 93) u117 117),Z803,Z803⟩,⟨Z1752,(R Z6298 u83 83),Z1752,Z1752⟩,⟨Z2631,(R Z7169 u108 108),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z331 71),(R Z4820 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1047,Z5688,Z1047,Z1047⟩,⟨Z1898,(R Z6488 u116 116),Z1898,Z1898⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7488 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z490,Z5006,Z490,Z490⟩,⟨Z1222,Z5850,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6672,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3302 126),(R (R Z7825 u104 104) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R Z5334 u93 93),Z654,Z654⟩,⟨(R u63 Z1557 63),(R Z6088 u108 108),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2388 126),(R Z6896 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4455 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z845 65),Z5588,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),(R Z6344 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2677,(R (R Z7255 u28 28) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),Z4852,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5715,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6532,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),(R (R (R Z7625 u83 83) u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5044,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u121 Z1271 121),Z5964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6712 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3327⟩,⟨⟨(R Z704 u94 94),Z5371,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1639,Z6136,Z1639,Z1639⟩,⟨(R Z2451 u127 127),Z6937,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R Z5412 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z6200,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2515 57),(R Z7043 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z290,(R Z4633 u117 117),Z290,Z290⟩,⟨(R u84 Z903 84),Z5632,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z6408 u83 83),Z1827,Z1827⟩,⟨Z2826,(R Z7424 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z443,(R Z4894 u117 117),Z443,Z443⟩,⟨(R u71 Z1158 71),(R Z5775 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z6594 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7743 u28 28) u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z584,Z5245,Z584,Z584⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6010 u104 104),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2257,(R Z6842 u28 28),Z2257,Z2257⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z788,(R Z5534 u93 93),Z788,Z788⟩,⟨Z1729,Z6252,Z1729,Z1729⟩,⟨Z2596,(R Z7123 u104 104),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),Z4777,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 (R Z1017 u83 83) 84),Z5660,(R u84 (R Z1017 u83 83) 84),(R u84 (R Z1017 u83 83) 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6448 u83 83),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2874 u117 117),(R Z7463 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z478,(R Z4971 u93 93),Z478,Z478⟩,⟨(R Z1205 u20 20),Z5829,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2046,(R Z6634 u104 104),Z2046,Z2046⟩,⟨(R u126 Z3204 126),(R Z7780 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨(R u84 Z1437 84),(R Z6052 u83 83),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2334,Z6884,Z2334,Z2334⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z807,(R Z5567 u93 93),Z807,Z807⟩,⟨Z1756,Z6308,Z1756,Z1756⟩,⟨Z2651,Z7179,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),(R Z4824 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5694 u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R Z1918 u117 117),Z6500,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2926 u116 116),(R (R Z7526 u28 28) u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z514 u27 27),Z5015,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1226 84),(R Z5857 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6684 u104 104) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7842 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5346,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1569 63),Z6100,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2394 126),Z6900,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4494,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z859 u83 83),Z5595,(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1794,Z6354,Z1794,Z1794⟩,⟨(R Z2689 u20 20),(R (R Z7288 u108 108) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z386 u104 104),Z4857,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1123 u94 94),Z5740,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,(R Z6544 u28 28),Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R (R Z7647 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z550,Z5049,Z550,Z550⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5978 u83 83),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2186 u108 108),Z6733,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3353⟩,⟨⟨(R u7 Z713 7),(R Z5378 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z6148,Z1649,Z1649⟩,⟨Z2463,(R Z6942 u108 108),Z2463,Z2463⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z5397,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),(R Z6164 u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6972 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z881,Z5606,Z881,Z881⟩,⟨(R u107 Z1808 107),Z6376,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7302 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z415 65),Z4866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5748 u117 117),Z1129,Z1129⟩,⟨Z1975,(R Z6560 u28 28),Z1975,Z1975⟩,⟨(R u121 Z2963 121),(R Z7687 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R Z5204 u117 117),Z559,Z559⟩,⟨Z1328,Z5988,Z1328,Z1328⟩,⟨(R u107 Z2230 107),Z6752,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R Z5515 u93 93),Z771,Z771⟩,⟨(R u65 Z1700 65),(R Z6214 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7068,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4695 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z909,Z5640,Z909,Z909⟩,⟨Z1832,(R Z6420 u83 83),Z1832,Z1832⟩,⟨(R u63 Z2833 63),(R Z7446 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z454,Z4901,Z454,Z454⟩,⟨(R u71 Z1175 71),Z5781,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6608,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R Z7752 u28 28) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z595 u108 108),Z5260,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6024 u116 116),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2262,Z6856,Z2262,Z2262⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z796,(R Z5544 u93 93),Z796,Z796⟩,⟨Z1741,Z6272,Z1741,Z1741⟩,⟨Z2611,(R Z7136 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z320 71),Z4787,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5669,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1876,Z6464,Z1876,Z1876⟩,⟨Z2884,(R Z7474 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z483,Z4986,Z483,Z483⟩,⟨Z1212,Z5838,Z1212,Z1212⟩,⟨Z2055,(R Z6646 u116 116),Z2055,Z2055⟩,⟨(R u63 Z3229 63),(R Z7806 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5303 u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1461,(R Z6064 u28 28),Z1461,Z1461⟩,⟨Z2346,Z6889,Z2346,Z2346⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),(R Z5575 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6324,Z1761,Z1761⟩,⟨(R (R Z2665 u83 83) u123 123),(R Z7197 u104 104),(R (R Z2665 u83 83) u123 123),(R (R Z2665 u83 83) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4838,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5700,Z1079,Z1079⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6516 u104 104),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z7591 u28 28) u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u91 Z522 91),Z5033,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u57 Z1242 57),Z5866,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R (R Z6696 u108 108) u116 116),Z2136,Z2136⟩,Z3320⟩,⟨⟨Z683,Z5357,Z683,Z683⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u63 Z2415 63),Z6916,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),Z5403,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6176,Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R (R Z6996 u28 28) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z268,Z4562,Z268,Z268⟩,⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,Z6392,Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5766,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z6568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7728 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5224 u93 93),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z1339 u94 94),Z5996,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6762 u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z779,(R Z5522 u93 93),Z779,Z779⟩,⟨Z1706,(R Z6226 u116 116),Z1706,Z1706⟩,⟨Z2564,(R Z7080 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z303 7),Z4739,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5645,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1836,(R (R Z6430 u83 83) u104 104),Z1836,Z1836⟩,⟨(R u63 Z2840 63),(R (R Z7451 u28 28) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z467,Z4944,Z467,Z467⟩,⟨Z1186,(R Z5819 u117 117),Z1186,Z1186⟩,⟨Z2031,Z6618,Z2031,Z2031⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6032,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2310,(R Z6864 u104 104),Z2310,Z2310⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z800,(R Z5549 u93 93),Z800,Z800⟩,⟨Z1749,(R Z6288 u116 116),Z1749,Z1749⟩,⟨Z2620,(R Z7150 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),(R Z4795 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1038,Z5684,Z1038,Z1038⟩,⟨Z1894,(R Z6480 u108 108),Z1894,Z1894⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7481 u104 104) u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z487,Z4997,Z487,Z487⟩,⟨(R u84 Z1219 84),Z5844,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),(R Z6660 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7817 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5308 u117 117),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6082 u104 104),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2382 126),Z6893,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩⟩,⟨⟨⟨Z163,(R Z4415 u93 93),Z163,Z163⟩,⟨(R u1 Z828 1),(R (R Z5581 u93 93) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z6334 u108 108),Z1765,Z1765⟩,⟨Z2671,(R Z7251 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z4844,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5711,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R Z6526 u116 116),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R (R Z7596 u28 28) u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5040,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u57 Z1254 57),Z5958,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6704 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3324⟩,⟨⟨(R Z701 u94 94),Z5361,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6128,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2434 107),Z6932,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z5408 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z6190,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z7020 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z287,Z4583,Z287,Z287⟩,⟨Z897,(R Z5628 u117 117),Z897,Z897⟩,⟨Z1824,Z6400,Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z7406 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4890 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z6584 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7735 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z577,(R Z5233 u93 93),Z577,Z577⟩,⟨(R u91 Z1373 91),Z6004,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2254,(R Z6789 u108 108),Z2254,Z2254⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z784,(R Z5527 u93 93),Z784,Z784⟩,⟨Z1723,Z6240,Z1723,Z1723⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7110,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z309 7),Z4746,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1008 84),Z5656,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6440 u83 83),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2858,(R Z7456 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z473,Z4950,Z473,Z473⟩,⟨Z1198,Z5825,Z1198,Z1198⟩,⟨Z2041,Z6626,Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z615,(R Z5288 u117 117),Z615,Z615⟩,⟨Z1432,Z6046,Z1432,Z1432⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6876 u104 104) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4297 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z804,(R Z5563 u93 93),Z804,Z804⟩,⟨Z1753,(R Z6300 u83 83),Z1753,Z1753⟩,⟨Z2632,(R Z7172 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),(R Z4821 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1049,Z5690,Z1049,Z1049⟩,⟨Z1899,Z6492,Z1899,Z1899⟩,⟨Z2908,(R Z7502 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨Z1223,(R Z5853 u117 117),Z1223,Z1223⟩,⟨(R u121 Z2115 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R (R Z7828 u108 108) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,(R (R Z5336 u93 93) u117 117),Z657,Z657⟩,⟨(R u63 Z1562 63),Z6092,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2390 126),(R Z6897 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4470,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z847 65),Z5591,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z6348,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2678,(R Z7256 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z365 71),Z4853,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5730,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6536 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),(R (R Z7632 u83 83) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,Z5045,Z546,Z546⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5968,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,Z3328⟩,⟨⟨Z705,Z5375,Z705,Z705⟩,⟨Z1640,Z6138,Z1640,Z1640⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),(R Z5413 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z7049 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z4655,Z291,Z291⟩,⟨(R u84 Z904 84),Z5633,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,(R (R Z6412 u28 28) u83 83),Z1828,Z1828⟩,⟨(R u63 Z2827 63),(R Z7429 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z446,Z4895,Z446,Z446⟩,⟨(R u71 Z1163 71),Z5776,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z6596 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7746 u28 28) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z586,Z5248,Z586,Z586⟩,⟨(R (R u91 (R Z1391 u83 83) 91) u123 123),(R Z6012 u104 104),(R (R u91 (R Z1391 u83 83) 91) u123 123),(R (R u91 (R Z1391 u83 83) 91) u123 123)⟩,⟨Z2258,(R (R Z6843 u28 28) u104 104),Z2258,Z2258⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4041,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z790,(R Z5535 u93 93),Z790,Z790⟩,⟨Z1734,(R Z6256 u28 28),Z1734,Z1734⟩,⟨Z2605,(R Z7128 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),Z4778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u116 116),Z5661,(R (R u84 (R Z1018 u83 83) 84) u116 116),(R (R u84 (R Z1018 u83 83) 84) u116 116)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6450,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7466 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z479,(R Z4973 u93 93),Z479,Z479⟩,⟨Z1206,Z5830,Z1206,Z1206⟩,⟨Z2047,(R Z6636 u104 104),Z2047,Z2047⟩,⟨(R u126 Z3205 126),(R (R Z7787 u104 104) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z623,Z5298,Z623,Z623⟩,⟨(R u84 Z1438 84),Z6054,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2336,Z6885,Z2336,Z2336⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,(R Z5570 u93 93),Z808,Z808⟩,⟨Z1757,(R Z6310 u28 28),Z1757,Z1757⟩,⟨(R (R Z2660 u116 116) u123 123),Z7182,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5695,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z1919 u69 69),Z6502,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7527 u28 28) u108 108),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z515 u43 43),Z5016,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),(R Z5858 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6686 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3315 u127 127),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5348 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1574 u27 27),Z6104,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2401,Z6902,Z2401,Z2401⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4495,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z864,Z5596,Z864,Z864⟩,⟨(R u107 Z1796 107),Z6356,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2690 u20 20),Z7293,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z387,Z4861,Z387,Z387⟩,⟨(R Z1124 u94 94),Z5741,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1971 u104 104),(R Z6548 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),(R Z7649 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z551,(R Z5051 u117 117),Z551,Z551⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5980 u83 83),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2187,(R Z6738 u28 28),Z2187,Z2187⟩,Z3355⟩,⟨⟨(R u7 Z714 7),Z5379,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1650,(R Z6150 u104 104),Z1650,Z1650⟩,⟨Z2472,(R Z6944 u116 116),Z2472,Z2472⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z5398,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),Z6166,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2490,(R Z6982 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4507,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z882,Z5610,Z882,Z882⟩,⟨Z1814,Z6380,Z1814,Z1814⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7340,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z418 65),Z4880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5750,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u104 104),(R (R Z6562 u28 28) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7691 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z561,Z5206,Z561,Z561⟩,⟨(R Z1336 u94 94),(R Z5990 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6754 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,(R (R Z5517 u93 93) u117 117),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z6216 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7072 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4699,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z915,Z5641,Z915,Z915⟩,⟨Z1833,(R Z6424 u83 83),Z1833,Z1833⟩,⟨(R u63 Z2836 63),(R Z7447 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z456,Z4929,Z456,Z456⟩,⟨(R Z1177 u83 83),(R Z5783 u117 117),(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨(R u71 Z2022 71),(R Z6610 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7753 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R Z596 u108 108),Z5261,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1423 91),Z6026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2263 u43 43),(R Z6858 u104 104),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z797,(R Z5545 u93 93),Z797,Z797⟩,⟨Z1743,(R Z6276 u104 104),Z1743,Z1743⟩,⟨(R Z2612 u116 116),Z7146,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4789,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5670,Z1023,Z1023⟩,⟨Z1879,Z6468,Z1879,Z1879⟩,⟨Z2885,(R Z7477 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z484,(R Z4987 u117 117),Z484,Z484⟩,⟨(R u84 Z1213 84),(R Z5839 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2056,(R Z6648 u116 116),Z2056,Z2056⟩,⟨(R u63 Z3231 63),(R (R Z7808 u104 104) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z647 u69 69),Z5304,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1464,Z6068,Z1464,Z1464⟩,⟨Z2347,Z6890,Z2347,Z2347⟩,Z3517⟩⟩,⟨⟨⟨Z141,(R (R Z4407 u93 93) u117 117),Z141,Z141⟩,⟨(R u1 Z817 1),(R (R Z5577 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z6328,Z1762,Z1762⟩,⟨Z2667,(R Z7198 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z341 7),Z4839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R Z5702 u117 117),Z1082,Z1082⟩,⟨Z1924,(R Z6518 u108 108),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R (R (R Z7592 u28 28) u83 83) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z523 107),Z5034,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1244 57),(R Z5869 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2140,(R Z6698 u108 108),Z2140,Z2140⟩,Z3321⟩,⟨⟨Z689,Z5358,Z689,Z689⟩,⟨Z1614,(R Z6118 u83 83),Z1614,Z1614⟩,⟨(R Z2423 u43 43),Z6917,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),(R Z5404 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z6182 u83 83),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u104 104),(R (R Z6999 u28 28) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z269,Z4571,Z269,Z269⟩,⟨(R u84 Z892 84),Z5625,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,(R Z6394 u116 116),Z1821,Z1821⟩,⟨(R u126 Z2812 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7729 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z573,(R Z5227 u93 93),Z573,Z573⟩,⟨(R Z1340 u94 94),Z5998,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6763,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z780,(R Z5524 u93 93),Z780,Z780⟩,⟨Z1712,(R Z6228 u116 116),Z1712,Z1712⟩,⟨Z2570,Z7087,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z304 7),Z4741,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5647 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1837,(R (R Z6432 u83 83) u104 104),Z1837,Z1837⟩,⟨(R u63 Z2842 63),(R Z7452 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z469,Z4946,Z469,Z469⟩,⟨Z1191,Z5820,Z1191,Z1191⟩,⟨Z2033,Z6620,Z2033,Z2033⟩,⟨(R u126 Z3195 126),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z606,Z5274,Z606,Z606⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6036,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2313,(R Z6865 u108 108),Z2313,Z2313⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4274,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z801,(R Z5559 u93 93),Z801,Z801⟩,⟨Z1750,Z6292,Z1750,Z1750⟩,⟨Z2623,(R Z7154 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z4796,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,Z5685,Z1044,Z1044⟩,⟨Z1895,Z6484,Z1895,Z1895⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7482 u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z488,Z4999,Z488,Z488⟩,⟨(R u84 Z1220 84),Z5845,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2093 57),Z6664,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7821 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z652,Z5310,Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6084 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2384 126),Z6894,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4422,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z830 1),(R (R Z5582 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1787 u43 43),Z6340,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2672,(R (R Z7252 u28 28) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z361 71),Z4846,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5712,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6528 u116 116),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R (R Z7610 u83 83) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z531 91),Z5042,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5960,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6708,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨(R Z702 u94 94),Z5367,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,(R Z6130 u28 28),Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z6934,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z5409,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),Z6192,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2509 57),(R Z7036 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z4622,Z288,Z288⟩,⟨(R u84 Z901 84),Z5629,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z6404 u83 83),Z1825,Z1825⟩,⟨(R u126 Z2818 126),(R (R Z7418 u83 83) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4891,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5772,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z6588 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R (R Z7737 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z578,Z5241,Z578,Z578⟩,⟨(R u91 Z1379 91),Z6006,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2255,(R Z6791 u116 116),Z2255,Z2255⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R Z5529 u93 93),Z785,Z785⟩,⟨Z1724,(R Z6244 u83 83),Z1724,Z1724⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7113 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z310 7),Z4749,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1010 84),Z5657,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6442 u83 83) u116 116),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7459 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R Z4966 u93 93),Z476,Z476⟩,⟨Z1202,Z5826,Z1202,Z1202⟩,⟨Z2042,Z6628,Z2042,Z2042⟩,⟨(R u126 Z3201 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,Z5290,Z618,Z618⟩,⟨Z1433,Z6048,Z1433,Z1433⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6879 u108 108) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4298 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,(R Z5564 u93 93),Z805,Z805⟩,⟨Z1754,Z6304,Z1754,Z1754⟩,⟨(R Z2634 u179 179),Z7173,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4822 u93 93) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5691,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1902,(R Z6494 u28 28),Z1902,Z1902⟩,⟨Z2913,(R Z7512 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z492,Z5010,Z492,Z492⟩,⟨Z1224,Z5854,Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R Z6680 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3304 126),(R Z7832 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z663,(R Z5338 u93 93),Z663,Z663⟩,⟨(R u63 Z1563 63),(R Z6094 u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2391 126),Z6898,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4474,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z854 65),Z5592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z6350 u83 83),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2680,Z7259,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),Z4854,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5736,Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),(R Z7633 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,(R Z5047 u117 117),Z547,Z547⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5972,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2183 u108 108),Z6716,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3351⟩,⟨⟨(R u7 Z707 7),Z5376,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z6142,Z1641,Z1641⟩,⟨Z2459,Z6940,Z2459,Z2459⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,Z5415,Z758,Z758⟩,⟨(R u65 Z1694 65),Z6204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z7052,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z4666,Z292,Z292⟩,⟨(R u84 Z905 84),Z5636,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,(R Z6414 u83 83),Z1829,Z1829⟩,⟨Z2828,(R Z7439 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z450,Z4896,Z450,Z450⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7748 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z589,Z5251,Z589,Z589⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R Z6016 u108 108),(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨Z2259,(R (R Z6844 u28 28) u108 108),Z2259,Z2259⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z791,(R Z5537 u93 93),Z791,Z791⟩,⟨Z1735,Z6260,Z1735,Z1735⟩,⟨(R Z2607 u116 116),(R Z7130 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4779,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 (R Z1019 u83 83) 84) u116 116),Z5665,(R (R u84 (R Z1019 u83 83) 84) u116 116),(R (R u84 (R Z1019 u83 83) 84) u116 116)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6452,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2876 u127 127),(R Z7469 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z480,(R Z4977 u93 93),Z480,Z480⟩,⟨(R Z1207 u20 20),(R Z5832 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,(R Z6638 u108 108),Z2052,Z2052⟩,⟨(R u126 Z3207 126),(R Z7798 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,(R Z5299 u117 117),Z625,Z625⟩,⟨Z1439,Z6056,Z1439,Z1439⟩,⟨Z2342,Z6886,Z2342,Z2342⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4374 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z809,(R Z5572 u93 93),Z809,Z809⟩,⟨Z1758,(R Z6312 u28 28),Z1758,Z1758⟩,⟨(R (R (R Z2661 u83 83) u116 116) u123 123),(R Z7192 u28 28),(R (R (R Z2661 u83 83) u116 116) u123 123),(R (R (R Z2661 u83 83) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5696,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6508,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2928 u104 104),(R (R Z7529 u28 28) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5019,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1228,Z5860,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6688 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,(R (R Z7845 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5350,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1584 91),Z6108,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u63 Z2404 63),Z6908,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3632⟩⟩,⟨⟨⟨Z189,(R Z4498 u117 117),Z189,Z189⟩,⟨Z869,Z5601,Z869,Z869⟩,⟨Z1797,Z6358,Z1797,Z1797⟩,⟨(R Z2691 u20 20),(R Z7297 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z5743 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1972 u104 104),(R (R Z6550 u28 28) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7651 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z553,(R Z5052 u117 117),Z553,Z553⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5982,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2188 u108 108),(R Z6744 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3357⟩,⟨⟨(R u7 Z716 7),Z5380,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,(R Z6152 u104 104),Z1651,Z1651⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6945,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z5399 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),Z6168,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6993 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨Z884,Z5611,Z884,Z884⟩,⟨Z1818,(R Z6382 u104 104),Z1818,Z1818⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7342,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z421 65),Z4881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z5763,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R (R Z6564 u28 28) u116 116),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7716 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,(R Z5222 u93 93),Z564,Z564⟩,⟨(R Z1337 u94 94),(R Z5992 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6758,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,(R Z5518 u93 93),Z777,Z777⟩,⟨(R u65 Z1703 65),(R Z6218 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R Z7077 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4703,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5643 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1834,(R Z6426 u83 83),Z1834,Z1834⟩,⟨Z2838,(R (R Z7448 u28 28) u104 104),Z2838,Z2838⟩⟩,⟨⟨Z457,Z4931,Z457,Z457⟩,⟨Z1182,(R Z5784 u117 117),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6612 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7754 u28 28) u104 104),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R Z597 u108 108),Z5266,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6028,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2267 u43 43),(R Z6859 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4221,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z798,(R Z5546 u93 93),Z798,Z798⟩,⟨Z1744,(R Z6280 u108 108),Z1744,Z1744⟩,⟨Z2613,(R Z7147 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z4793,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1025,Z5681,Z1025,Z1025⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,⟨Z2888,Z7478,Z2888,Z2888⟩⟩,⟨⟨Z485,Z4989,Z485,Z485⟩,⟨(R u84 Z1215 84),Z5840,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7810 u104 104) u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5305,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6076,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),(R Z6891 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩⟩,⟨⟨⟨Z159,(R Z4409 u93 93),Z159,Z159⟩,⟨(R u1 Z819 1),(R Z5578 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1763,(R Z6330 u104 104),Z1763,Z1763⟩,⟨Z2668,(R Z7200 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z342 7),Z4842,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R Z5703 u117 117),Z1088,Z1088⟩,⟨Z1925,(R Z6520 u108 108),Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R (R (R Z7593 u28 28) u83 83) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u91 Z525 91),Z5036,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u57 Z1245 57),Z5954,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,(R Z6700 u108 108),Z2145,Z2145⟩,Z3322⟩,⟨⟨Z691,(R Z5359 u117 117),Z691,Z691⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6124,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2428 107),Z6918,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),Z5405,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z6184 u83 83),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7000 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z270,Z4578,Z270,Z270⟩,⟨(R u84 Z894 84),Z5626,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z6396 u116 116),Z1822,Z1822⟩,⟨(R u126 Z2813 126),(R Z7361 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4887,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5769,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6576,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7732 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z574,(R Z5230 u93 93),Z574,Z574⟩,⟨(R u91 Z1368 91),Z6000,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6783 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z4022,Z35,Z35⟩,⟨Z781,(R Z5525 u93 93),Z781,Z781⟩,⟨Z1715,Z6232,Z1715,Z1715⟩,⟨Z2576,(R Z7090 u104 104),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z4743,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z943 u27 27),(R Z5648 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1838,(R (R Z6434 u83 83) u108 108),Z1838,Z1838⟩,⟨Z2848,Z7454,Z2848,Z2848⟩⟩,⟨⟨Z470,Z4947,Z470,Z470⟩,⟨Z1196,Z5821,Z1196,Z1196⟩,⟨Z2035,(R Z6622 u116 116),Z2035,Z2035⟩,⟨(R u126 Z3197 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R u91 Z1430 91),Z6040,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6867 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z802,(R Z5561 u93 93),Z802,Z802⟩,⟨Z1751,Z6294,Z1751,Z1751⟩,⟨Z2630,(R Z7158 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z330 71),Z4797,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,Z5687,Z1046,Z1046⟩,⟨Z1897,(R Z6486 u116 116),Z1897,Z1897⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7484 u108 108) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z489,Z5000,Z489,Z489⟩,⟨(R u84 Z1221 84),(R Z5848 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2102 57),(R Z6668 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3301 126),(R (R Z7823 u104 104) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z653,(R Z5332 u93 93),Z653,Z653⟩,⟨Z1553,(R Z6086 u108 108),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6895,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4451,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z843 65),(R Z5584 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z6342 u116 116),Z1788,Z1788⟩,⟨Z2674,(R (R Z7253 u28 28) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z4847,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5714,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6530,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7616 u83 83) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5043 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u121 Z1270 121),Z5962,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6710 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3326⟩,⟨⟨(R Z703 u94 94),(R Z5369 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,(R Z6132 u28 28),Z1638,Z1638⟩,⟨(R u107 Z2440 107),(R Z6936 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),Z5410,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R Z6196 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z7038,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,Z4631,Z289,Z289⟩,⟨(R u84 Z902 84),Z5630,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1826,(R Z6406 u83 83),Z1826,Z1826⟩,⟨Z2825,(R (R Z7419 u83 83) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4892,Z440,Z440⟩,⟨(R u7 Z1149 7),Z5774,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3079,(R Z7742 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z583,(R Z5243 u117 117),Z583,Z583⟩,⟨(R (R u91 (R Z1389 u83 83) 91) u123 123),Z6008,(R (R u91 (R Z1389 u83 83) 91) u123 123),(R (R u91 (R Z1389 u83 83) 91) u123 123)⟩,⟨Z2256,(R Z6841 u28 28),Z2256,Z2256⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z787,(R Z5530 u93 93),Z787,Z787⟩,⟨Z1726,Z6248,Z1726,Z1726⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7120,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z311 7),Z4774,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1013 84),Z5658,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6444 u83 83) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7460,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z477,(R Z4968 u93 93),Z477,Z477⟩,⟨(R Z1203 u20 20),(R Z5828 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,Z6632,Z2044,Z2044⟩,⟨(R u126 Z3202 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,Z5292,Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z6050 u83 83),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2325,(R Z6883 u116 116),Z2325,Z2325⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,(R Z5566 u93 93),Z806,Z806⟩,⟨Z1755,Z6306,Z1755,Z1755⟩,⟨(R Z2635 u179 179),(R Z7178 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z334,(R Z4823 u93 93),Z334,Z334⟩,⟨(R (R Z1072 u69 69) u117 117),Z5693,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1908,(R Z6496 u28 28),Z1908,Z1908⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7524 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z493,Z5013,Z493,Z493⟩,⟨(R u84 Z1225 84),Z5855,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3305 126),(R (R Z7835 u104 104) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5344,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1568 63),(R Z6096 u116 116),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2393 126),(R Z6899 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3551⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4486,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z856 65),Z5593,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),(R Z6352 u83 83),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2683,(R Z7260 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z368 71),Z4856,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5738,Z1114,Z1114⟩,⟨Z1957,(R Z6542 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7646 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,Z5048,Z548,Z548⟩,⟨Z1288,Z5976,Z1288,Z1288⟩,⟨(R Z2185 u108 108),Z6731,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352⟩,⟨⟨(R u7 Z710 7),Z5377,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6144,Z1642,Z1642⟩,⟨Z2461,(R Z6941 u104 104),Z2461,Z2461⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,(R Z5513 u93 93),Z768,Z768⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z4675,Z293,Z293⟩,⟨(R u84 Z906 84),Z5638,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1830,(R Z6416 u83 83),Z1830,Z1830⟩,⟨Z2829,(R Z7442 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z452,(R Z4898 u117 117),Z452,Z452⟩,⟨(R u71 Z1169 71),(R Z5779 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6600,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7749 u28 28) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z593,Z5253,Z593,Z593⟩,⟨(R (R u91 (R Z1393 u83 83) 91) u123 123),Z6020,(R (R u91 (R Z1393 u83 83) 91) u123 123),(R (R u91 (R Z1393 u83 83) 91) u123 123)⟩,⟨Z2260,(R (R Z6846 u28 28) u116 116),Z2260,Z2260⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z794,(R (R Z5538 u93 93) u117 117),Z794,Z794⟩,⟨Z1739,Z6264,Z1739,Z1739⟩,⟨(R Z2608 u116 116),(R (R Z7133 u28 28) u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4780 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u116 116),Z5666,(R (R u84 (R Z1020 u83 83) 84) u116 116),(R (R u84 (R Z1020 u83 83) 84) u116 116)⟩,⟨Z1871,(R Z6456 u28 28),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7470 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z481,Z4983,Z481,Z481⟩,⟨(R Z1208 u20 20),(R Z5833 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,(R Z6640 u108 108),Z2053,Z2053⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7799 u108 108),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z629,Z5300,Z629,Z629⟩,⟨(R u84 Z1440 84),Z6058,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2344,Z6887,Z2344,Z2344⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4390 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z810,(R (R Z5573 u93 93) u117 117),Z810,Z810⟩,⟨Z1759,Z6316,Z1759,Z1759⟩,⟨(R (R (R Z2663 u83 83) u116 116) u123 123),Z7193,(R (R (R Z2663 u83 83) u116 116) u123 123),(R (R (R Z2663 u83 83) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R Z5698 u117 117),Z1076,Z1076⟩,⟨(R (R Z1921 u69 69) u117 117),Z6512,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7566 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5029,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1232,(R Z5863 u117 117),Z1232,Z1232⟩,⟨(R u121 Z2126 121),(R Z6692 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R (R Z7848 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z679,Z5353,Z679,Z679⟩,⟨(R u91 Z1585 91),Z6110,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u63 Z2409 63),Z6910,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4502,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z871,Z5602,Z871,Z871⟩,⟨(R u107 Z1799 107),Z6360,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,Z7298,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z392 1),Z4863,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5744,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1973 u104 104),(R (R Z6552 u28 28) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7663 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,Z5054,Z555,Z555⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5984,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2226 107),Z6747,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3359⟩,⟨⟨(R u7 Z719 7),(R Z5393 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,(R Z6154 u108 108),Z1652,Z1652⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6949 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40503 ok40503)
