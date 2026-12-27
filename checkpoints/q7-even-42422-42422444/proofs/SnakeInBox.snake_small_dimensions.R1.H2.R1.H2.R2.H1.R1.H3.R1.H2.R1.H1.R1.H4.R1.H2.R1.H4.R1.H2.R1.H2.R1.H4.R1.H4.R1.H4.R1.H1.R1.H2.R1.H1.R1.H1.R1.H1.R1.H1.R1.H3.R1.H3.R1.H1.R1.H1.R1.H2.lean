import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561923440716) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 981896874993221704) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418185) (lf 7969930297422576746566) (lf 62127843418185) (lf 62127843418185)) (lf 3318163)) (node (node (lf 1155085) (lf 1008892084880998428) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9150593984532266614870) (lf 7583703081) (lf 7583703081)) (lf 66526426882133) (lf 3424585)) (node (node (lf 117110136283283) (lf 112156897542188) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124077) (lf 7674593206973476683784) (lf 4094124077) (lf 4094124077)) (lf 123709958062288) (lf 3375485)) (node (node (lf 10671579287) (lf 112155286896694) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 7305793440084505690132) (lf 48933166964745) (lf 48933166964745)) (lf 1925295) (lf 11275108392))) (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 1035945568885194824) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5839167571) (lf 3260687)) (node (node (lf 1302673) (lf 954855485617012776) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 666609718919331852) (lf 12148170899) (lf 12148170899)) (lf 136354476007638) (lf 3359063)) (node (node (lf 963857191810515078) (lf 136347495727148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 401441) (lf 1044943974328483848) (lf 401441) (lf 401441)) (lf 1603345245797105700) (lf 14630838362)) (node (node (lf 2617548835) (lf 116554944118838) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 7305676349792728727578) (lf 129206375243971) (lf 129206375243971)) (lf 1085497268139327664) (lf 16107044908))) (node (node (node (lf 13221568645) (lf 15704342628) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 131948912345160) (lf 33538393350187) (lf 33538393350187)) (lf 12544308436063486623764) (lf 3211553)) (node (node (lf 3288604689) (lf 1080962874132037676) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 891803993939427366) (lf 3691307031) (lf 3691307031)) (lf 1826911) (lf 3539297)) (node (node (lf 981871590655615122) (lf 954862082686779444) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 7969660049559096819724) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 112155286896647)) (node (node (lf 55528894308389) (lf 126450683117622) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 7305703377987562766374) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 589878))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880769052) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 9150639015030982262860) (lf 11879702699) (lf 11879702699)) (lf 122610110882003) (lf 3178809)) (node (node (lf 1812111379) (lf 102261292744748) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 6493929528659879837704) (lf 34638576050203) (lf 34638576050203)) (lf 14967070927) (lf 3408241)) (node (node (lf 87971467575436) (lf 8043744285419708792884) (lf 87971467575436) (lf 87971467575436)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15772442827) (lf 123155772080156)) (node (node (lf 88859811084653856798556166) (lf 7822338323837052616762) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 7674737344151785357360) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 123157785346106)))) (node (node (node (node (lf 155659) (lf 126457528238156) (lf 155659) (lf 155659)) (node (lf 3288670217) (lf 1053954470104891464) (lf 3288670217) (lf 3288670217)) (node (lf 101553901283135817486237712) (lf 8191291228506517274698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3383707)) (node (node (lf 112710479126669) (lf 1080949679992668188) (lf 112710479126669) (lf 112710479126669)) (node (lf 131953275027624) (lf 1117012562409193562) (lf 131953275027624) (lf 131953275027624)) (lf 53332287332425) (lf 3195211)) (node (node (lf 117110136283269) (lf 116554944118828) (lf 117110136283269) (lf 117110136283269)) (node (lf 499741) (lf 7231916385199915925512) (lf 499741) (lf 499741)) (lf 123709555343520) (lf 3473789)) (node (node (lf 14966579351) (lf 123151745351734) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 7305631311597431685142) (lf 48933703852041) (lf 48933703852041)) (lf 1974385) (lf 136350717116456))) (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 119853479051336) (lf 58827831877675) (lf 58827831877675)) (lf 14698586323) (lf 3227927)) (node (node (lf 1433735) (lf 1035920280117641256) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 738671711003901972) (lf 1482805) (lf 1482805)) (lf 50033349713947) (lf 3490139)) (node (node (lf 50031738724379) (lf 918833285130797108) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (lf 56631493189671) (lf 16107233392)) (node (node (lf 11476967587) (lf 117654455762998) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 7674728328156437577760) (lf 981897982156300482) (lf 981897982156300482)) (lf 974947) (lf 12080185396))) (node (node (node (lf 11074183301) (lf 136354877866086) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 1117019159478976584) (lf 33538393350181) (lf 33538393350181)) (lf 119311307415701) (lf 3227943)) (node (node (lf 10805715085) (lf 112155286749228) (lf 10805715085) (lf 10805715085)) (node (lf 450613) (lf 134705745313866) (lf 450613) (lf 450613)) (lf 12913153249393756454942) (lf 3457381)) (node (node (lf 1286173) (lf 98962757976116) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 7010456379322219577356) (lf 55531042054213) (lf 55531042054213)) (lf 136905372803241) (lf 954875280248963148)) (node (node (lf 99517145063557) (lf 1117019159478976566) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886871693) (lf 7674728331454972461094) (lf 130305886871693) (lf 130305886871693)) (lf 958565) (lf 14630469686))) (node (node (node (lf 9740205152083120300038) (lf 1116978477548273692) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 9150548947436481200212) (lf 11745452199) (lf 11745452199)) (lf 122610110881943) (lf 3350935)) (node (node (lf 12013707411) (lf 112155286896684) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 5903651732698609958920) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8265145767599913156766) (lf 3506545)) (node (node (lf 2214846487) (lf 981883681524891700) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 7305604288900155785236) (lf 127008023044291) (lf 127008023044291)) (lf 1062978719843958954) (lf 131951865233436)) (node (node (lf 127004935774371) (lf 8265096210403906191418) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027448523) (lf 7674737355146901635140) (lf 14027448523) (lf 14027448523)) (lf 1007723) (lf 131953878499386)))) (node (node (node (node (lf 548883) (lf 119860995244116) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 116554944118856) (lf 128104984289447) (lf 128104984289447)) (lf 123709085556881) (lf 3293449)) (node (node (lf 112160656171140) (lf 9150539909450900865052) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466419) (lf 1117015860944076896) (lf 1466419) (lf 1466419)) (lf 123709622509781) (lf 3178833)) (node (node (lf 954862087049461892) (lf 117654455762988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341815) (lf 7305793433487435923464) (lf 4228341815) (lf 4228341815)) (lf 7181492323) (lf 9060286475)) (node (node (lf 6509830173) (lf 131948912115766) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 7674728322658879438870) (lf 1663051) (lf 1663051)) (lf 16175177961) (lf 589868))) (node (node (node (lf 2483101701) (lf 131956025983066) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 1117012562409111624) (lf 102816082649251) (lf 102816082649251)) (lf 14430134467) (lf 3195163)) (node (node (lf 1695919) (lf 954855486690852904) (lf 1695919) (lf 1695919)) (node (lf 134152566751396) (lf 738678308073668640) (lf 134152566751396) (lf 134152566751396)) (lf 122610245066907) (lf 3318163)) (node (node (lf 102815008792731) (lf 1008905279020384308) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 6124985642184786214924) (lf 14161584323) (lf 14161584323)) (lf 15638257891) (lf 117656804573228)) (node (node (lf 12013854883) (lf 119853479051318) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212802) (lf 7305658340891777351716) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1007667) (lf 119858847760436))) (node (node (node (lf 188423) (lf 756690504137375772) (lf 188423) (lf 188423)) (node (lf 11068316686594672459788) (lf 7896161338824648720460) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1098995421161226388) (lf 3162411)) (node (node (lf 11879456905) (lf 6711328812) (lf 11879456905) (lf 11879456905)) (node (lf 991287) (lf 5682227753418909384712) (lf 991287) (lf 991287)) (lf 123710025195727) (lf 3408231)) (node (node (lf 18143888187405) (lf 1116991671688036404) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 6493974566855176880140) (lf 117111747289221) (lf 117111747289221)) (lf 58830516477995) (lf 1117021359509012586)) (node (node (lf 810740302977712260) (lf 963872580610621498) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062963875027697860) (lf 7969876238833885413418) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007253) (lf 15704342582))) (node (node (node (lf 756683911430455428) (lf 1116978477548355612) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433767) (lf 1008922871475208276) (lf 1433767) (lf 1433767)) (lf 999917878962176198) (lf 3522881)) (node (node (lf 14161207443) (lf 123151745351724) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 6125057697579801018376) (lf 102816351084699) (lf 102816351084699)) (lf 53332287299617) (lf 3252619)) (node (node (lf 6375596059) (lf 1080962874132430900) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575395639430) (lf 7231844334202947633172) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131957302051020) (lf 11274731560)) (node (node (lf 1035923583082487942) (lf 8855419042361449857082) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198023) (lf 1044946177378304068) (lf 13893198023) (lf 13893198023)) (lf 208915397509180) (lf 14362001480)))) (node (node (node (node (lf 1204357) (lf 128657088397396) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 1117009263874179144) (lf 128104447385737) (lf 128104447385737)) (lf 1080978823360118928) (lf 3244301)) (node (node (lf 647199) (lf 9150620974244193681436) (lf 647199) (lf 647199)) (node (lf 3959840803) (lf 1117024657037197412) (lf 3959840803) (lf 3959840803)) (lf 1117015867454570708) (lf 3424597)) (node (node (lf 10256777044238822162438) (lf 1053962166686400556) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015844126878) (lf 1044942874816839688) (lf 105015844126878) (lf 105015844126878)) (lf 15772442819) (lf 1105992)) (node (node (lf 88521290514576) (lf 1035940071326974006) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385788735498) (lf 7010483408616565243930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16174948529) (lf 15033172012))) (node (node (node (lf 4630618117) (lf 128657893703776) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124075) (lf 1080987063388209224) (lf 128655344124075) (lf 128655344124075)) (lf 8043744303020015894674) (lf 3326235)) (node (node (lf 2214731789) (lf 963869282075574316) (lf 2214731789) (lf 2214731789)) (node (lf 4228309043) (lf 747687706351681572) (lf 4228309043) (lf 4228309043)) (lf 122060489244826) (lf 3440993)) (node (node (lf 120409073885339) (lf 1080962874132054068) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 7231790286609372577804) (lf 15235342531) (lf 15235342531)) (lf 15638257831) (lf 98965106786356)) (node (node (lf 8338730055520019054755) (lf 123152013983798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 7305793448880598712356) (lf 42336231399437) (lf 42336231399437)) (lf 2007267) (lf 128654940913716))) (node (node (node (lf 1237127) (lf 85766739165212) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 9150566957436944203852) (lf 4228259887) (lf 4228259887)) (lf 52232641470535) (lf 3522861)) (node (node (lf 14027202705) (lf 102259413696556) (lf 14027202705) (lf 14027202705)) (node (lf 1405189058061565992) (lf 5903624711100845686792) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 15101321423) (lf 3441003)) (node (node (lf 88521223397517) (lf 8265096207105371308084) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 7674566187574735667212) (lf 116561454579844) (lf 116561454579844)) (lf 15906726115) (lf 98966515908636)) (node (node (lf 56628540153895) (lf 1035930175722291258) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027648652) (lf 1044949474168406058) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8121147447) (lf 112162668904506))) (node (node (node (lf 106507) (lf 918820090991411228) (lf 106507) (lf 106507)) (node (lf 3288703017) (lf 9150639019429028773972) (lf 3288703017) (lf 3288703017)) (lf 999917328870719638) (lf 3227975)) (node (node (lf 1220629) (lf 131948912115756) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 7674584199774221926408) (lf 102816283967642) (lf 102816283967642)) (lf 123710025179345) (lf 3473785)) (node (node (lf 10805829787) (lf 918836583665713206) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964805) (lf 6493992585651732906004) (lf 48933166964805) (lf 48933166964805)) (lf 1974479) (lf 116559507521576)) (node (node (lf 2751782949) (lf 9150620990736868098106) (lf 2751782949) (lf 2751782949)) (node (lf 1695943) (lf 1044953873959813188) (lf 1695943) (lf 1695943)) (lf 1818814) (lf 15435874376))))) (node (node (node (node (node (lf 155653) (lf 117661435084876) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1008918473160097864) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 8191291226307494019142) (lf 62128917192781) (lf 62128917192781)) (lf 3416479)) (node (node (lf 42334217805837) (lf 85768618442780) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 9150639020528540401750) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 53332287348809) (lf 3457353)) (node (node (lf 99516339626117) (lf 1117004865827602476) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 7231889363602151653384) (lf 4094124061) (lf 4094124061)) (lf 123709958062240) (lf 3391869)) (node (node (lf 12819095707) (lf 116553870278710) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 7674728321559367811092) (lf 48933703852101) (lf 48933703852101)) (lf 1892559) (lf 126455112319016))) (node (node (node (lf 1597575) (lf 14362116182) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 1053959967663112264) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6107603027) (lf 3293455)) (node (node (lf 1433745) (lf 963862685005971496) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 720652914045222924) (lf 12550824099) (lf 12550824099)) (lf 136354476007636) (lf 3359067)) (node (node (lf 117657878806662) (lf 1053968763756265516) (lf 117657878806662) (lf 117657878806662)) (node (lf 1441185969645944864) (lf 7969930263337716285448) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 13134604253569890156580) (lf 15033491552)) (node (node (lf 2885984291) (lf 1035944469373550646) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 1044942876024799258) (lf 129207314784459) (lf 129207314784459)) (lf 958563) (lf 16643981356))) (node (node (node (lf 10000375941) (lf 16107044964) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 136347495727176) (lf 26941055131661) (lf 26941055131661)) (lf 12544308434414017740820) (lf 3195173)) (node (node (lf 5436088337) (lf 1116991671687872556) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 134705745264708) (lf 34638307680295) (lf 34638307680295)) (lf 53332690034775) (lf 3375461)) (node (node (lf 981886983952629915) (lf 963869282075738164) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042021443) (lf 8191020978444014092300) (lf 55531042021443) (lf 55531042021443)) (lf 15503777959) (lf 112159246352456)) (node (node (lf 55528894341157) (lf 128649974808630) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 7674638259462424887334) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 13690830902))) (node (node (node (lf 9740205138888510980100) (lf 85768618213404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 9150666036628746534988) (lf 11879702695) (lf 11879702695)) (lf 119311441748167) (lf 3359035)) (node (node (lf 1812127763) (lf 1053944574500093996) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 7231799291609604079624) (lf 32439015923739) (lf 32439015923739)) (lf 14967070879) (lf 3441009)) (node (node (lf 86321998758028) (lf 8634040095779488186420) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 1044949472155140108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772442795) (lf 10469802012)) (node (node (lf 88859811120682653817520134) (lf 8043699252721969889338) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1044943977012838448) (lf 5302214727) (lf 5302214727)) (lf 1693419988264583256) (lf 12483067962)))) (node (node (node (node (lf 286731) (lf 131955086458956) (lf 286731) (lf 286731)) (node (lf 97318121824421) (lf 1117004865827602504) (lf 97318121824421) (lf 97318121824421)) (lf 123709085573325) (lf 3178761)) (node (node (lf 112710479093893) (lf 1116978477548503068) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026295952) (lf 9150621008329054142554) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 66526963769429) (lf 3342667)) (node (node (lf 810733704834072708) (lf 1035944469373550636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 7305703361494888349704) (lf 4094074925) (lf 4094074925)) (lf 1859683) (lf 3506557)) (node (node (lf 14966841503) (lf 6711476278) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039095364) (lf 7674593214670058078230) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 24696987728) (lf 12080021548))) (node (node (node (lf 873787397950718084) (lf 14630551642) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90067113590792198824411146) (lf 1035947767908483144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295916739) (lf 3277079)) (node (node (lf 1695879) (lf 1053934678895558696) (lf 1695879) (lf 1695879)) (node (lf 4094074931) (lf 738672810515529750) (lf 4094074931) (lf 4094074931)) (lf 12765696389844703002698) (lf 3211615)) (node (node (lf 85231410240267290920763402) (lf 954862082686631988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (lf 65427854647335) (lf 16644104312)) (node (node (lf 12013838499) (lf 1035945568885194806) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576194228418) (lf 7674737335355692335136) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 974931) (lf 112162266251316))) (node (node (node (lf 13221666949) (lf 131957099724906) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1080992560946430024) (lf 26941055082509) (lf 26941055082509)) (lf 1098997070630109380) (lf 3260711)) (node (node (lf 11879456909) (lf 116553870131244) (lf 11879456909) (lf 11879456909)) (node (lf 3691421737) (lf 127557845344344) (lf 3691421737) (lf 3691421737)) (lf 12913153249393488019486) (lf 3506533)) (node (node (lf 18143888236565) (lf 1035926877187407924) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 7231817308207136849932) (lf 55531042086981) (lf 55531042086981)) (lf 136355549880550) (lf 112159246549068)) (node (node (lf 810740302977712260) (lf 1117021358502264886) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130306155323589) (lf 7674737338654227218470) (lf 130306155323589) (lf 130306155323589)) (lf 958549) (lf 15033172022))) (node (node (node (lf 92918464454789) (lf 810733699665920028) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819226795) (lf 981901273710936148) (lf 12819226795) (lf 12819226795)) (lf 119311441649815) (lf 3375425)) (node (node (lf 14161191059) (lf 116553870278700) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276715) (lf 7231844327605877866504) (lf 105015911276715) (lf 105015911276715)) (lf 1843297) (lf 3359091)) (node (node (lf 6375612447) (lf 8634058110177997701172) (lf 6375612447) (lf 6375612447)) (node (lf 127008023109831) (lf 7674539170375017906196) (lf 127008023109831) (lf 127008023109831)) (lf 16175177963) (lf 136349911810076)) (node (node (lf 783718705347707014) (lf 9150539925943575281722) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027448519) (lf 7969885260326791331908) (lf 14027448519) (lf 14027448519)) (lf 1007707) (lf 136351925076026)))) (node (node (node (node (lf 548899) (lf 123159530176596) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 1035944469373550664) (lf 128104447402121) (lf 128104447402121)) (lf 132505178579089) (lf 3326217)) (node (node (lf 647185) (lf 9150548916650155622428) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 9150639026026098540640) (lf 3691421747) (lf 3691421747)) (lf 136903762043093) (lf 3244369)) (node (node (lf 954862087519248516) (lf 1117010363385823276) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732412989545260630046) (lf 7674728314962298044424) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772475619) (lf 11275395112)) (node (node (lf 10625756950164884652048) (lf 136347495497782) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 7674737329858134196246) (lf 58829979623499) (lf 58829979623499)) (lf 16175177937) (lf 14227767340))) (node (node (node (lf 4630585349) (lf 136354072559706) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022243) (lf 123152013983816) (lf 129205167022243) (lf 129205167022243)) (lf 14430134419) (lf 3244315)) (node (node (lf 927837191354318982) (lf 98959670804524) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 134152566751380) (lf 936836691275677728) (lf 134152566751380) (lf 134152566751380)) (lf 122610245001371) (lf 3342687)) (node (node (lf 120407194837147) (lf 98962757828660) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 6272559594774731063308) (lf 15235326147) (lf 15235326147)) (lf 128108608643271) (lf 136348502523948)) (node (node (lf 15235080355) (lf 1053962166686400566) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 7231916400593078714404) (lf 1679437) (lf 1679437)) (lf 811091) (lf 123157382692916))) (node (node (node (lf 319495) (lf 810733698323677212) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 954875277900152908) (lf 1433647) (lf 1433647)) (lf 1098997070629994644) (lf 3195179)) (node (node (lf 14026940553) (lf 126450682740780) (lf 14026940553) (lf 14026940553)) (node (lf 434217) (lf 5903588682303826657288) (lf 434217) (lf 434217)) (lf 15101321435) (lf 3457383)) (node (node (lf 10478020867438799962132) (lf 8043699249423435006004) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 116561924366530) (lf 7010483400919983849484) (lf 116561924366530) (lf 116561924366530)) (lf 1630370142498865226) (lf 1117024658043895920)) (node (node (lf 98967120789636) (lf 981886979388538938) (lf 98967120789636) (lf 98967120789636)) (node (lf 936861435992506508) (lf 1044942877098541098) (lf 936861435992506508) (lf 936861435992506508)) (lf 2007221) (lf 16107044918))) (node (node (node (lf 92368171745412) (lf 837755297430192156) (lf 92368171745412) (lf 92368171745412)) (node (lf 1564847) (lf 9150593983432754987092) (lf 1564847) (lf 1564847)) (lf 999917878962176150) (lf 3547567)) (node (node (lf 12013756563) (lf 6711476268) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454634) (lf 6493992579054663139336) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457315920) (lf 3408249)) (node (node (lf 4228112407) (lf 9150620987438333214772) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575865442438) (lf 7305631310497920057364) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974507) (lf 102265856147496)) (node (node (lf 1035923583015338118) (lf 9150566947541339553850) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 7969930296323065118788) (lf 14966972619) (lf 14966972619)) (lf 2007277) (lf 14630469704)))) (node (node (node (node (lf 1335429) (lf 131955623329876) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 981902372551442504) (lf 128104984289417) (lf 128104984289417)) (lf 1080987069898670224) (lf 3162383)) (node (node (lf 647215) (lf 810740296735686696) (lf 647215) (lf 647215)) (node (lf 3959840787) (lf 9150639029324633423974) (lf 3959840787) (lf 3959840787)) (lf 123159866687700) (lf 3473749)) (node (node (lf 10256777044239291965446) (lf 1117012562409111596) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 516145) (lf 7674737322161552801800) (lf 516145) (lf 516145)) (lf 15772442787) (lf 13691314252)) (node (node (lf 123156108132508) (lf 1117004865827602486) (lf 123156108132508) (lf 123156108132508)) (node (lf 113813212455107) (lf 7231844337501482516506) (lf 113813212455107) (lf 113813212455107)) (lf 132507057856721) (lf 819244))) (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (node (lf 128655344099490) (lf 1117015860944044104) (lf 128655344099490) (lf 128655344099490)) (lf 48933972369477) (lf 3391773)) (node (node (lf 2214731785) (lf 981883680853491756) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 891802894427799588) (lf 4228309031) (lf 4228309031)) (lf 122060489179290) (lf 3473761)) (node (node (lf 120409073901723) (lf 1116991671687888948) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 7305577262904345001996) (lf 14161633475) (lf 14161633475)) (lf 128108608413863) (lf 954862086109429812)) (node (node (lf 1351717) (lf 1035951066443415606) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 7674728330355460833316) (lf 44535388872717) (lf 44535388872717)) (lf 2007251) (lf 131953475846196))) (node (node (node (lf 1368199) (lf 918820090991181852) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1008918473428697164) (lf 3154468903) (lf 3154468903)) (lf 65427317907527) (lf 3309873)) (node (node (lf 7674638256168252833928) (lf 918836583665713196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 7231790284410349322248) (lf 1531963) (lf 1531963)) (lf 15101321375) (lf 3457387)) (node (node (lf 86322065875085) (lf 8634031088580233429044) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366468) (lf 7305676342096147333132) (lf 116561924366468) (lf 116561924366468)) (lf 15906726091) (lf 10469425180)) (node (node (lf 30239724199971) (lf 1053944574500208698) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 7305793455477668479024) (lf 1695823) (lf 1695823)) (lf 7986798679) (lf 116560715481146))) (node (node (node (lf 221195) (lf 954848888547246108) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 9150666041026793046100) (lf 62125695672361) (lf 62125695672361)) (lf 1777753) (lf 3260743)) (node (node (lf 46732801187861) (lf 136347495497772) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025179297) (lf 3506553)) (node (node (lf 10805829783) (lf 954865381221548086) (lf 10805829783) (lf 10805829783)) (node (lf 40136939708425) (lf 7231862348601457147924) (lf 40136939708425) (lf 40136939708425)) (lf 1974447) (lf 117659019165736)) (node (node (lf 22542605918217) (lf 9150639005135377612858) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827023) (lf 1044957172494745668) (lf 1827023) (lf 1827023)) (lf 3187075) (lf 15704342600))))) (node (node (node (node (node (lf 286725) (lf 123158993305676) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 112156897542216) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 1044949476047454278) (lf 62128917192777) (lf 62128917192777)) (lf 3482023)) (node (node (lf 80999653353768227677749252) (lf 1035913683047874588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030800529) (lf 8634085152666482901082) (lf 132503030800529) (lf 132503030800529)) (lf 66526963769431) (lf 3490121)) (node (node (lf 117108525670533) (lf 963886874261880876) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 7453250292487068925960) (lf 499765) (lf 499765)) (lf 123709957996704) (lf 3416479)) (node (node (lf 14966579355) (lf 117653516124214) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7674737328758622568468) (lf 44535120437257) (lf 44535120437257)) (lf 1892527) (lf 128654135607336))) (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 1117010363385823304) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6107619411) (lf 3326223)) (node (node (lf 1695889) (lf 981877083783888936) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 720652914447876108) (lf 12550824083) (lf 12550824083)) (lf 1794139) (lf 3440987)) (node (node (lf 117658348609670) (lf 1117021358502264876) (lf 117658348609670) (lf 117658348609670)) (node (lf 1597507) (lf 8191291192222633558024) (lf 1597507) (lf 1597507)) (lf 1603345245796859940) (lf 1106020)) (node (node (lf 2886000675) (lf 1053958868151468086) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 7305658338692754096160) (lf 120410416439491) (lf 120410416439491)) (lf 958547) (lf 12080037940))) (node (node (node (lf 11074117765) (lf 16643981412) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 1053968763756265544) (lf 33538124898341) (lf 33538124898341)) (lf 12544308436063486509076) (lf 3162407)) (node (node (lf 5436219409) (lf 102258474139692) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 936857582399258694) (lf 34638307581975) (lf 34638307581975)) (lf 53332690001951) (lf 3391845)) (node (node (lf 981886983818403986) (lf 981883680853655604) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412161093) (lf 1044916486805815308) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803303) (lf 9060515912)) (node (node (lf 88253503491431971867082756) (lf 136347495727158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 7674701309857208188966) (lf 114912724082885) (lf 114912724082885)) (lf 134155586912434) (lf 14227767350))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047645212) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 8265105231896812109908) (lf 12819243183) (lf 12819243183)) (lf 119311441748119) (lf 3522875)) (node (node (lf 10134659219) (lf 1080966172666970156) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 7305586267904576503816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967038159) (lf 3457393)) (node (node (lf 87971467526284) (lf 8855401024664405458996) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217821735768226848774) (lf 7010456383720266088468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15772246187) (lf 126454307012636)) (node (node (lf 88859811120685952419553286) (lf 9150503897146556252218) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1044949474571059248) (lf 6375989323) (lf 6375989323)) (lf 16712106216) (lf 126456320278586)))) (node (node (node (node (lf 548875) (lf 136353133035596) (lf 548875) (lf 548875)) (node (lf 128104447402149) (lf 981901273039798344) (lf 128104447402149) (lf 128104447402149)) (lf 132506252353743) (lf 3227913)) (node (node (lf 85771571798148) (lf 8265096193911231774748) (lf 85771571798148) (lf 85771571798148)) (node (lf 131953275027600) (lf 9150639022727563657306) (lf 131953275027600) (lf 131953275027600)) (lf 66526426865737) (lf 3391821)) (node (node (lf 954848892909928580) (lf 1117009263874179116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 7674638242969750470664) (lf 4094009373) (lf 4094009373)) (lf 6913040483) (lf 3539325)) (node (node (lf 1318945) (lf 126450682888246) (lf 1318945) (lf 1318945)) (node (lf 12101460469257547055112) (lf 7674701301061115166742) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 24696987696) (lf 442412))) (node (node (node (lf 1089541) (lf 126458467762266) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1053962166686400584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916691) (lf 3293463)) (node (node (lf 1433759) (lf 1080956277062434856) (lf 1433759) (lf 1433759)) (node (lf 93091568025196665124454420) (lf 891795197846405142) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12765696389844703002650) (lf 3244383)) (node (node (lf 85232590831888008332066826) (lf 963869282075590708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (lf 1612353544697692230) (lf 98965106622508)) (node (node (lf 15235063971) (lf 1117010363385823286) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398221003) (lf 1044953871543894048) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1007715) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 136355146301546) (lf 13221798021) (lf 13221798021)) (node (lf 11068316686594672508964) (lf 1117021358502264904) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1098997070630109332) (lf 3309863)) (node (node (lf 14026940557) (lf 119852807667756) (lf 14026940557) (lf 14026940557)) (node (lf 8120623157) (lf 134705745477726) (lf 8120623157) (lf 8120623157)) (lf 12913148743045081579550) (lf 3539301)) (node (node (lf 18143888236557) (lf 1053941275965325364) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 7305604284502109274124) (lf 55531042021381) (lf 55531042021381)) (lf 131957033582760) (lf 1117004866834595916)) (node (node (lf 98967322140834) (lf 918836583665827898) (lf 98967322140834) (lf 98967322140834)) (node (lf 130306155323533) (lf 8191291208715307974694) (lf 130306155323533) (lf 130306155323533)) (lf 958517) (lf 819254))) (node (node (node (lf 756683911430455428) (lf 85768618295324) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433771) (lf 8634058127770183745620) (lf 1433771) (lf 1433771)) (lf 122609976631495) (lf 3408193)) (node (node (lf 10403111059) (lf 117653516124204) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 7305631303900850290696) (lf 105015911276699) (lf 105015911276699)) (lf 53332690018385) (lf 3424627)) (node (node (lf 2080595991) (lf 9150566944242804670516) (lf 2080595991) (lf 2080595991)) (node (lf 963883583311200390) (lf 6493974571253223391252) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906726093) (lf 11274649640)) (node (node (lf 8486285992611741450374) (lf 981886980059775034) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 8191246189211708604484) (lf 14966989007) (lf 14966989007)) (lf 1007675) (lf 13690830920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227898452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 1053958868151468104) (lf 97318121808009) (lf 97318121808009)) (lf 132506252353681) (lf 3178765)) (node (node (lf 385035) (lf 9150593952646429409308) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 9150666047623862812768) (lf 3959857203) (lf 3959857203)) (lf 136904298930391) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 1008926169741606956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325103) (lf 7969876220142187741192) (lf 12819325103) (lf 12819325103)) (lf 15504007363) (lf 12080701492)) (node (node (lf 123705863954589) (lf 954875276826345526) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291179273090748661770) (lf 8191291199919214952470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175145169) (lf 14362001452))) (node (node (node (lf 1409392645) (lf 15033204832) (lf 1409392645) (lf 1409392645)) (node (lf 102266259726498) (lf 1035951066443415624) (lf 102266259726498) (lf 102266259726498)) (lf 14698569923) (lf 3277083)) (node (node (lf 1187857) (lf 98960878764076) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 972865488697360416) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 120410684874907) (lf 3375457)) (node (node (lf 102814874558611) (lf 1035926877187260468) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (lf 128108608643239) (lf 98965106638900)) (node (node (lf 12013887651) (lf 1080983764853276726) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 7305703376888051138596) (lf 44535388921925) (lf 44535388921925)) (lf 811059) (lf 12080414772))) (node (node (node (lf 581639) (lf 85765531205660) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (lf 1761367) (lf 3309867)) (node (node (lf 11879587985) (lf 128649974431788) (lf 11879587985) (lf 11879587985)) (node (lf 991285) (lf 6272523563778688778248) (lf 991285) (lf 991285)) (lf 123710025195679) (lf 3359083)) (node (node (lf 10478020867438799912972) (lf 9150503893848021368884) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 954875284410613892) (lf 7231844329804901122060) (lf 954875284410613892) (lf 954875284410613892)) (lf 1630370142498865194) (lf 92369446043676)) (node (node (lf 98967322140804) (lf 1008908577555415098) (lf 98967322140804) (lf 98967322140804)) (node (lf 1062963875027697804) (lf 7453376411968333201450) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8121147495) (lf 16643981366))) (node (node (node (lf 92368641532038) (lf 837755299309240348) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288719401) (lf 1080980466318475348) (lf 3288719401) (lf 3288719401)) (lf 972895731106496662) (lf 3162439)) (node (node (lf 14161240211) (lf 126450682888236) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 7231862342004387381256) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401457315872) (lf 3424633)) (node (node (lf 6375596055) (lf 8855491096656953032756) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 7674566191972782178324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175161519) (lf 11274879016)) (node (node (lf 1384489) (lf 1008908577824047162) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 8191291225207982391364) (lf 1695947) (lf 1695947)) (lf 1999084) (lf 15033172040)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 1008923970718318664) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080987069898653840) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 981877083783741480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 666609718516678668) (lf 12550840499) (lf 12550840499)) (lf 1117015867454570708) (lf 3490133)) (node (node (lf 84023517546408279781031942) (lf 126450683117612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516129) (lf 7969885227341442498568) (lf 516129) (lf 516129)) (lf 1053968771877191842) (lf 14228185172)) (node (node (lf 123156108132496) (lf 963886874261880886) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410416455883) (lf 7305631313796454940698) (lf 120410416455883) (lf 120410416455883)) (lf 132507057660081) (lf 15435874348))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 126450683117640) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734814781461) (lf 3440925)) (node (node (lf 3288473609) (lf 98962757812268) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 909817292937314340) (lf 4228309015) (lf 4228309015)) (lf 120410617757850) (lf 3490145)) (node (node (lf 120409073868947) (lf 837768491569725492) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 15504007367) (lf 1116991672695062580)) (node (node (lf 29140078370853) (lf 1053965465221333046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 7674737337554715590692) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007219) (lf 136351522422836))) (node (node (node (lf 1630343) (lf 954848888547016732) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 9150593979034708475980) (lf 4228243499) (lf 4228243499)) (lf 52232641372183) (lf 3391797)) (node (node (lf 1204243) (lf 954865381221548076) (lf 1204243) (lf 1204243)) (node (lf 33539064487963) (lf 7305577260705321746440) (lf 33539064487963) (lf 33539064487963)) (lf 14967070935) (lf 3539307)) (node (node (lf 720662262378037388) (lf 8855392017465150701620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 7453250294686092181516) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 10469572636)) (node (node (lf 56628540203047) (lf 1080966172667084858) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 7674728336952530599984) (lf 5436465227) (lf 5436465227)) (lf 7986798647) (lf 117660227125306))) (node (node (node (lf 352267) (lf 963856087936204828) (lf 352267) (lf 352267)) (node (lf 7583703085) (lf 8634058128869695373398) (lf 7583703085) (lf 7583703085)) (lf 53332287348821) (lf 3293511)) (node (node (lf 99516339626131) (lf 954875276826345516) (lf 99516339626131) (lf 99516339626131)) (node (lf 499771) (lf 7231871349203642138632) (lf 499771) (lf 499771)) (lf 123710025113761) (lf 3187075)) (node (node (lf 12819112095) (lf 1008908577555300406) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852103) (lf 6494019607249497178132) (lf 48933703852103) (lf 48933703852103)) (lf 1925351) (lf 119858042454056)) (node (node (lf 3288670247) (lf 954875276826345544) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 7674755370644922777670) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 16107044936))))) (node (node (node (node (node (lf 548869) (lf 13691027532) (lf 548869) (lf 548869)) (node (lf 2751766537) (lf 1035940071326974024) (lf 2751766537) (lf 2751766537)) (node (lf 101553310987325458780586000) (lf 1044953874094030918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3514795)) (node (node (lf 81000833945388945089052676) (lf 1053928081825792028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457376912) (lf 8855446081551400173658) (lf 97318457376912) (lf 97318457376912)) (lf 66526426882121) (lf 3162443)) (node (node (lf 117110136348821) (lf 981901273039798316) (lf 117110136348821) (lf 117110136348821)) (node (lf 499757) (lf 7674611221371986198536) (lf 499757) (lf 499757)) (lf 1013431976446263456) (lf 3441021)) (node (node (lf 12819095703) (lf 119852807815222) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 7674755343157132083220) (lf 48933166948361) (lf 48933166948361)) (lf 1080992568866095278) (lf 131952670539816))) (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1008926169741606984) (lf 1400875) (lf 1400875)) (lf 14430150867) (lf 3162391)) (node (node (lf 1302663) (lf 1008898681950765096) (lf 1302663) (lf 1302663)) (node (lf 837768498751226002) (lf 738667312957390860) (lf 837768498751226002) (lf 837768498751226002)) (lf 52232909840411) (lf 3473755)) (node (node (lf 1269787) (lf 98960878780468) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1044949471886704648) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 15436144742)) (node (node (lf 11208532131) (lf 1117009263874179126) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 7305793446681575456800) (lf 129207314768067) (lf 129207314768067)) (lf 1007735) (lf 102266661453876))) (node (node (node (lf 13221601413) (lf 131956831289446) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1080990361923141704) (lf 24741897609229) (lf 24741897609229)) (lf 119311307530389) (lf 3211559)) (node (node (lf 9731940489) (lf 4832280620) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161703) (lf 972886379418288198) (lf 65425170161703) (lf 65425170161703)) (lf 105784551419033653416149022) (lf 3424613)) (node (node (lf 981886983952621714) (lf 1008905279020531764) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55530505183301) (lf 6272586616372495335436) (lf 55530505183301) (lf 55530505183301)) (lf 136904835915945) (lf 136348502523976)) (node (node (lf 99517145063587) (lf 1080990361923141686) (lf 99517145063587) (lf 99517145063587)) (node (lf 130306155323595) (lf 7305793449980110340134) (lf 130306155323595) (lf 130306155323595)) (lf 991349) (lf 14362001462))) (node (node (node (lf 9740205152082650513412) (lf 1053928081825562652) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450159) (lf 8634040113371674230868) (lf 1450159) (lf 1450159)) (lf 122610110881991) (lf 3277119)) (node (node (lf 10403094675) (lf 1116994970222805036) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 7674521149379438624776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967038111) (lf 3482023)) (node (node (lf 1302559) (lf 9150548929844295155764) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 7231817312605183361044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207851638955) (lf 128653330300956)) (node (node (lf 88859811120685952352403462) (lf 8043735281518988918842) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1044942878440718398) (lf 6375989319) (lf 6375989319)) (lf 16712106200) (lf 128655343566906)))) (node (node (node (node (lf 286739) (lf 117661971955796) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 1008922871206674504) (lf 97318121824393) (lf 97318121824393)) (lf 132506252353741) (lf 3260681)) (node (node (lf 112159850864772) (lf 954848889621086236) (lf 112159850864772) (lf 112159850864772)) (node (lf 131953274978448) (lf 1080987063388242016) (lf 131953274978448) (lf 131953274978448)) (lf 66526963769417) (lf 3490125)) (node (node (lf 954862087519248530) (lf 981902372551442476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 8191147077034557440008) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 3383707)) (node (node (lf 2214846493) (lf 128649974579254) (lf 2214846493) (lf 2214846493)) (node (lf 12101460473106039078920) (lf 7305793441184017317910) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 202317723467824) (lf 12482723884))) (node (node (node (lf 872488965) (lf 128657491050586) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1080983764853276744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14698602707) (lf 3326231)) (node (node (lf 1695903) (lf 7822338313941447966760) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 134705744920602) (lf 99517816152213) (lf 99517816152213)) (lf 12765696388194831515674) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 981883680853508148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (lf 1612353544697692198) (lf 9060139052)) (node (node (lf 11476983971) (lf 1008926169741606966) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173263995074) (lf 6494001601647080685604) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1007699) (lf 117659824472116))) (node (node (node (lf 73735) (lf 136355548954736) (lf 73735) (lf 73735)) (node (lf 11068316684945203691532) (lf 1117024657037197384) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9002984002601856041108) (lf 3326247)) (node (node (lf 10805715081) (lf 123151745204268) (lf 10805715081) (lf 10805715081)) (node (lf 450601) (lf 5460866824533992112136) (lf 450601) (lf 450601)) (lf 123710025195735) (lf 3359079)) (node (node (lf 15944730714125) (lf 1080962874132201524) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 7674539165976971395084) (lf 117111747289283) (lf 117111747289283)) (lf 1925227) (lf 1117009264881107028)) (node (node (lf 92370051022980) (lf 954865381221662778) (lf 92370051022980) (lf 92370051022980)) (node (lf 130305886822541) (lf 7674728333653995716650) (lf 130305886822541) (lf 130305886822541)) (lf 2040053) (lf 15435874358))) (node (node (node (lf 79174032212100) (lf 1053928081825644572) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 9150566961834990714964) (lf 12819226791) (lf 12819226791)) (lf 122609976533143) (lf 3473729)) (node (node (lf 12013723795) (lf 119852807815212) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 7674566185375712411656) (lf 105015911211163) (lf 105015911211163)) (lf 53332689952801) (lf 3506547)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 7010483405318030360596) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177933) (lf 98967321215016)) (node (node (lf 1035920284480454790) (lf 8634058113476532584506) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712335) (lf 1044943978355015748) (lf 1712335) (lf 1712335)) (lf 1007677) (lf 14227767368)))) (node (node (node (node (lf 1106053) (lf 126458065109076) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 1080980466318344264) (lf 128104984289445) (lf 128104984289445)) (lf 1080987069898670284) (lf 3195149)) (node (node (lf 385055) (lf 1116978477548732444) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 1117021358502264932) (lf 3959873587) (lf 3959873587)) (lf 136904298930389) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 119853479051308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325087) (lf 8191237149027105013768) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 1105974)) (node (node (lf 123705863938193) (lf 981896874993221686) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385855918090) (lf 6493974574551758274586) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175145137) (lf 14630469676))) (node (node (node (lf 2483134469) (lf 126458870415456) (lf 2483134469) (lf 2483134469)) (node (lf 128654538793122) (lf 1053965465221333064) (lf 128654538793122) (lf 128654538793122)) (lf 14698569875) (lf 3293467)) (node (node (lf 1140957193) (lf 954862082686615596) (lf 1140957193) (lf 1140957193)) (node (lf 134152566636692) (lf 127554087198752) (lf 134152566636692) (lf 134152566636692)) (lf 122060489244874) (lf 3408225)) (node (node (lf 120407060603027) (lf 1053941275965177908) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (lf 15638257863) (lf 98960878764039)) (node (node (lf 15235113123) (lf 1117012562409111606) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 7674638258362913259556) (lf 44535388921869) (lf 44535388921869)) (lf 111830139851395718072385586) (lf 126455917625396))) (node (node (node (lf 1122439) (lf 837755296490553372) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8043744298613848326220) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 3457325)) (node (node (lf 14027071633) (lf 136347495350316) (lf 14027071633) (lf 14027071633)) (node (lf 991273) (lf 5682263782215928414216) (lf 991273) (lf 991273)) (lf 15101321431) (lf 3391851)) (node (node (lf 88521223397525) (lf 8043735278220454035508) (lf 88521223397525) (lf 88521223397525)) (node (lf 112163408068740) (lf 7305631306099873546252) (lf 112163408068740) (lf 112163408068740)) (lf 13355992207350703931434) (lf 10469343260)) (node (node (lf 56628003282983) (lf 102261292859450) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062962225558880396) (lf 7674737340853250474026) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147479) (lf 12482838586))) (node (node (node (lf 92368641532036) (lf 9150422815860589019164) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583703087) (lf 1117009263874310228) (lf 7583703087) (lf 7583703087)) (lf 999917878962077846) (lf 3211591)) (node (node (lf 7748434236364146507923) (lf 128649974579244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155389082) (lf 7305649318299359805448) (lf 104466155389082) (lf 104466155389082)) (lf 1585320401054597152) (lf 3449251)) (node (node (lf 6375858207) (lf 9150639001836842729524) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 6272631656766815633428) (lf 44535120453701) (lf 44535120453701)) (lf 1974503) (lf 112161460944936)) (node (node (lf 26940786663461) (lf 1116994970223149114) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 1044949475913236548) (lf 14966972615) (lf 14966972615)) (lf 1827007) (lf 819272)))) (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 117654455763016) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1728595) (lf 3244303)) (node (node (lf 1187975) (lf 918826688061177896) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 1103463281961631756) (lf 12148170915) (lf 12148170915)) (lf 136354006221012) (lf 3539285)) (node (node (lf 86871553228934) (lf 131948912345132) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228259873) (lf 8191246156226359771144) (lf 4228259873) (lf 4228259873)) (lf 1603345245797105732) (lf 14362402902)) (node (node (lf 123156108116112) (lf 981901273039798326) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410282221763) (lf 7674566195271317061658) (lf 120410282221763) (lf 120410282221763)) (lf 132506789224625) (lf 15704342572))) (node (node (node (lf 11074084997) (lf 15435874404) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 128649974808648) (lf 26941055131685) (lf 26941055131685)) (lf 12544308436063486623812) (lf 3522845)) (node (node (lf 5435957257) (lf 1053941275965161516) (lf 5435957257) (lf 5435957257)) (node (lf 7986470967) (lf 936838890701586468) (lf 7986470967) (lf 7986470967)) (lf 999919527894007962) (lf 3514795)) (node (node (lf 837756402579759250) (lf 918833285130944564) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8338874188302428700867) (lf 7674512144379207122956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007335) (lf 136348502523958)) (node (node (lf 55528357437477) (lf 1117015860944044086) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 7231916401692590342182) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 12482723894))) (node (node (node (lf 1122313) (lf 963856087935975452) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1117004865827799116) (lf 4228243495) (lf 4228243495)) (lf 103367511432038939215151174) (lf 3424565)) (node (node (lf 1543675923) (lf 1008908577555300396) (lf 1543675923) (lf 1543675923)) (node (lf 33539064422427) (lf 7674512142180183867400) (lf 33539064422427) (lf 33539064422427)) (lf 122610245099679) (lf 3285391)) (node (node (lf 87971467575444) (lf 9150539922645040398388) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630687899719) (lf 7674611223571009454092) (lf 56630687899719) (lf 56630687899719)) (lf 130307900137643) (lf 117658213859356)) (node (node (lf 88858040197222780681601030) (lf 1116994970222919738) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1044942877501194288) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 119859250413626))) (node (node (node (lf 614411) (lf 981870486714122268) (lf 614411) (lf 614411)) (node (lf 3288670225) (lf 9150566962934502342742) (lf 3288670225) (lf 3288670225)) (lf 48934106603593) (lf 3342663)) (node (node (lf 117108525670547) (lf 981896874993221676) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124085) (lf 7305658325498614562824) (lf 4094124085) (lf 4094124085)) (lf 123709622460577) (lf 3219847)) (node (node (lf 14966595743) (lf 102261292744758) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453641) (lf 7305676346494193844244) (lf 44535120453641) (lf 44535120453641)) (lf 1925327) (lf 123156577386536)) (node (node (lf 26940786663433) (lf 963882476215304264) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 8191264204709729747014) (lf 53331750395977) (lf 53331750395977)) (lf 3227907) (lf 16643981384))))))
set_option maxRecDepth 524288 in
private def p22746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc37646818dee1a0235fc6f70d8d1a36382868c8c771c1431d40158de20052343c6fd196519ce37e86868ce319cc33846658ce6199232cc6730cb118fe339863e8d7b1afc35e46a98d7e1aa234ec6bf0d391a3e35f868e8d0b1afc34246d58dce1b6a369c6e70da51a0e37386828d931b9c36445ff8e1e17fa367c70f0da91ace38786ce8cd319a435946af8dbe1aba321c6ff0c8517c638685f08ddf1c2c2f846eb8e1217c22dbc6ef0b6d17fe37585b6802b17fc00a4c8d80a63232652c0e300a23292663c3eb198d321602d8c84999717ac6654c2d80ba30b215ac5d30569307602d8c1c83d7016c0f541f380b607ca0f7c05b03dd07b602d81ec83e3016c0f8444d8ba211321b7c05d06dd047e02c811e824b0164092407580ae01d2091c0590245048602c812088a71744229444f8ba2113a225c5d1089511462e884508567174c15942b78ba60ada2f2c5cf0bc90dc602e837086e701741b9436d80ba0db2626c5d31899312619a8c48986f034c61b4cfd8082067a609c05b182533ee1398cc099f305ec64dc059193533de28c802a99eb15b42fa46578dce195a679c05902f6047a08ac16f00a60b1408a4cf18052074a677c4fb03350dd602e8374993b07fc64e464d85821932345c6690d1530e6013801906b1194e01f8c388c43194c11744a98952309a04ec621013933b62108c2699d70364674c3ed016501c610d807080ef010410d807699cf19d430546778c6219da663c05b198d01a60278068991b096c6464ce581b23392344c6ff0d11339613080b28c370804027809d0c361bf43058065000a0752671c04f19c532be04e8caf022d338e031800706c1338602d8263016533760b7807b19b9337e162864c99bb038c1628cbc99af335c1d84cd987ba013c1958cd899b7013c66cc37f06c5187e30f809c99af008c059461f8c3e183403246258c4a027266ac04f022d334e306869299a30b8c6134cb38c36027222dc45b08b3116461341d583aa078264ec0bd0c99326602781fb00620182644cc8900d11ac605d81ff04ae19360278c9d0d6219340ef800f000a326264ec04f0c2218b465946678dbe199a2cfc59f051517f600a809d193a17f232ac6b10ca9333e058841a999b01640c48469024119fe334867e8c3b187404e4c9f85c2027464f812a822b038c08a422b85c208aa665c425098612b237ac05b0de9332603e822a998f14ec1b94cc58f72206407d8766990b098c0f546078c0e1a7237ac26319091a5e37b86f48c47188c04e466b8e0a1a5a331c66b0cc5330e01d80c700dd1826304866299830fbc0594cbf807a01ca300c0c70c01194e04e8c9d0ca5194637e865098a300fc62846498de21922306c6f10c1932f6028809d195e047265cc70f0cc5185e37f8616984f16dc2f88c270dd5324e2db8c930d8532ae0d685208e0f1c1c2f8467d8dfe194a322c0531971180601d808c8bf7191432685fb0c02182c33e8caa9977187c04e4cab9956019233cc6f10cf132e60d281e0996f0cac22e8366996b00f40cf4cad80a232b2659c0610006045261bc03f186d32c61f480b2995b32b404e46298de218a2657c6290de2187a656c621189e045232dc6010cb532ae00383628cc31984313c6fd0c4d32a602880310176329e0308c89813a322430546358dbe18d264acc950c8932960b6811499471bf4322406d80ae01b2318c6ff0c6119d637e86749943027464fc631193b1bfc30e4c9b81ca047a315c62b0dbe192a64cc11500c2325e3138c958dfa182a649c70f0dd532460288114991f180432646d78e0a1b5a0eac64d013a180431141cd839a006c0ea4c8d834a077a645c0ed028d322637e861a990f016c1378c85834e07aa039c05700e51b962c686058c0a1b922f3c5d10926179a0d9c1b103661712303c6070df5320e2e885f4990302241ec4c7f8baa178a63ec12902a531ee2f185c718f3180c379465d8e0a1972304c6090e031c042f84c778e0613ca63ac5db06be117a639c4f50e071adc301c6030e0617c2638c1ab005519ae304866a98df13d42e584210d721a642204c6d8d2e1c1435b46ed8dda16da34cc6f70d3131ae2e785450bc931a634a86a38e1e1a8a350c70f0d41319e17a82f7054608da632cc610b89197e37b865e98c716442fa4c61804a009c28e4c5f8112065c0b04c5d836e316e136823698b309ac11a441d84d208da20bc417014a107262bc5cb08fe108421f4c5585ea0be40d48c5384d608da628c057043201ca61ac33518690ac62e982b0989f1b7c315453386de14cc2e24c4d853a0ac2625c5c90a4a06b62f886c70dee1c1a0d5c1ab035a1712624c05d07e20db2623c3f3076131161fd80b2988703ac21c4c418b7e11ca61fc17f09d1067e067806f80ae01ba0cdc19f0142066a61ec5cf0bcd30ee1f6841a9873015c068821500e130de02b821900e130d61f883a898670fac618c05d065a0dba617c05701a601ba616c3eb06d916ee2dd85f4985712ac614c5f10d46309e3878700847309b411c4c25835e08d2611c6f30d8b1c143624c218bd60e4c2574c1f8b8616ec08182b2983b150c6094c1b81ea050260cc42b085a00aa60bc27d0b1d30562f6829706220bf41724c13835e09a40f94c118bd6130c21284aa981f120c1ff8c0a981b09f412645e38b8e178a52ec401080a2972605c35f0715) (q (ReplayFast.packedGroup 6 0x38d6370858e9c670e8c1eb4db18d1e1b2a386c50f1b62154a36fc70d0dbd38c602380909c5f1afc3714e2d8c0616bc2204e2b8afa07ca714c4010b15389e28685c9184d38962ac85709c47165420d4c77880631da710c49b1879387e24a8c3c9c3b109c26b84729c3716cc15b80f9088538661a5851e9c2f0d2c2dbc5b71c2b1a7421f4e138bda1c0436782291c23143c2aa4e0f8de6178a706c4911b31382e28785209c13108c2204e078a1e08a41c985569c0b10a425e4e038a621712700c3fd1bff1bac6fec6050b151b9637286ea9be71bac364851e9b0f06fc6df4b999b0e1552172c5ed06020b925a9c5ed05c92d265a48df316de053c5a94b4996922e626fdc4d70a05181e3038440969f05440a58b4e9bf3108c6c6cd8d0e0d37de6d4843e9beb171c2f186f316cb1b1430185ad0a412d265b28151169137ce0a5814d166d37c613481af03d937be13181a7041607b2458c047011d22be45888af068e228222fc5a90b66117a172c22905c906d60da81b70b8937b62e281b705f137ae0d3820d03d937a66dc83b09bcf01fc1f286869bcb060c177813e9bc703540be80b29bc30fe41b94ddf82fa099418c447780b211da6eec42f1b21376e2488d6b884e35aa3a5c50f0a451d160268d228e871d143a183490e951d161a583450e8937661db83b51671357e34c86d899cf357c1b0447780ba11da29ec0d701922cfa1b2c3df06fe339c1b24339867214f41b74dd7809204426eac54303e5374e13580b281c7037c0718b2a9ba303cc0a34caf80a232ba6e7c04d0055373628a85c4845b09540d1823f0459372e0c080ed024137262338dc787ee0dca6d9c3f11b6537160c182ef04d60c626e1c2ef18b10a3e065808e85130a3c05182889b8310642824c6f88fa31ba6dfc50d0a4136f6210847d088136ee35986c29b7310bc25c411381ce04fa087c1130032043a6dbc429089536d62b585f49b670cd41b74db18a3e1afc36c4daf83760ac21adc04b06ad0d4e1a9801d06b536b637586050b1d36ae066808e9b531a743774da7885211326d2c66b0d8a147c2d9843e9b4710a42284da1853a0ad26cfc29d0565367609c8162889f109c2274d9b8dd61b542ab4d99884e11326cbc5d30be9365626084b89b270e8c25b4d91827212e26c7c6a51b1b1a642204d8b8c7e17c26c4c10508a1361e36787009b0b10a425b4d838af615e40598d7d1b0310542824d7f8af602ca6bec197032a02ca6bdc18d0a0935e608382b49aef09cc2c34d75853a0bca6b9c1a9046d35c603f807d1ad935be08382b69adb143c2ab4d6b820e11326b4c3f50b0d359e21184ae86270b841894d65875a0ec419783d89ac70d8c673cce700c93586019837b06c6357e67380629abb099c2cc8d5b87de161a679c0ed19e5356621784b69aaf0604076813e983712c460d4d55842e167a6a9c2bd192101de06880769aa305cc1628c909a13039c0bc8157027d07360e681cf053e0aca67bc13f028603d425b4cb380963422604c04719652ffe28d8cf697fb2ffc1f083e717f92ffe60483df17fd353e29e85c49a9b14742e24d4b88de04826a4c4d70a01351e19c83370b89351633f8360993f01f412e8c9e8c4301f412e82e10c41132e35784ca9a8708046464d41884e112a69fc59905190a1e14682870b2e088264ac1a1193232540ef4d3d87f20dba69dc059030e02ca69cc4d70bf134de0c4811e9a6b15b42b44d3385823242698c2670b2e0a2a697c267016534b615d8c8c9a570cb429b836e89fb13f40ce459d8b3a17d2694c2e102de04aa622c18b1889349e086811301d20ac2692c0d100dd33ee19383608c8315bc2fa4617830e016467d41938326021c30b86409a470cc41ac4d21803201ba304c0cd01190b9630482e49a3f0cb41b64d1d8032047a622c2731889334e66984069a370fdc1b64d19858232922cdc59b0be9345e196846706d9344634386250c1619fc6884d15871201a2689c1ab039d3446032800706c1343e2e785f49a1b117408e4d0b81fa071c0154d0988920d62683c1ab03a5341630680649a070fe46184d0181620c6267fc3cd011d33c60c38c9a99bb19c42f84cdb87f202ca66ac273016532de16d83188e1318340344085810a1c2430c433186660cc42e24cb3879e023a654c061192e3292606c04503a51c3e13983188e1b1a3c377403f807e01ba385c64919191c2630680608e0b007467841d580a60752299c05d0a651bfe01e806e8bf701542fd46fd82d232a2115c07d04551bde12f8cdc8de30f9465b407180ba01c2376c16919a91ac60b486b08dcf0f7c66d4065809e0192030c04f00c1019e027806680c7013c03145578bd2155a2aac5e90aa9154e2f48552895717ac25545238b92148a095c07b0255077e02981de845b01f4116412d80f604b2097c07b025d0d8e02a8362810b01e4042439580fe0e521b0c05506c10d9e02a836686cb01541b241e380a6078a0f3c05303cd078602981e083cb014c0f2411d80a2047208bc051022d046602881188237014408d439780fe0e5a043c079010d1b7e20183bc855b173415644458b961112221c5cb088511062e58440845f01f4117439980fe0e62172c5ed05c912be2f584ae895b17ac25642e98bda0ba2173c5ed05cd10fe2e5843e8db70c1c60645258b92149228fc5c90a3d14862e485208d8f) (ReplayFast.packedGroup 6 0x26926d8c5c91c990f061e08db10a45024602280909df30d2c2e586ef0e0e396434786bf0782091c7324e558676395277bc5490bc93bd616888b29de71afc7324e978a1617124acce9712b13b6e76d895e92570b544954ef18d3a1112777c33d0a393bb61fe85009dd70b244cd492985a224a2774c4a308e13b9e21b813d09710fa61f483aa9dcb12042468a229b5336a42224ee386962e32770c33507e20eaa76fc19114e13b762f486028b7704e42dd4edb8592269a76cc2c9136d3b5e0bc817d05ed3b562f4850f195539362f4850f1c993b4e0c888349da30b444de4ecf9832112c226832f01fe00aa766c6bf0e953b2e16889b28ecf06443b34ec9860a0bf449e4d8986a23622763c6d90d7e38fa762c2d113153b0e21086c69d8310c4015492b85a224aa75fc34912a13af6168892e9d0b04440b14d9b804e00740884c69867a0ec22d2c30f0bf1110e22185a38d3a1b2a2abcc690b4616942ab86a7095d31a63808d9b0d463a12608cc1118d236f275dc0d7083524d6168893492630b44498493985a224e26afcd5f08813ae61fe858a9d6f362c0aa4eb58a1a37ca759c40503b53ac6370858a9d5f14446cd4ead84be1932755c11f08f13aa621985c49d4f108c6b38c69087d3a9602683589d470c5c2fc4ea1859226b239fc2c90e7d337666e83229d3f0d7c2964c578692315a74ec47b187916ee2dd84b89d37122423e8a229d330b244e54e9785aa29ca6cdc5e91b353a560c881da9ceb39d436c4e938912122c5214b6f8322054a5b6cb6d06362dba748c489091611f45124e8f85a224da746c81d090a203a745c7bd1d130b443d24e598bd2143c6cd4de3891611f44b3473585a21cd2685c92705a2254239cc3490e71327e0e48d0a8c4305bc64f441d82de18820f2c37b03c902e61fa841c806b02e401a467b817e19ea326c2010c990d9605f8364862709741894c9d84ae327237fc0d30dfd2bbe1fe8aee98fb0c0c63e4dd582e239626b0c5d11c8535561328de29aa703646aa4cff82e6354a115c25d04551bc602a86f098bb01346b04c2584e237522dcc0cd19fd01c606880708963061425845358a6a16e260dc18518352f5e2b18c5c979f09a46124b0797ae2f3c1bd8b06875b0eb41d58429065e1142743c3f5075a0eac014833b1b2208ea742c5b3095d3a0e09c84ba9d0304e473fc4b90b860be273ec26d0165345e1fb8d169cf7100c27942ff8b9a17b417f86ea9cf3070c1274e778272325273ac6bf0a4139ce24b8c3c9ce3151c2f24e6f84c607c2193c1a703dd0796193803304020b04033860b0cea328c1b1809b03c939b664b80629cd70a7417a46f584161bd22fdc3f504da15942c34013802617ea734c1a103f2077a733c4dd1b7139961a5874a9cc7202c1a5881a95df0dfc5774e6185aa1ea244fc34b0692227a042c02f010912c607a84b0823718ac08d4d638342097c0ef485b90b6218c1a5885c9ac3085c0d481ce992b10a425c4bef830a044a5e6c51700552ec61968c2c9753122c6fa4ba78a6e34f220ec5651bd102de0d7841c810b02dc0424b9d819e01d25cac1a703e516e62dc85bf042206cc13181ec8c87190c3234703808e023230cc04100dd166e0688ce281570c141498c26815302ac054856f0b3518561bb8b248327108c21f4035806a064a0fbc1a103ed076e38184f681bf129427440878872171200ac03500f2037c0b480870172186430a8629002a1a1c0ed8c90970305d422e811695df2fbc1c28c04810f054405c8086832705440c94aed884e1142575caeb15de0ddc5764ae786ee2b9a5abc2c50d612d361148c1495d302f40ff82570d0e32bc305800300c107560d281d48c8b096c32241fb83f632520fbc1f71cbd117e22f852c95b32e9c1bf8ba895af097c66f4ad395a62e740a78b5695a705440a58b4c95a3189c648471b8e362b64567814d15ad1c6e38d8ad3029e2ba238dc15102962b42389c1c30a4915165c782c1178d074616787128027004c0028d62813f30f404f805d00b6015c00b80211702124c38c8b950e3617945e685450e261c7c3928d970e2a07440e08bb104022bda5c0cb810bc92f16286851e97032e0404f8bcd0e2608045e24bcd8a922e5438c4bc5813e017402d8023002e1c641bf838506b22f1a5c0c719013e016c02b8023002e1c745ca85490e260d64392834915fa07f42cb8b088e371c8c5ca83ff0ade1c6a56ec37f070a2e0256dcadd06ee2b6a5cac723080a1ca25c6c421087d2e2e1938d608b3715b42c3411d83ce18ac08e409f8bca173c055809f1716166c20d4b8b8bca1c5c5ca85f717151c7e393871906be1c7a5c5c05b17160af41608bc49717016c02c8b8b05762e325cac05b00b239845e682c117293986055809f1c45338e10d80748cf7183c33d837f19c514fe29f85c49cbf095c0ea45fb8bf6078272ec5bf0b8606e2682cd050d2504b605780a503390386070814f025912c625881469cb713740a34e59894e04ba72bc4311cab0cf42e24e53813e0cbc025802a9ca30fd42b0833d075538762488e0d1bf633e470e4e4f9afa1412726c6eb0daa154a353c6d50d4d392e6b283d49c931ed43b180fb1029391e02d80b29c8b1e34041875a9c87109c2e24e41869238fe287851e9c7b10bc25b8db308f138ee1a3851e9c73122471bc3491b4910f62d9843d0a45))) (q (ReplayFast.packedGroup 6 0x17246554fd186161eca726c5e90b923b5c7264fcf9e0e3b527a0c0251e8116462c885e49f9b06747cd4fcb860e1e62539c34b08fa29ca7e4c2930bbe1b1a761c2930bbe3b0a342c6850d953f1e23e8ee29f73172c40a4f97869237da77cc3931df139d607c81bb05690926183879a8483143c2c68241049239d47084d5f9abe384276bc39104fa0c1c2e485f10cb2094404086eb0d921d2c1a08ed71f211b6e13e83231f2e3c1c36d4f4b8b9231ba633c15f1e6e02b40be8c669bfb0b241698770993f37b46294c6f8bd206b471f4c5b8cb21b3260fc1bf0edd25c613e8dac86670d240c940a981520ccc45ec2c90f990cce2e682c90fa23c243c642318bd617a448c40a99d4e173c2fa856f18de02a43dd87b51eaa1724118878a81533d446378ea70b9e17d42b780a906661eb2425c3490cbd0cce2e58f5506660c1c11886eb12ea25c44a786c91c810cce45f88bb116a108c4b488bc84630c1c13e82311b5902a662d8ea70b9e17d414e8fb301523a9c2e785f50ade0ccc60f88311096108c3fe89691085307e1998c5b187a11ec6fe43339d4e173c2fa856f10363a9c2e785f50ade20642f2854d053a316c7dc85310b8a30f42e7849b1f1e0ac41598c1f06b206ec0ad83d307fa162c37086c51c162052054c2b10566179461e815b0a8e126c2b78fb90152161c64f83ef1f1e0ccc1e94dfd9d4e173c14e82b1056603e4081815b039e00a40d58359083e37f47dc8ed787fa0f4a758c4051c723ac262dcea71f063d2c1528f9b18b63b5c79b819d0222010c052801d00960ec406b83d298b70a8c62d4c6f9d4e173c09c8fc7085239dc25e8d890982138c1cf809f1e6e3cfc0838c6e9f8f3d847104fc585921f1a7b7c2a90b9a04e47b78f4b1b220a942608f9b031a0c146394fc385921f127e0c1391f0107660ec852e9f7f332c7dec6a91e153eee1fd85f898df138462982f905ea006c010802504d606d418b80b308523a12270c4e1073a12ea45ccf4b054a3e6c0c685c3097a36441e484c102c603e43d685cb18e631bc45c4f4b9e96314a48bc307122d3ee61fa8e5507613ede6b386a70aa53ed601484389f670c541368d749f630c2c0e18caa9c0b04e47024fad88423c724a6c98f05922532779cef30e0d3dce182830711693c467d685e49e0f06ec6264ea79f62179272cc5c9072617ac3808e591e223dca36ac3930696064c753869b024e1b5478382f89f63173c2fa85910ae13ebe2e483070e0e3b5435f81bf115e38fa7d6c5cf0a923e8a4b4c4891e35254e4b4896112a63d5c7d5c34b14e53ea62ef8c269f4f17247844fa598a60be40128029087206d27d1c5710be93e862e48ed49ee71a8c3678f729f3f0d2c78e4dfd888237f434d4f9d88020ef27cdc15f02c23e6602181109f1304e47c14f0b8bd23c2a337c6050cdd3dee2e586ef0d3a31ec2d58f7a8d4b108c3528cca9ec70a7418387010d463e247b14f97861e089c6ba46a59f161a927cac3071f193e4e34e8f7a9f2309f41838dac9f1f10c42e24f8d8e0e3e2e34c8f7a9f13049c7c04f87860e31ea7bdcf7b08813e1613e86e49f070a747c0cc5518993dfe6148f669efb1a8c2564f7b81f20aca7bcc1111ec93dde35e86e89edf04e47b745a5898216927bacf65008e058a7b9c393184216cc2a94f7184fa16327a5c01b004a3d2a7b7c5c3086e314c00d8f4a9edb06ec1284ea188fa3a82716c4f30d6e19ac7164f6b87e60eaa7b4c0f902bd3d9e21184ac9ecb057c0b180c9011d3d8e2118c20950b17ac2f48a849ec313746ee4f5f860a0c1c4614f4d891612343fa496b92d63d3432f4f5d8bd617a45364f5b8bb217544d14f4b82223d2a730ce610ffd3a4641e87ff09122072746c2d30f113a2e79d8e8a94e710846fb4231880a1ea20dcc021037208c40594a6594ca3a447464a6594ca28747ad4a6594ca29cc2438a0e943b12042468a1c9eb728ec23f8a809eb3203c66588109eaf0c1c45d48b9860e22e22aac5110aa93d562f585e912d524b62ec85d712593d4e2ec8c7a9ea30a747a7c10705653d3618388be91830c1c4604f4b9e6e0bd47a4c17d02bd3d1e250844a9e8b121424787f09e873cfc0158f41826a314a410c7f5090e208279fc2a3054a00aa79ec19d02c13cee16a82c90fa93ce62028c169e6f057c0b180c903393cd62f585e915190f5e1eb80cd08353cce16487ca9e630bcc5eb85c49e5f1c043518c209e1f0fbc20d4c0387f20db25fac18d02bd2c960e1830b1895197e2f58f0e877f020c1df463d8e2638bc60b43af865e0eba2d8cbf518060dec59242ad8c7a18fc32f85f10b620ab2793c30b03863c9a2dac5b505593cb628b85c498a70be462982f49e57308c2f14f278e0e197c35f82ad1e4e148a1adc42906b53ca616488d686b7112c6d3832f06b53c9e1a080f908a13c962148f23809a01242284f21884a24124d9c2c913653c7e2b78d0e9e3b385471f4f1b8692390470ace150d953c66211842114fd214e184830710a5005602980149e2f11ec6fb4f1586960d245044f13869637da21fc489069210fa788c127044e0be2787c4231bed3c361a58da49e130c2c7844f0b860e1bba784c1c31da93a1e7438e809e0f089c6b64ef19de21b2a782c0ad033137de2e58df69d0b02247424f03859a1f42780c40f0a093bfe20785009dfb06443d94efb8592) (q (ReplayFast.packedGroup 6 0x93e09886411cea17142858523068230443a88e4d0ea502ae27080b705ea314c17c8c5f1f4a0c5418b8021044e374c2f98933049e02041fa83d4811717ac27080b71e8217242e78fa51cea17142858739116e022c39880ab0e5d022e05b85cf1e8213847d28e750b8a142c0988f31062a1ce445b8e8f0116147400d873a916f108c790473b824e17ac2e483050e021a8c257839106b2304239cc5eb0b923ec2396c72109c220cc27080b71e8217242e78fa51cea171428589b30bd23e9c4668907121e0c1414985df19d91c8639089690e5a257c46183071d7e197a396c4e1016e3d042e78fa5024e04c473a8f310b8a0c542858739117e22dc39684231e3a1cec7db4739816e173c7a084e11f4a39d47988315061e171409881271e3e17ac2e4873918d225d4460896512ba3c2c212865f0d5212bc39dc3410722304239cc73b060e1ce432f4c69826202dc2e784e10b9224cc747808b0a3a006c183827d0c0619b4191818d06b2141460884d90761022e05b81311266145c7a1808b1d4213646be8c6902ca012c6084ea18a0a160c6be4e87884610945344969816e174c2708f411f4a39d47428e870ea225a43994e8f86620cf46084e858ba617147428021002e008c28e82b10bca151c0e7472189c21c844b08f5512ae10847ab8df706922512390c4e10e423a1e05b8f4109c2174c7c08e751d0b174c2e2813109c202dc7d982b31266174c08181570a0a13646348d23182139d6098843900460cc419d8c1118430c5413682f2982324cc1e981590112141426c80b29267104420580b289c302dc09c84d305ea314c7518e83062a00847438c5f09c202ca353c6a7184102de0548c11016e0a744994e53890a208a122c1271bc502de12280a9816e394c78180b701522132729cc11016e0a743dc40b7816e30440548f3b053a3a2205bc0a90f4602a42e48c1105220a742f4850f016e170c79387bc9bc717a47974dcd8b8a2f3628a8bcc9abf04e417a4c9f869e1142633c029039d304660882d518cd30466338c111d11319e0548c1118473cec3de4c119e9e02da5fac30712352ea60e381c900552276168889c936b055c1594333866625424d8c4311b9902de05b8835175202dc4d882d111a126c65d480b717ea26c4499c2d105aa24ca4d8c9b105a2270a4d8c48b0b8e17a4183870705a20a7460889b51361304614e8c9f083e3e2a5fac2d113412ea605b82458152211205bc0b717520914498c2d512612ea605b8ba9119e0b441224ba9848a02dc5d44b998a1e17245cc4ba99da2267e14e8969860e24d62e48fd6848b267c05bc0b71fba09144b4893505aa3bd249acfdd12d202dc12282d51ec23d5424583070b92180c3798c7f05a224dc49a8577048224e215fc2d51d790ae6301866d06460ae415f8c2692d302a405b8fdd048a25a479488c292d302a405b8f611fba09144ac89691d3225da4b4c5c908463c244b4895095273bac4aa49599db225b2122c24512b23d8454988d585a22352549c48b053a2a142118c4d0376382c7c986ca950b0b444664a81932e26d62118f8a932f26d43208996934b0d2c4e58e75088925be14e8c5505f20ad411380f91abd2566245829d060e3dec2d38f071751091605487a30152172442683071f9d09062e482410c061c0476a86e10d9e163411f8e108483090437086c50dae382c1228e10925b3b1c70848cb85a2232a45cc2d10f891a967ed89a6816f1a9405b80a912b222e416a80a90d4a02dc4ac8931117302a45498a8112de26fc210850f0bd21724055c5df015506e62ef85b6816f1a9445c80b705aa122c74785e91dea24b47c340b791721a9405480b703723a8405481b90b923cd418286ef0d3a3b64211844101f20b2479a89ad134a130c0938bf518e506e679a85c91186259c4b68de312ee0c1c78584c30d3a1aa46398f671b7a06340938f68816f22e435280a9016e3a6405486a5117202dc75080a90d4a22e405b83050b9217a428787070d7e06e40e189131d86235a0dcc5e9015222e43528e65059206e44cd40b78b92230c49d89671bc625dc18385df084217a42878df7184e0d2c14880b712a9287637986d71c21272e2e485e91de526be2108f9e917302a4352892b1db506e609c80b70b8612f46c884e3054a0a8c7e68f9b18ce022406b8e5307b23dbc45c40b7827213847a08c5505f20bd462980b7062e006c0db8e85037126762f18c231c151a9614e8f890d4a26744e58a1d150a17244d784231f963e324d7c2d1135d272e352899f815220f24cec8130d4b3e242e980a9133e19044ce829d1396122c7c181270d49272e419880d109a209c23e86d4933b3e242e480a9103a3e0c09382d11339267e7c4899f053a172405489cb1822122c16887c30f921b543e84c119eba3e0c0938f589397172479a881d101a21344198f630f45267e7ee8f89053a02a47c18127133e122c352c2d10f921a943e349a59396235c4d68fbf136d267e79a82b10566213c426882710661e8c0dd80f91dae30424cec99f133a26947df88ca9eb31e4c7ac8c29860e30a27eec0a90f8a3f6e168881c993f04e414e85d3193d3f6623d869d03253f462d1874a81533f4405488349fa33f4405488389fa302a47e880a9053a17247e58fd7856206ec76a4ef98bd23be27eac09d0d5e131a7e8c7991fa21ecc0e18fa09fa7) (ReplayFast.packedGroup 6 0x11dc39987358e6a123424088ec8e6b241424388ea88ef135c6a48c2108ee24ca399c99f1dca28542438a66878f0f1c2fa4731869231ba36ac47f0f5d0ae615c87331845008617a8c5300420be2270c73110390ae614e808b08f602dc09882b909ae308423b86d4857302dc2e985f5053a13847a8808b08f6172415c85090a060f342608161024e1ccc3d188331e6a3a1c61484ac8e673a7404542b9811611ec61e818d0f460ae442647318ffe11fc41342b99ea21cc43ea829d09c220cc743850f0bd2172415c47318ba60a7439884e11d0a3e9215cc84f04fa0c1c15c473189c23d0405b8e751f4911d65c88ae306fe2e3a113c4751a6e11c2045c08b05aa022c1138e888e430b5474446dd827212f2010c0211ba5022e0458227187a308a36ac9330cdf140428484d91af9022e05b808b044e125c611440d865a0dc2118c40d082a02ca113cf510117022c113829d0e5a08c4113829d0b7a0a4404586d50c8219bc16a85e90a1e1724494834b0dba22ec45984230bb216da36ec3071df20afa337c5bd0c8219ba36ac227053a022c16a8ef5037224e2118c08b044e0a744954227844e022c39086dd0e5a1c8409884e1057e1b5416a80b712521cd42b7857b04611b7604586dd044d1c8627086dd0e423b2c46a84230bd617247ca47218ba619042e485e90e42108c36a8f9505a22322390c589150a174c2e4830705a23c2c39089968dbb13847ae88cb0b920c1c16887070d2e31fc2bb89a2844f089c04586dd05aa24e236ec4e1044e022c49586dd0e5b0b4416a89368dbb0b540dc88bb08461ce2113c08b0ba63f041138fa286672ea41584227844e090616887d0844f22e411382d1119a108c78d88c6844f17a445c83b30ba617240dc830705a22a0438341b98bd20902045c08b044e06e436e4245869609120dcc5bd0bea190414e82a50522170c05b872f0af63cd476d87311d3206e426b8d390b260c5c2828197066506e62e4850f1db2108c3968913120606e446b472d83861cb41a58eea8e633cd42e4895512ee24ec4b6834b0a1e108c2db85dd0aee25ca36ec08b044e16f47d180b70dba0a7415285c309ae34e418a831705da317c199c11f08f20ccc66d46dd853a0a442e180b70e5e3d7c79d8f350b9225b44bb896712763a1c2878fa8844f089c75341b9869606e2337c29d054a170c05b81391b2212f426883ab003a3de2113c0b71c3e089c05b829d0b861cbc3378731136617ac21186dc8e633d544b184210db919be77d895a844f02dc14e82910cde089c39887331f4e1cea399c4230e661ce2398c73105921f2239dc3050846143c2f485c90cbe1c1c1a488ed1f92231a39ccf1b11691cce211850f0bd2172478d8943124e177c1838c268e63143c2f485c912c224bc4a284210bbe324c720472f89a63642337c29d0a3b3f0c3d642279a1e170c09c8d91097a0f240b084fb1879022e045866f109a022c113866f0e6202dc3978f350e661b54481851d14151cce2e48bf51236296438389cb0d32070c4d2896c8e63022c337881c8e5f133c6ee4227844e022a396cfd103251b7636e834912991b764b583051bed19be70f80b6844f02dc26b8f61026234e4610830f1c3e3cd43378227124a2a34526830708463e5a113c0b709ae04c46108d39061e387c3378f610e5a256421182271e3623ea199c73f0e79089e2118f5f0a1e3cd409880b7044e049c7db83911bee0d041a487471821089e7a08c5305f2006c11381111c22058c36c86dd01021a6432c8e7906651cb62e986411ec202dc26b8e1f1e6a04c461085c90e5a108c4b789b50a0a0ff449987331f221d4a396cbf5126919be486874f060e360c4998a7b0a0a09f40c6858d0cde0c8a390c69d13491aa67be870084a3316c12845238ade02dc09c85230042314a291c1390b760bd417c8c5f09a213546e9451d860e212a257c0b70272314c62f802101660e742688e82849f324c6df4131862e04c417a42458692282a055c34b015508c62078d8309b202cc0448e4a8117022c118824f048a243449286d512050916118808b049e3a1c2f585c9095e143c12282a9060a1c1c28e86d51525147674385eb14d23f244d344af94f229841838f12848b08c4045824f1d0e138405b85c9048a1b544aa874d0ba63c2c2fa8fa50d5215c40938131095d0916743895f14aa174c18382451f49093e127879f116e1e4c36a8f1b11d1093e127851d08461094533451d8bd6147440c424f849e108c2128a51060e3962127c0b71a1e15c427085cf1f4a04c409385eb0b92093c1838f0b1bee1aa43a184af895a13046c1424f849e13046c18749060e378a127cfbd095908c604584e104622fd479a8a6f14fe3eac52c423189c2172412784af123208c44668907121e23fc28782930bbe108470b44af9f4e26ca127c4e1049e2464483890f135e23fa127c4e1049e12bc53e842114d912be27085af095e3c442e483071e163ebc34e8421134a295a127c4e1049e17a4417424f89c2093c536851d9e2a0c1c6fb424f89c2093c257c95312ad093e2e48f0b0d3a0c1c2708f111f5e26946fb80ab86922802045c7210e5a022c18280ab121a197c1a488fa815717ac2e483050e021a8c37586570d923a1c27080b71e82070c0558127026212b425784c1072217e418a824f0be6147439f89328a3b14140acc15907a9)))) (q (q (ReplayFast.packedGroup 6 0xc4032860b0cea336429383fb07ea2d0c59e89cb08ba20e45944cd999b20fd459e4e9982422ca24f4c3e713d22d0a649c59b166930fe4e584551d3230fc6498b28987f115422b845d16822d0c67e84fb187e368c24d4e9988aa02bc1fd8b4308ba2ca40908019033d3a5605f80649d230dfc1bb8acf19fa2ce2652cca51655075603e81d493d30f7c4f48b3e92eb25d45944cdf99be2ca2682c205165d2c8e6178ace962b2c8c58a837f17e52c8e1bb837b164527be2f489ee91733a44409c8b91e9a123c4094b9984522e62231c4630b8911b623681b2972b07c45ca8224970f1e4c3ab80fb0f1527be2f585ed13dd0eee17e83050f4d0ee61dd8b8707722cfa1ddc3bb076a2cf2204c0bf1a0a0ed42044e8f865e0d62746c3091d293a2617c818305e53a1e3e581910eb5363e2118d8f09553a163bf81910ea9362e079813e90e70c2417e887299bb0c1c1848858972f034430c4b1986fe0ddc58c4b5385fa0a5c1888b5296f30bf466e4b699b1631f2123c24704862de25a8ccb918292b4e5a8814f172d1bc65698b688cef1bc433b8dd49cf310bc25f4e758052009c1534e59804e10d4614c4bd185212da726cf2b1c7d0e761ce84d1096d1b962e386e49c6715cc3dc4e2d8f4a1f1407d875a9c2f0b244c94c9382f6049260dcc930a3d220650780fb11012fbe0f9821c943b173c2e885d314322544498c0fb111524b616a89429073047c01281f2901f1ebc3af80fb101d07662ee81d885e30bc43cccc1b1e611d860df8e0a815302a4726883c815324c42e980a90be90b2e25e8bef096d02a641a85c91c6615b441c87990596385c1a0892d0fc202a43b0830d18dd24b671987990ada20e411482cb1c2e0d044968834859738cc3cc856d107220d423d82cb0f66393441e8e2d037631343e587e10bb208a450e85e29c9b17942a3877f059e1f2a49bc301126d0b2e23d8799106a070c716883d0bca151c3bf82cb0f95385e41a8c3d107a38cc3cc856d10721fd470b8e2d0376070c3d982b10f96170c2ec844b1bba204a716c8351c6615b441c899d0bb21f2a70bce17091a38b2725cda51c1d38ce2bb857d0ae138be14f82b09c5b112c4094e17891a208421388129beb139c2fc4935830a24d2063c04f00a20154572403b8076031a6eece41091a3caa6c8ce0d0922012c2254d7f8b9617343d64d658b2e17ea6acc0e701d612e26a1c2d10eb534de7dd858697370fac1b945578bd2155a5aac50101ae140a5a5c5cb0c0505460a8814f02962d520a8cb4b02a22e6a5b4cb69167534865b3814d16e12da65b9814d16d1336e0188cda9a1b00c4031496d83fe25b2676c1b5046933a60c182ef19ed339e29c81ec99b70814030459d8bea0f2c2ce80d90831335e2ec85d7130932ae05080af0831327609f8c698032304262dc027003215b41ab42e7852e0b9a614c185027d308e0c48124968f01f403d8b469823009c1ab4c0b835e09a40f54bfd9e6e05ec0af4111807a04425fbc125024602846904bf587e20cd41ba4be1865e3daa5eec3a309792e4626984b8971f03940914b6f84e207c25b2c18702492ba61388b9488130f742044ae3809a074a570c29d0b892a4e2e48df50b52169c655433d8b7e12e425e833d1ed52a360838da6950b1cd43d14a818ada343a53fc401068e29f62c58e2f0a3d29b61d384b694d313746ac4a6782f204fa52bc15b0281187e027861e8397072c6cf8c5894a30b046a149e981a6015c0c58ce893970f8c1958360936f05d468649b5817a01924d9c2d10e2d26be2b283aa934f153c2c349a586f62fda4cfc55b0be9265e21784dd08f1181e30385e292ef0c245b7431382de0c4a4bac2c119390ea626083a890a70c1442949738ada38ca254c5eb09510a1e133828692df0e14019806292db192c3078061000a078233dc67b06fe313c37680110006339a4b5c5c90c0525a62e48b6492cf09cc2fc435580960d524b2c2a10565258e26d850492c309b461082f701e605024afc1bb0a492576183827d0645256e2f683030c05255e2bc8d7e92ab134c28244f5832213d2063c0c7011d254e0bc8146929b05940b080e71bad24ee0258110927305f40ae474d88620cfa3a4c74d05aa1d2249bc2290499133e2678db8926b062c17a4085840a0212291c1370a4524be1308234925706a411d4929830203b408f49278306051a492c32f0055232646489d5091a27a2464c48b11910ea61f28bfc86770cec1d4491b88a224662e182b2920f0fdc1b7490585c21dca47fcb0d17ba0dec5f048d59ed612f2466c1330971232e19688c090433d1441048c9891e273a2bac5690aea08d2461c0fd0055230614f82a1005522fe23b8e9091772c2c22e8ae091731fbc24587f49097014c574479f84e207ca39dc73b1e6d1d4e3e084870f8d1d464f98c15136d1d3e341840118151d3674687bc8e930b5c3b747478faa0b3c3c4474385a20b5c3b8473f9bfa1dba074c0e901d6171239ec5cb1c591cee0bf815e883b069420e439b87fe0e6a291c43709710e6e1a2848917e50ae621a83aa82b305641ea4021811611ec05b82b9081e1424010850082b335941cd8c46804302dc32085bd0a4606540cb840f0ade15ec26c8cd702b2008223bc793091a1e4215cc2b908ee022a39cc819091a1fea399c48d101d11de390829d1e9e02dc23d829d0262) (q (ReplayFast.packedGroup 6 0x323c59a8653165e06840fc81e2823b030c7634095817a2cfc05f8115167601b459880af00fe01ec04a8b3d16560cd40c0818316522cdc08e845506d9077605e8b3f017e01b459881dd00f600040048b2b0302060c5948b371cda35420eecb4501862cb405e8b3f017e045459d806d166202bc29b8c311672077412f825b04ae2cdc5998b35031635945a1896f077213bc66941dd817a2cfc05f81d700da2cc40b3861a818702f459f80bf00da2cc40b380c502f605f45678b291d5a2cda05fc0bf018624120ebc52703ae2b3c08a8b3b015e0284761836e83af149c08a8b3b00da2cc40b380af03ae0dbc6d9832d167a2ce403f80330402187a0ebc06d1662097c0ee81d7166e3bec11640138402004a08ac115165206260c381890bf105e61bb8cfa822b02f459f83df00da2cc40b38115165a030c0bc845d1686062c0c28b371656038c12f82c500f632b20bcc0bd167e045459683df018619ec2cd8ace822b02f459f83df00da2cc4062817902fe05f45678b2b16862cdc05f845d0ded02f65a280bd159e0314596806d1662167c59a8257018204522cfc0a1015a086c2cf411580da2cc408a8b431932192c03d8009165606040c18b29166e2e04162862a822b04540c48b28822b0614595818b166e01b459882c5022a18ae3158c3699330f9c6b18b3a986f01b459880bd159e30dc76b464b817a2b3c61b8b2f00da2cc40298167013a188c6278c8f1932192c5944c9980da2cc40c38b37057639a2325c0bd159e30dc597806d1662014c0b38b8101c6060c3258b36970301b459881671a6502f60368b31017a2cdc0c3818316522cac5c08c4f1a312e065a280bd166e062c5a1818302fa2cb405d8b811676358c595807b00da2cc402981670c1e32645978f030139358e1f28d6316793c0e0368b31015a095c7814b81817a2cdc0c18b2b00f605f459680bb03162d0c0c38b2901c62d140368b3102ce02b41f3845d1702212c6278b350c1e32646a98b2e817b02f4594817b1d8d358e19a8ba6822f0c7c59640bd80da2cc4162825f02ce02f408b8b2d0176193205ec06d166218b4647820100da2cc41628b4502ce02b456b8d63017a2cbc781cd5316693bee64b80688bf706d411e406d80da17ec59a8ef584222d12772c0af0142106a652c0c1017a241659680c5159d17ee190831b165a05f459b4599834e3092145c20d1689045e0bd8179022d08b60c38183022f3294594407586e62cea036c06d00ea2b3a036c11700da05ec59680bb009e06245a18187166e08b40b380a1015a01843068c0b16660c7c12e8b3507c20a2c2cc8b3e822f02b40188b2f034e07aa036cef50142006c03685fb022e2ca22fdcef5165a05f459b8179165608b40d881af120a2cca08bcacf045a02ec77a81a7165e00c4030860b0c4e045c59b831f1dc9045e0b381830bf6038c08b4ef980622cba649cc93168908b611681f500eb028403a422d815a2b3c5a28e911bd608b277ac0ad1da1241617d89049dcb2d147728b349de7182c3138cfe9dd70af459b4ee5814234c268fcd1f16713b6e2fd8b28907301b456745fb9d221154014837119922cea068c255166a3a44068422d840e2cba109c1f504e2084c108820d0a722b3c59a8b2f006217ec59d837f1d2a182c328822d015e20e476cc321165908b659a82710b0e153c1168ed598262cca2fdc0310a720ff41fc8c311daa2ce42a783851d2a182c3288673045a2ccc2fd8b3d07720f7419483949dab09c41fc85868b370314596859b1689192e15e81a103f2097c0ef864b0c92313c65d800919213b1e18e8b2c973b0af459440c5968a3b1c59d80c5173a2cda763c0cf174e3b0e00e806e973b3b1c5ce40c59daa2cc45ce821b166a3b0c1f780c5167d3b5e7348b2e9dab033c76a8ed700d93b5676a8ed784262d1276ac01b04de3b4674881ec9d970fe459d4ec784360c6c59a4ec3819e015c66ac17d19a93afe170812e823b05cc02882c5001632ec65e8649001e079a005c0090016047208dcb290a4e11540d2811b04e62cda08dc25302e60b1408d81e69d7b01bc5674d0d8a862cea664c45d099503460688acf01aa2cb406c8b3f016a028c6648b311a1a3af40f94d0d816a034456780d5165a332459880a31a1a2cec75f81f29a1b035459680d1159e05a402780d9167e02d41bf867b08ba34345a1860d04ba01da75fc029014a0dba75eca9f07ba0f7c1f08b3d16762d0c2368bf4999305a412d864c996f095411f8cb719913a9e22a845d1d3133ce0ba817102d62ca45958cf316593a866098e918a722d1272fc46f1685379e3268b308a8315042e24dcf8a9e08f2673c00f03c1339602b80d10165097603e825d1975336612b825b166a33945994c3f8662373a2cdc59b06422cd2265c5f7168501de2fb8b3680e7094c12a825716662cc40d7821319cd01067488b2d09de05ac03f837716722d1403b8b350082030c1ef805500e631440fa8213165e2cc40d082571cbe02741af84ca818b095c1ef8055018a02941fd83f516862cf403f8c3f165a05ac27786870d2233641bb8619167133661ef84070c32376261fc07f07be01547488c3f0cf232ec0ba8171165233cc59548399d22015459a80c5040a00c4032860b0cea20e4598825707f60fd45a18b3d1bce272c0ba817108aa2ca46e58b2a90733a4459a80c5040a) (ReplayFast.packedGroup 6 0xc7c6778b2c8017046406180ed16520b04005416f84022cc208cc02706de002c0768b29004a02c40f982c11661002e00583f7168603b459483db02ea0fac59f80bf01ba07dc1f88b3d00fe32b2005c01900162cfc591816f166a3294013836f0a4e0db40fb8119189e25b4061416f80162cfc00f806d00e3036405e400b804e0dbc293836d03ee02fc0058b4308ce2d040388acf02320e243168c4f050a323c3078b3100c600140f3400b817e009c1b7852706da10cc22a80ed165207dc06e8a9f02ea0f8465e807b00162cac59880f30a8104660768b2901ba115408c40f181da2e72077c6370caa18cc32481a5058a08ac13c81de81db07dc06e8027153e03b407780f1165601ec107816f04ce09cc1368271166a2cdc5998b31194a0b8402982c7045e2cec3258b43045a2cf46ea83e5194108be1078267166a09c459881fd04e62cdc1368b331a5a083c1388b3100a603b45958273166e09b459982e1034a099c59a8ca502de02c403d81f701ba009c32386490cfa18c465d822f025e0f8c2a782c2858f03c407784f0858712941d88b3c82e307d40ff883882df083c05180ed1656007c0b8816f1686311459b420f858e03c40778027153e2d1410785331675083e5a28a9f041e2ccc07780f11c06009c01283b91a99083e01380ed01de03c4163801f00da02cc54f820f16622d147018371016a0b0c59b8053165601ec0fb80dd0b8a17dc5a18171013a189431a86af0d160c3459e856109710c360b88a9d15420cac2538dd507320b7c171855108b61332163c2c3166e083c598805301da2cac03d81f701ba006454e8aa1014a0f6c263830d16660fe459d861707f60fd459f8b43167a05c4020832b013a32ec31a86791baa0b1c4e582df05c614a4295845886270804567430d81da2cac186817107f62d0a186c3db041e2cc402980ed165601ec0fb809d0c4a18d43458252858f02943738ebc84a70f6c06e802507f20fec1fa8b3b16862cf42538dd50656094a161c20f1662014c0768b2b00f603bc0fb80dd004a0c3c0b784c70c3e18d416183db07f20fec1fa862516762d0c59e868b094e375419582e10c360e62161c0f101de2a7c277801f00da02cc30f8635098e03b4595816f061e083c59880f101de0374013802506e218e41618b3d083a167c6238b33094a3afa161c027098e03b4595807b03ee05bc1078b3100a603bc078801f00da02cc1b886230caa187c3338635061e03740128a9d153e104c2cf8b33034a0b84310831304561714097830d058e0b0c28584a88827014c54f854f0b8a158c2094639898e03b4595820f1662009c07780f1003e01b405983710c3e18d418780dd004a2a7c5a18639167a37541708b330772167a31ccb2b083a12e625c83b0883b014c2a78565082710745994371953e104c5a183e707ca2cec59e822d86e208b42e24413953e192c59d83df167e104c1f18b3c882718e420985731ed5192e23783708c3f131c0768b2b02de083c598805300f603c407781f7004e2a7c04e861f1686192c1ef83dd16762cf42378d4f17e9192e01380ef01e203b4595816f00f607dc1078b3100a6131c04e801f00da0f6c059861f16862cfc29e8ceb165a0c7c59a46398b0e18ae2b085c48c3f2a7c1f38b3b1a9e34f2263c01f00da131a30dc54f1666167e17a823c898f02d405f80b307de2cfa107ca9f041d094e1cc82db1b9d07de12981f7004a38ac2634285804a30920fbc4c704a600940fb81f280830dfc0208ace83ef160c2638253003e009403680b303ee08f45998255166a3a4414245358dea2cba142c587050a07b20fbc253003e131c0138019004a2a7c79f81f7004e007c00c8f3f05b6131c12980dd004a03c421b80f516520ec45958b3d03e6149c2a18b3b05ea19dc26544c784a60094598825b1666131c11b44f1953e13be7018b44898f2cc412f8b3709962cc412d8b330aca2cf42a7825f166e167c1778b2b05b6095c59a8535003e355459684f1167e026c04b80dd004e13bc2538dd50c721a2c3348399098e0cac22a8c031675167e598825f166e096c599802518b114d6598825b1666094c012857f046d13c603683ef19b10ee62b185c4845b0fd42b08de8841f009407780f103ef14fc0f941d780da33fc59b83191b3e1794745401182e6183402880bf04ba2ccc305867500120044343825f04b22cc459a81f7159e075c60941f7841e3a446f841e3817e2a7c4b78b390662018c1bf838916762d145a085350a76118c1b841dd82e6001c001803119222cbc3178def0cfe075e29386e71a19068668a8b4082cf09846a9411583fe26d2060c0d919c502f61338cc080e7193c651867f0c160d8c003806680e302f400e8b45185e00740388b3500e6031459680c1066a2cf403f832d1672009c0368b3f07a60ee41ee8115168213c41c184070e821a4434381691a962ca208ac5371b91030e2a18b30817b241c29b8b44812b03cc72d406d81862b3c0628b2d00da2d0c0c5831d166d01b60618acf017a2cfc05f8115167601b45988167015e02841f0803f00de2cbc00e836f0a4e02540fb8c928187030c05e8b3f022a2cec0578385167234ac5a2411d974e2d12061c0bd167e030c1f08b4303162cdc0bf8ec6818702f459f80bf03ae030c59681dd159e047459b81871652060c595806d16620b0468c862d0642))) (q (ReplayFast.packedGroup 6 0x1b40038b3b00ba02ec59b8dd31666019c08d80b280cf02ec59b8077008203045944041803e2cfc0208007167601945988013194a166c567846b08de2d045a1838909da36cc0398b3d0d26101c0338dd8817701dc0038b3b02e605dc05e407780ee2ccc0038b3b00ba01b473e80071d9501de00f8b3f0082001c59d801300ca2cc412b859b159e07fc652804f00fa075465d85270c1a014c6818b3880a700cc1c28e94808301045a1801300ca2cc412b8ca50b362b3c0ff805700a62cdc0038b3b00ba3112020c01300ca2cc412b8ca50b362b3c0ff805700a62cdc0038b3b00ba01b41f083e5167e2cf41398cb0800f01dc1ae801300ca2cc412b859b159e07fc652806d00820dfc1ef8007166609b40598059165202fc38880ba817f05cc0608b36800f0194009835d0082001c59b8273017e030469d8b28818305d426540bf80ca2cc403e83df0b362b3c1bf801304ae07fc65280bb809e3222003c0651662069403e83df0b362b3c1bf801304ae07fc652804f001601b40038cbb1a22192422a81df058a3a62003c3df0b362b3c1bf801300ca2cc412b81ff001601b40b98b290176077c3278ca30c160454003812108aa351205dc06505762cc2032c27100ca01de00f8b3e80cb2d1429c80771676004c036806503da02ec723406580ee2cec0098deb165e166c567820500620314308865b194a084c2c48ed504aa019203bc06d0181004e59a801300ba01b46978b3507f2004e00f8b3b167e0f7c2cd8acf06fe02fc061807700da338459880ef01e2004c59940f184c20a32009c25b002503be2cb8b4481db166c18940c380ee2cec0618d311689030e5a281f5042e030c59740c586fe3a52061c59b159e00c4005806d003e0fec59f8b431d4e0d9203bcb450b3601dc0618217050d03061fc80c081872d142cb85270a9a2d12060c05d016501de2938076817b397c5944065847e0a0a02ac00b00da0482020cb3b1662095c02a80bf07b6002c03683f507f62cf45a1807f0656010403240bb87ea2cf41fd8b4300820cac03f8055017e0f6c005806d035e2ccc12a806599e632ec33c8ea706c101461fb8a9f00a20dd4236879e80a300a402881f503dd01461968b3900660cd459e8dc916820e241fb80bf00ca09c40284093840e14d203bcef51cdd01ce0ff8ca50e11019e196811c80a72ca40b98cde80a3182c33983dd18622ce46ec803308120ca41ca8589134d007e00f83fd168a014429e805280af002c036811e80a73b6459a4051966a0fbc036805100a602cc5a0805700ba2b3c59d83810e31014e139831b166d01462ca83ef08362cd4652806d09f213fc5a18b2d193205ac0288b3100a607f403380b304e609b459b8b3305761c2c12e406780ae01644ba8ace80a301b41388e46803f2d142ca83ef153e036400f8527018214e429b8acf16622cec20c841b00a22d0427c84ff16862cb464c80bb1716167459c405184020e040288b39078a2cf41f1832b06c601cc33f86450c262ccc03381671df1014603681e516520164038401f968a0fbc06c8d5d0b2a2a7c67a8418801b2b3c04980990136007c036800d04ce33aa00fc05b1bcd00365968b350bee0462005ca9f004e002c59d80c3165603cc07a800d07b60f9c1f18b43167a12cc31583b0801b00345a18051194a007c1338b3480a303b4594800d168601dc0768b2902562cc416080ed165207dc06e8051022e32b2028c05100fa09b4599405184ce2cd4051812b166203b4594805103ee006465d864904da2ccc0b88c8c80ef05cc03b401f803e01b405a80bf01660fb459f400d81862cac0068025018a2cc413781f3153e03d4079853e801b007c03680bd166e002c59d80dd01da2ca407889b70c5e19fc31480c5166205d422e805103ee009465e825d001a2ccc1b382690a4e07ca062c0c5166a099c077811781862cac013802500fa01fc5998117167903be0628b3504ce131c0768b2902ea002c59d845d03ee037465740c581da2ca40ba800b167611740fb80dd194a03bc56780c5165a32bc012807d00fe2ccc59e812f0aca08ea097c0c316560bbc08cc31f166d03be65280ee822f0fd42b2823d027a0ec2077c0ed165207dc0ba864c8187030c0958b3101da2ca40b681f700da099c26380ef19ca193456740ef81da2ca40b6807b00162cec02881f707b60fd41fd83ef0c4a2cf45a18b3f0cfe0cac22e804106c1030e0768b2902562cc41608b3501de04ac598800b167603b4594801f00da030c59b811707b60f7c4f480b30a7a2b3c3588b2c822f2cd40618b37194a03b4594816d00f6002c59d81f701ba332465e40c381de32940958b3101da2ca40b6807b00162cec02881f7004a01b4097861d0dee030c08c86310d12115422e845716660b6c5a18b4104a608f42a78565167a0cac1cc84a509d213ec08b412f80162cec0768b29003e01b41ed83df01662cfc069853d159e2d5c59640ef994a04ac59880ed165205b40058b3b03ee037401380b104e609b459b8b33058a0b8407780c3025e0f8c2528b3d0b020ec205ec0b5017e329459f80bd1669083e27c84e882573a44012879e8233002c59d80ed165201ec0b680dd03ee32f422b8b4108ba2d0c028861d0c620c7c0958b2d029233ba061c00b167603b4594807b02da03740fb8cbd08ae2d0422e8b4300a218743188d290292) (q (ReplayFast.packedGroup 6 0x36da0f8c04903a5014e0298b1507020df41bc8b1280a7014c0f8838707062c6a0f8cbe907122c42029c05317d507be24b850083db143424081dc83d70d2c2458e4a83cf13cc25583fd07220f420f2c2770b19078e3428c0e810b02142c741e1880a37fa0efc5d518f507760d28b8c83af172c6c641d58b9637e20e5c497089906c60d28c56835f0fbc66a41a986121c1a0d3c5c90a1a06b471d41a58b46147a0d1c50d0a59014e0298c0083432d5420c850082cf059c60982f282ef137c466417382723d920b8c5c90b9628420b7c16f090e1cca0b7c7ef09021fc20b6ce751a8d05ae61e8ccd0bf1059e13781f2825f11ec6c6412b8b9617b45bc85a518e5048626e842f1b2504760e186c50cba16d4290411b87ba0edc1cb411988d2372a08bc4691845045629c8b6e81e3176c35086b308bd03be18382fd10ad00e602e88ca806f172c6d4402f805e00dc01c8af481db351c1b640e38036009408640db81463c12068c10301fa2f32061c04b1a45030644f88ae817f1d9440b80fb0f6d02f638785f881770584021815e813708a42aa40998e0e16b428f409781d63b02049c30316d101ee073814080ef0c4460a8663064501d64c982c912a101ce26a88cc80db00a4136823480d3122c63d4067804a00640e7406584a21482031c4030b1501866cf8c3d01f211ec222405786a2114202ace010a0d014e58a83851639014628c8f8e809f2a8c5528eb68083143453e403381b230ea018c4811dc500b61a0895e803f0c1c4b540138056146c119800e802304247928da0801f0e8c69a400d8ada02da005c5eb0013172c7bf400781ce295a002c1831271000e1338d3e8003015c594800b1dd60024598800500ae2ca42cd8acf0002001c05a80a300061bd4597803101a20184599860b035e302c3138dc30422038c0eb40038b36000c00680068017166c00180070016003600f80da80170024598800100ae2ca4003800b1666034429a400b80162cdc0048b31000a015c594859b159e001c05a81af1b862cac654802d00622cbc10581ca8017001c06c8b3f00122cc400280571652166c56780010136025c05a81dd00c2182c0088ad08013000c000800b04be096c59b8b3300122cac0b28de48013015c59482c10002096c599800704ae2cd4002859b159e02d4654803300622ce45978c5d168900162cd8acf02de00042cd8acf000a2cdc12c809316690016000809b001d000e000800701aa2cd412a8b3304ae3a84598400180ae2ca400380b50b362b3c0008099000a000c027853c800b014459a859b159e07fc0028b30800700042cd8051000e036c0048b3d165a003459d805716522b3c0208b310006182c3138ca3189236cc22a852719ce1bb2004c0571652166c1f2800880072cb40208b3100ae2ca42cd8acf00a2001c06d8b350002003459d80b500c2004c0018b3918662ec4293845512da313c37640418002003459d80410b322cba020c59b159e014459a8007016a028c0368cdb0c1619440298b33063e010459b40538002003460e8b3a800b014459a859b159e001468240518002026402b8b29000e02d42cd8acf01b22cfc027cde7001a2cec2cd8acf07c22d0c2a18050801b015c59480070b360f7c1f38b3f0a7a00260068b42800b069c00380a303ea3b42000c001000a2cc4004800f83ea015c5948007016a028c2cd8acf03d607c46438b2f040a2cd45a280d901aa14ec59f8b2d16763b6c33d40098012003a020c1a3196d003e00080051662003c00380b50b362b3c0278041194d003e03e807b16662cac0d78dc2800b000402b8b29001e0304002400980ae2ca40ba8b430bee0002002c009166a03b402b8b29000e02d4052859b159e013c3438cbb194e212c3058649000a115403481e106be149c03a400f80fa01ec5998dc51655002602b8b29000e02d42cd8acf01aa2cb40b4864c8003015c5948007016a02942cd8acf009e2cdc0b98001166a036459f800916620b140fd8b45001e2cba004c0571652166c567800700022cd406a8b2d166e02d437a8b2f0062014c37e806100123bca029c59b159e1bd45978031000e015c59480d9167e05cc05a804f03ea321460581b11666097430681e28003166c5678001040a07fc0298b2f034e2cc2000c007016a166c567805716522cdc0b9800115ae2cc2000c59b159e0004020c031165e069c00380a3051607aa000c05716522cdc0b9859b159e013c00380b50002329a009c59b159e00cc0204001966e015c594807d000200245998013165e06a40298ef30081014e00380a30b362b3c0fa81ff03d62cc2020c007016a166c0308ace80272cdc2cd8acf0012015c5948173000e02d415e8c91192e336a007c0130d0e32ec656860b0c92000c007896f00c6079c59c837f0a4e30c459d4013800e036459f8057165202d42cd8acf00fa00245998c9118ba313c59c860f12dd001e005806d000e2cec03b801307ee2d0c0ba8b29024201dc0038b3b00260fdc5a1817516520dac0204013800e2cec2cd8acf00ca2cc403b8053165205cc59b806d00ba374c59980130c16328c528405380ce0152009c067003e2cfc0038b3b0b362b3c0098065166207fc0298d1e80cf007c59f8007167601742cd8acf0026019459881ff194a01b405d8b371ba62ccc03385270c8a328c305807308d60682039c0651662) (ReplayFast.packedGroup 6 0x284c47583010dd61b246c38dbf114206ec0e1821f128238bc4974173869615740b94205871227620fbc01313ae28444798a43147a0c042ea838700d2287c69c8a3282e72b0c2fa410584d604142f98cec823b2fec5f884a71745041668783530bea17dc2be854b15922abc5668ac3094e28a40558a0c802711642f484ab002604142e7811d142a132c2fc84c109a6137451b80b71d36221c10287b91aea0bc4735413b81f2367a08ec1051d3a15cc09d81730956134c26080130bde07dc08e894110f6284450788eb09ea070c4b486b6823b04ec0fb81730956134c2608245023a28e41028888823b12ac26984c1002617bc08e85ef040a220c2598858823b28cc44088f1023a1b847b84245928e21ac4a788b509ea3ddc7b842058b5e03ec26341f78956116408285cf027217d4265855d05ed05ce08285cf0956116414e84cb1abe1e6417a400f8746003c67484ba820b17a408283fa82ab28641228a42820b041400984ab0276137453285730026041424c857d0a962b2a09dc4cb0bf1046600b83b914da00aa082c01309561164269857d041603fc082410b89a616fc2b084b6820b134c25482c681ff3a0c2dd855f1d01004e22c84ab085203fc2288013008e3674792835100221e443ae87a9020a1fda00ac4290ba217e464a8d850ac20dd42e2401389e2116425585d1085203fc228857d1b4e004c0148325069e0cbc10281731c62361425e84d30232066c2c0833103e615cc14e841715c600543c887a903861fda00acaa9154e2af455d8ab9157e2ac455583e3076e0052082c1c3154e020c3f64013802e0d5c5ee813d002503fe255813b09de03e422c81f7089203fc0828011008613c44b987910bde0552082c4ab01fe116421485d1020a1714085813d097a13c42b384cb05f505563ae87f70fda1fd43d48083038606440aa410b8bd213843fd4105854a0a7408540ff802e04ec25584ef0852174422c85e90272381407f810504b60cf42e28f3f074e1fea19ec4e1067907de00b84ab0852174422c844b009607dc09c8e051d9e0a8c6f641f7895610a4225804b08b2174427884df097a04f40fb84e115c113c62f487fa89df125c268413b827613bc2f483fb87f62932277c5d1133d137e1d1835a827704ec25584290ba211642f48d850dba12f4269819b027a12841568ab503ee0a7400884df09db1714270c01717fd137e3b38a36827712ac22c8e67027613b400884e10afa137a270c4dd09c113b600b8e67027613747738f6108521744085829d1b9a138664d8e3c89bf17a43dc82d51499134600b84d307290df621a837c899b24c450c44cb8bd21fec20384590bca15cc25585f70b9e30f423d84cb059217d42b9857d0aba156c773854d1d0239fc25b8375086a1ea4199c0170665132e67a8991130217d42ad898b118e36147b889831e1a1b82263c44118da13d225cc017038e2ea428c83bc89673dc40e189690dc112ae2f587f28953127c6dc89291c7911be2bb89d884df1374142826f0afa38f2236c4d30a05119e27b8f77182d117e46680bc88b7137423944598bda1f5a22bc95302c9111618486a8883b17ac6154413869e112a204c0170206230a203c7ff07f70b443e043f786f62f221f8c5111d3d0fae2d385af0c0d07462b68d9680b3016415a41b1820e35e42e1844c814f15bc6cb409f86f62eaa02ec3490a1a06c202dc10708a101662e184508047041c48d4017802e26cc39540178e2e17940e885490e521c9461e85e503a2151c38c805d00b601640118017013e387c24b871f06b21c741a48544813f17940e885470e320b240538723013e101426080bd0b161b8436287270e2a3c1c6df41d183a21c5a1f2c1fd15e508ce2e183b904660be21efc5c91d690f761ee8b27134a30120e6c04d039909b62b4826d19d90976135825c87bb2bbc58c8b20829f045c5b285f88297052c0a7814d16e9052e000814b16b10f6e32c8936863b0c745a4407f925a289203ec5c90b9629da03cc07d00f201fc5ae43bd8b8a0ee621b843500550b162df82c487330354146439788f6130473d43958bf2140c0d78500871317ac75a43878902077a1c1c3471f390e06250835a863b0c74187831b15a62db21bec3f5135d0de609e843701ed0dd60c182ed1b150dc63b480fb0f75091e123800086d72f645b1824317c90d9e26884ba86cb036420d42ad90421ffa0aac5cd055a05521b1c5c3085610b45d48d7886c30d2c7788e1886bb0f5438183d081e303c435a84f2866f143471d433589a617e2196c4c11dda0ef2195c7a90f6612243d6432982520b0a191c4230c0d0c7e0be8df4862715dc4a5430d880a3a32173c4d70bf237ec16dc17d01790b1e5aa81990a050b1607b8bcc85870c4417342bf9b16319409f42bd881e1682142c42f09ba0a1215dc5f9030602f2145cc6908a10a1e41d81910ed10a166dc8d5708e50a0e72884b684ef38f4137c4691aae36e2134c0d3043909864a482d51485097e0938d9484bb16f42e185fa828b03cc0a241af81ae06ba12dccf5016d09661cf8e5884a705fc27e417987be05e2001c0d90005094603c8b46847f109c6c841818302322a11ec31512c108d618386da845f172c2db422d8ad615d2115c5cd1f91084e0b784e08417138c7514205865a0cdc22841ff857e25620fdc04918e107de085810f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x108c10282e1025203ec70486950d3e1a8c31f84ad18fa13046bd42e185aa222a102c01312a22d2c3798c7f06250796034817113be236418381e5119208120f2c9d7001201a446c840f03ca11ec2408d4913a10796009830712d61bcc0f2420580261c1c34b81e598fe11ba034c069001205c40f2820505fa07dc52088f9129e070c00986eb0d920b4c6df88ad1ce2291a16fc2ab1c1508160fb88f913222d4c0e88a4a83ef0bf40098f850f2107964ee801303b23e1446c41d9860e2362082c2e5149901a60f6817100d21f5c0828a4d13260a5c18882e511f5041608e87d702e20bf4055c2d100263e14463406982e202ac3eb8069145e28c4082857d1455041600981050baa0bf4135843b18f5041616880130209071616a8944820b175428682fd0dd609ac3728e270d921b4c1a68281052a0a646df81050a5d0476168899080d305c400480ab00d21f5a082c6eb0c0a07947c28e690c860712034c56d00d20414168857d149104162be898c80d3108c009850d00d20a5c2ee8c271b2e3b22034c01313260bf42ea806918f6262423d848105ce2612055c0ab0afa28f2055ca41148617544eb82fd002601a463d8dff146611ec24083fd1a92287a004c171001202ac2b98105141228044e689fd140a2604211811d18d6281a08ec32d0a1e177408e41058fde02ac004857302e2081408281f7145a143c77b88a50696261c6358a2b178a1b0c35981d883ef0d2c07a898f0846004c0fb8c6b1489081651489d7147e108c1c980130aee28f44c5851104090b766c381bf04f20aae1ed86cc840b0a5c2ee86c70db2154a0fbc50d052e177460d4105820a274a055c0ab0fd9047600986c70db2384411488e881570474004817103ee28a450680ab05fa15cc6378a2c83ef047400481f7040a07b42bb817105fa0d2c0b980131d6a2912102c573001107de08e800902e2004c5088a4308460bf42b98a3f0726378c2bb8a3d0baa14446688eae823b00244eb89cf13a615cc082c0f513b500263f6800902e204143fb811d141a02ac5168c6f060223ba08ec7f7023a03d43f7411d8fee002408e8105142a3c5421181f700263a746fb41f7860223da082c9db13ae04144e7411d823a1fb20c0c2d5127d0476004811d141a273c50a8a1107260b8c6d8411d80121fdc08e8a2f01ea292a08ec1710012060408e87f7069608145188a2d18de38fc18186cb0d8a21fc34e86e10062261c50d85d903d6289c26b81f6840b05c4004811d0fee0814211834b18de0d2c0098a4d0e7237da102c301069605cc47b41f7802e160c2fc82731d72393a0c0c11d0fee0d2c009826b148a0bf4637417387261c3208ec9db13ae04164e980f587260d2c38640098fda1fbc3f9811d0696041400485cf024e108c61e847b03261a5435184ad098217e449380f301ea17142ac8d0e823b05cc0828009024e05c45148a41023a30f423d80130e02197c35182dd1acd05ce004857d02e62732004c57d020a049c0c08a01141627344fe8a070baa004c192800918f601a416f4181830207b61708a18830304140f687f703020d2c09381f7096203d449385f883ef004c0fb8a2b1492108c17e8df7001211ec24084c108e628820fbc01304d507b60b8801313ae273c4e989df13b20d2c21185d50a1a07b410281eb183627444ea8291055634e449e892701ce0aca082c7ed03ee041217bc0251f6905ce4eb82fb139d04162be8104823b0c044794105820a282c4e689fd140e175400b8013064a01a463d8a0308f612041ca84d713fd04162a5810502e204740b98a111432284c17185d50b86107c00986eb1c4e1b2414a8dbf1b5e2502178c187017905ce082854b023a107c1a9817105e20d2c3fc8173174504761a989d7139e274c1a582f7023a15fc19d42fb8696274c17d89d8865b0a5c4c042dd876a37fa0b9c0130a1a2f141ef86c300260b742ff85d50bba264a082c10502e6173c4cf42fb978a1b2c34e8e9d032505ce082839102e205cc5008a0b139a27f417d85d50afa281a17dc2fb064b0c0447442fb8846004c034841d18f60b7e50184c108f615fc0d041738afa041461a83530026152c0b989d31452283451580ab17460f7c16f856517a505ce0b987ee85c70c0447541738aca152c1a981710026108c0b989dd149e291c5208e630baa14345d18bd305c6306a0b9c4230aca152c1c8835302e2004c178834b17462f4c17d82df0dbe05cc51a86ef0cbe1074347847b06590bee1a589df13b20bdc0f68bc513a21b2c7ec847085c30b444c141058afa04140fb8a01139a27f44748a0708460c0461e847b140a27f40b880130dd6363436480f91b7e06ec0e182b7127d07de2be801303ee15f40b887f705f6273c50b88eb06020b8217dc34b002630f423d81930d361a643648bc513b223d4180870685c3004c7c24105820a1fb42be8353002607dc2a582f10fde0d2c5e9811d17460bdc17085f717cd0bde1a589df13b217540f581ed13aa135c4e842f1802e004c4eb8a1111e6290c51e83010baa0e1c0ef8069143e11ec51984d7072909ae17e83de820b04142e782458aba17d20b9c01307bd0416082857d002605cc50589cd13fa23a450385d5060231ec0348481140634e44ff4173820a05ca0fbc9d31452283451588ef01560c041ef41738afa2f3c1a981710026152c0fb8173139e) (q (ReplayFast.packedGroup 6 0x31fc51e857d016d01ce1828d97129101a6018835d00d222e4251807e80d322e41704031802e00240348d39062e0c5426b8073006224cc727857f004100c600b800900d2135c7b08171148628a41ca842308f600c2039c06906ba01cc23d82e10ffd01ce26b8d4907de0682034c06914ca01cc0958075144904ae034807314ca00240b88013084204ac44583091b1a03e42668d9f12a104ae0b8800900e6004c0ca829d038a3374383407590fa0c2417d407380d229940048075001a01cc51282fb060a365c4a1407380d201d4004800d14ca01cc082ce171b2e2542039c0731ee60bea03ac7f70932299403f81e500ea04aa03fc41706a6293c5058155040a28ea03ac00900e7175c210813b0c0d01a6004817100d201cc082807503da21f451183091f423c1c03f41ed884201d400981ed032a293444589510a1e06a4115899283db005c21083b309d6004c14e8cdd0e0e180c2f8866d0cb20714527888b11f609f411a818d031e308401a8d8d08f6140c28484db126500d607c80351eda0ad20e2c42109023e2a03ac56d0bea174c03f85d300ea06562eb848100260b54435830918f50416039806902e204140ca887d13fe288c18481c4832b00240b88013084206540aa888b03da0c2478b84d0832b1204095829d032907b65188a0b149a222c1c983091b61065621085d71f1607b400981a910f10416034810509a211ec0ca8a2503cb0b344ff4195820a134423d807300d210840ca410580e601a42be81e503ee286c4ff834b020907de2108481032907960b88a3102aa292466e8388832b06545058cdd05f50656009834b19ba37da039c01700d2002403981810b7a04c46108933093e005c337418199ea0082039c00900e6134c09c872f1d060df473f407380d201cc50d89ff069606040828a2283030d2c21182131e3904160b8857d14420414476407380d201cc109812b83021084009834b1bee0b34182895080e701a42e985f50ae215f41a981710a9601cc2408a3102aa23ec5248105860e0e22039c01300e6282c47485d71f0d01ce1a5849f17f101a65218a1f0012120421081710063004c16a8949053a3e2c383830711e50026004803103ee3bdc45082cf1305002603981f700120edc3fb87d700e607dc004803102e20cb40348ef7032a31ac0828a231146288416e88ec820b0bf423e80130e0e1afc0f2824d025622140c8810511e904ae00987010d9e35c428782d308fa10846c680f91bee0d341a186ef0d7a176c6138fa1052206ec15a8299053611f4009886b0e6e064474684f502560f84262827504fe17f2126ca451b0e23da0f2c01308fa10846c680f9115622a4428850f0bb603ec613889b05220ad40dd8fa0838b0d2c63741959dee28dc2bb8a35114e0b7447840698af2173c26985f90aee06540348158832b060c09f8437057d05662698b91057212ea039c1f700621f5c0b88073142223ac17180130be219640ac8a151dee22840df8279126d056619281e480e707dc01880090fae05c43fb832d1e3e01cc0ca831105fa071400987070e021a6465c8ef7049a27fc5118159114509367e38a09169a0e1a0e2c01311d229cc476419591e215cc51b81951dee229a0cac2dd032905660df827905563992039c0170af2134c2b985f91b06259c0c180731c9e01a425d843507d100c60ac81f7006228642b781c482b300240fb824d076e00240fb8031049a15cc13087d705fa15bc0b8801314ca0d740ac8a250842363450e85f482b3004c383869702b1098626985771dfe09dc24f424d80121f5c01881f705fa15bc0b88d97050a15cc130833d062623ec526895104520a5417f81c305ca195c18d824c867b10bc26e8a690aee36cc774431394ca004c38387010d2e31fc396850f125a004c21085d70bfe0a54189428589a60cf424f8efe80631fbc0fb87d7001205c4018828506ba0ed41dbc4dd0aee09da0accc7f02b10ed600982fd0e0e1a6434b8a65076e31fc2bb83b4876f282c5128fc714750ed65038a351f8e28821c3c98113123f1c4c2435d9d8a290a142c03103ee00242698577067609de13b82848677127c268403180120c4419687d705fa05c43fb80130e0e1a6419d8b9911f623a401888ec83030604505433d802e134c21780731b050cee5048a4d0062288a196c57303ed0c962e98db4862310bc26e845e849f14342ed824e83ef07dc3fe4303874612ea0fbc7d702e207da180c017015e32ac72742fb8026335c63d42e18fda0b361a582cd03d9076e0ed83211b59018e1a58da50dc2018a0f5c34b03d60b362d485ab1c2a147a102c40317e507b67868e0e83cb250477b82d31141041613c812a80d317e416d8f00801304140048f1f00d107166cb8941059a260a082c10503d90566009857711ea2e645224105801201a42b78d97038a002403481e502b205c445c810483cf3a4c5194105884615bc6cb82fd002608144a888fb14760a5432f87010dde0d0435186bd03ce13042fc8573061e0412102c0130e0e1a5c63f82d50ade365c18941958aee28d20acc1e500d200240b88573014e05640ca81c482b30bf4207856f040a11ec280850902b203241ae82fb0119065620782e105fa004c00b8423081e15bc6fb834107a232041c8841d098214140ca895685f700746234205840a07160e28a3085c311ec6a48212840b) (ReplayFast.packedGroup 6 0x12b43e28e4109a9114e2e98427098e0a746b08f2d0a2a114a263c009098e109c08384510876009c00e832f193e3d945348094898f387426385c70962132c7a984d4899712c470e84c70b8e180c63d86e10bb213342654057853e0b5402b812a89ab26f4186886e899b162c0dc8405119d132e4dc830d10d9131e24780a8895312a463d44c598f616ac2ec84aa8967134c4aa82db85b617e2258c5ed0bd21f9a256c5d90f9912ae15882b3037603e454981d7134112a62eb85d90f8d129e1838734892317a43e844859ca620d2240c58302b111f62b88d9688e706841724471804e0eaa237cd771a7106262df85c1031203da22fc1870bf111662ec85d51381088e5ca822288af16ac2ec85d51eb6266478989c0883b175420e445385aa367a1bcc309060e2192152c2a506f1112e16889ba86eb0dd40c18113056510ee22581c9038e10ea0f4c1e91cb905de0bb842f0a463aaa117c34b045d089e2e182a1044d112e15882b7020604aa21dc12b08120aca21bc30705fa2312218ce450f850bce14e8c4d1ae60bca102c29f040910762eb85d91355104e17f8da6881f0b443e943fb89a60dd42fc400d8ba200321f9c2d10ee10f8e09583db85aa0aca099c1ef0266134c05e43cb85fa0c1c47243bd85fa0c1c47043b9891a20521dbc4d303ee35a425b42838b7e134c14143b59b5605821cac0e902190e2626e8e3c870f135c282437d845614121b1c4d50a090d763b28191106d0d4663080e8869b0c1c184886286871d8c40380830f350cf62428824865b00a400e81ce8637109c23c4313992a0fcc17f4177885e05da180cda3193a325217fc42905950bee03a85c485cb174421485c485c70c1c46f42e1886a10dc1d58a6709750b5608482d485bf360403f40ef861203ba16ec4d703cd0b56080802a85870b0c62a42c781f60b1621881948587039c08642bf80ea104a15ec56f05790ae62488d4080e7041c130844c801301cc004423b8b22365a0dac1b50475013e0c88083009d0aae2e48df28537138c2fc818319290a5627480bc84db04a4212826c84ef12846d3426d8d4e381a01cc20b09a60b1a006c427032900260048c3d080d002613680390012174400987f70b921d7418486eb001a1b2414e8c4d1b3e06ec2238e970a4109b60048407092e124c23d87f7001200e43ae85c910e6004c3fa819118e61c042608cb90bf2130405e8183192a09b413b82c302521fca13bc9850986261a136c9d10986274a127c2291ad908d607b8057005508ce26e82768463141465580bc84570294057819883df249c0a384db0bf106c62c1858500fd058e22b8162812b249c6fa81468073003401c8f51001100e63fe8009007202543fb81b10fae08ac14a85c91d92174400982d30bce1dd43fa87f10f2239c4118827d03860b7c3fc87ed049e1fec20f84251b1207bc3f942318026100c4b88790845702543d441ef97ba0e8c2b6813709c209b20e5c967045602f20d8c0391ce6002204ac0390012174408385f5012a1fdc2e481b109821cec258823303b2041c226847b00261fd43f68c770ff906c62fc8235017902560838497039606c4229842b009a0d5c1e583cf03de12c40b140399cc20024083803904620acc2e1844d0e7612840c28094807300e47304299830e11e2142c2211a4a087a13ac221172e087a01cc2310012041c01182b3056e01342e18039089a09d423c84a083b30bf40ec427f814222c213ac92917f909860838918846308c4730424d835202ac03f80cd02c908d60c18f48846300242e881070bea08c42fc84d309b62464226845109f605940af83cf008e30440a34231801208c426d85d10bea041c18c80a31232113422884fb18120592118c009020e0acc2e182310467041c2288c9f06a204ac159423184e60c0405e422b815e161a034c0690eb9081607182b4802f005c11941fb802e0ef20fbc017077107b600b82c483cf005c1ca41e5802e07ea0e2c01706c506be00b81ae812f005c04b41a9802e393a0d0c0171799065600b8dcc81a3005c068418f802e32c20c6c017187d01c600b807082e3005c66a413b802e255a097c017124904ae00b88c0823b005c4994105802e08c207dc017175102ce00b8d548157005c6be407f802e02ca015c017005501d600b8c1880130024039c4071dee1f04167877480c31b5c36840319b6a022a004c7ef001200363d482c90f8100263fe800d001205c400980310612180c2f8866d0cb21fd43c88191046900c6018875c806b0a7418b89350bf100363fe8031001a05c43fb80350026018438386bf0f521e4416981c30eea36fc73887f880d303ec3d44061860a0c244354035801a00c4004817100c20ecc66e8e1f002617c432c86030cda0a74275875d0f221fc413e8971046a10841fe818d031e142401a812e80c31fb400680310fee0d2c004817100261d740d4869900c100c63fe800d0b9e0024018825b0fee05c47108f61187a11ec3f6834b002601a418389710cbe100c513406980c623c2018c00d006200242e787f70302387c0b887ed00261bbc34e8e9d1dc61fc2018c3070f2100360068cdd0ffe05c4055811c801b00c40048069001a041401888b900e600c4034800900ea2a4c16a81bb189a342a03ac009060a342c0068d9680e700c40048069001a290c0f38073001205c400987070d2e))) (q (ReplayFast.packedGroup 6 0x3ee22d9c0ad014216722d5c191107913f605685a10a96088a162c491103905ee0bd82c480c30184411434f869e13f22d4c4911f4220622d3c50d1fa507ce05181f28b370a74095806d0b35169642282d10f99168e01383a71851168605680a10519167e4948cf105e916761468bee84db21343b5882710661fac422880d04da1e8a2b0c5d309ba07dc73c83a70ac204ac2e244c58bd617b44f943eb898a2a4c2f583eb14d5166e2e083a1025516662f585ed13d90a662f585ed13e1062e2e1818b05310e861d08d348b2f17242e58a748b2336fc422458d8bd60752201c4031b5915d620e87930c0e108445b890e8ad700fc037803d056d15a623a83f705821f2c3e987cd1d621f122b3c7ef0fda0d2c3fb4563868e0d2447e432f86d20cbc6b082a1053e114a2a8c37b17790b1667c8965023d0536378871b06f605440008551029a2d9a015cea9058a00aa2afcadd17060dec5c2455d87ce0f8458d4555870a0dfc5ed455395b62b7a2a8cb7106f62dca227c44f0045145e202883c8a0f1ff43f684030fe90ffe1ff883b08022012280c2c108eb11d42838ae715c90ab628082ac83fb0fdc0fe8517161623fc1bb8b088a8b37841ee43ff87fe10144054501904214022a0c57f00fd14fe1f78418873729745318a7b07362a5229ecb170c2a2c7a29ac3dd0011012e02583948a67012c1ac451b977e0dec5e043f787ee146a297c41d18f501360268c6706b114ae013801d021914a669382b683f7174c14e81fa841308241038201175d147e57b8af906ee2bd228dcb0115fa0ddc57f451784020fde1fb838506fe2f1a1fbc3f71795142658483771615141e1c2837b1725140e025804d056d113e224834f089d140641e8483104d13f602b83328997174c14e8d9f065e132a1edc5c1067d0cbe2e0851507b5026e5b28c230bf10186197879b107e1f8c030809a89ef08a448644f187a615c2274c5c90e61138e1338586899b012c65980270219132e22385c48923172c37586c90692147c2d98df686c314341b0436782721b741b381f7015602ea1cfc027027d0cbe130883e848310a4120832f097904de5348e67073e04dc01543119ec20c4222bc45718f512364bd897d12fe07ac4bc445b885e116a171c2fd05c5097e27a825f12ed122e1fd85c488ef0be4744807a889f015c15942418852235464a408b8116090215ccc4707a5022e04582d105721f1424687c085730b44045847b0f9a122c23b875b06121c8422784910571113e3ad83090b8e1f2c0c88f4b1f420d040dd8db7089e31343e480f901261efa248c3411e95122e1688753011511de039872088570c24183886083bf12b4159402d805a35ba045c08b0e8507666a78478839b294c2018a70826b35bc08381cd0045022e16887d105a2022c2f48721026a171c23b842b18f1022e16881d90e42122c09a85e9011610dc0ef408b9bb60a7404588d1060e1312245c721026a0b4405b84370bd2077e0ef87ce88ef31fc3e7446f860a0c1c459435186a204321c3c46f07de08ac1c3437186e2206a1f8c2fd060e236a124c40514b507661208721049210742f186f90da60b440ec841d00120fc46ee87c484c7098c0f9442b86120c1c42a405b838a016a1fccefd0eb107662f084070e420b441fc81d9083a178c37c86d30de61b140e2810708a20d043e88e3f07e10fe60ec841d0bc61bcc1688d430b8e0c2476e87d087e327044e1826113510e66769876286730fe419c40578b86015a0f5c48b03d50996132839884a7035c12942eb8b8e01f212ec2eb04b90ee62158c9e8133172404c40938bda024a11ec0ad047901de17e807684c3176c1f841d9826a1c820cac571190504d61dc85e1049204d40ca847b03b203bc6b58307117d076623d8813053a358428a851705aa36620cac3b9026a124405b84370bb20ee409a8491016e132c0ca82c703b237741de4195820e098421b84510bb20d0472683bc826b09241dc8135032a376c23b4487860e0bf43c74195826a09241dc80ef053a065423bc30708ed04d61dc8135049203bc6ed82c7086e17642f186f3099a0ef2163c30705fa237209ac2490ba60a742438c4d0392315409a82c689bf0c1c48444878772121c124829d032a337462681bb069a26742d585d91e361f1226ac2d10f7d133671b800884930ee412482d1086d132e18382fd11c509261dc824908f6129c03984a9860e0c243ab4249877212a42488021049112a61dc84a909960c1c045879a89970ee4243834d060e0c2442f885b1f5a2172254cf5109230ee4183830905a22152243c3070612219a1d5c4a318810c4e17f83ab015e044c18943fb8b860fec5c8442d86920d1c4004301815e0c0211fc5c3085a10ac07d82b4832b174c2138e0d047e04040ca43db8a2e0f6a1dcc577077100b6016802287730ee420742fb83420bea1dcc3b90012121c24884a8898f1344269849f053a00441728ee7034112b62e18c9f00ad12ae21d834f00450aee21484d305762e42243c48705a21f1a229c2d501f60ada1dcc00908a612ac14e83b90959030e14e85d31a46030c0e48da0895b1314248c2d1092112ae22984ab1a721c3c18f8183099e27bc2e38dff07fa0e1a1dcc477077206e439c44ab8012178445c84a3095a12c463d85ab0bb212ac21d822786d2089a256c5c709621c1c63d86bf0bb2) (q (ReplayFast.packedGroup 6 0x174c07780dd05520acc07c83551dee30f424d82830226171420f849b09a612ec1c8847b00120d5c40d884310160c8c423435786ae100440488071002017440143578b161b8430283570b921a3471b83830dd617b44f043578cd61a34220890914a60efc4474231874e08c21aac2a90ae6007c16cc54b081d0aa606e82a902020424270404f8336013a154c0dd0852168c15a8da303920d5a0b4c82706be0d7206ec2b3083a14ac1aa80e30ae6007c0fa82a9171e09ac2f28c3d1bc2126c00483a70f3e0ac40e48219021a037422f8475013e14040b48c910cc20b6222fc4f90461110e2f585ed0b5e16644f1844313cd09ae262826b1089107615981090202174c20e8c3d088e13b220ec01f098a1074004445b837603bc00f84c505d6111638386bf03110d2e00f844506821742135c80d109220743f5834b04d506de0db8e4308b3038c03d40ad815a02dc62a845702810a2e213828a88af10cc63241898b22212207bc18901ee112e08b80bc82a305446908000845f1f543f58297045d0cc626985230b860cc2222cc4b108908be3ea880d1092209c40e85dd0a1a10841174361901a212440e8361108910764068849108a03bc0d3440f893e00241a9821304c62fe2170c4d30456164c282422b89a608ac1708159096e11c453343eb82962e7a1d3c4fb05b5013e3d1880d0ed6013c41e43019b46134c18042a59b420a9407d43a1833617241cc8ab686f317242f886eb0cca1b242ce8e3b066e143c54d434d8bda17a44fd43018602361219fc5950a090cf618c8d36861305f42fc42fd86120bf443b433182662e42191c50d08850bd62f585ad0b5e2964544844314dd0b462e48844859b050c0c2c183030a17e215fc4a3077909161ff8506845b091c5bb40878662021a0b7c109057e0b52045c35718d204bc116401f803e15cc0454099897a10ea02ac34d1b7e0de200fc5d30116015414e82451ea210ec028816f0116174c02a829d048a10ec0288c4d0afa10747a881c7013207242548d9f01f206ec16685e30de60fac2f782f50d8a36fc29282d113320d2c00f42f589be0c8c48b424580aa0a7462681c7011602640e484a91b3e11dc2e98244858f11241b9833e80ab026404585d30afa015467a85f503d60bd4163847b05ce05ba17ac10700b60acc62d8162858f174c163833d08ad07ae2698523087600a400e811880ab02640f5847b09a2015419e8e1d081e350c2e382d109aa0bd43c687c712b604a413e84250dc211142c784c11dd9015604c81eb08f603bc2e3833d081e05bc26b80bd063e01520f5c08b013215f407781eb1c3a0cf429742f585a21f220f5c08b0afa03bc19e81eb08b231ea0f5c08b0afa0cf407785e118f63d6c24884068133022c2f082f50132112c1d081eb0afa204c1d3444b811615f404585e105ea026419e881301de171c63d85d50bb2234c2eb89c6874f115c2f683a6877b137422d845f01790e9e168848c8133022c2f082f501320e9c0838d6f00b60acc28185fc874f022c2be808b0bc20bd419e80ef0bc2171c30186f3080e0b443e787cb091e31fa19ec5ed09a90b964fa84f510e909be21481070595026604585e1013210ec54683a714d2128204cc08b0bc20bd4137808b0bc20bd4077825f013211ec2428db7068213542f683df067a112a12fc4290a260b9414f82a108a5026604585e105ea03bc21485c7083a350c2f186f30df61a5c362863b0d7a0ef44ad80990682174407c82d104be25f2245c5eb0bda1f7a1dec5c70de6180c2f6857487130e2425042e3821610a42454113822634246558954859b0744045400f89a6042c00785f8858f022c1de82c719ea0fc4166847b05ce129a0f5c2e3077a0b1c0f583f08aeb0b444bf44a989a63b9c08c42f58ae60a742e982f51ea2367c21d80f9097a014453284a90afa0c1c2ba44a99ea231340dd85d3053a01445328a930b49104e3cb8e090f25005e09c80170b890bd6254829d08260c3c17a8d9f01ce0ccc2e9829d00a231340dd85a510422a4a2ddc56d1905104e2548c4d0376169420782d11a861f2c3c6819112d219b44ae435b86b6104a0dbc477036e01ee62980ad00f5138627082e4846f0c1c2dd409f95d62b641c2809e815b02b411b8e8888870d2c2218e18803f007c48545d7860e3e12266c4490999058e110804702c50e6e1cd826317e514ce18385d687ab3a3c1ea44cd8a5614ca1bec49709990dce6e48b9b06fa0dca305c82306be20fa030c0611081181e49481171929174611f8450875f27dc1148920875b22e41624301875e2f8418083ac8b3b17444f2408f811e058a1dac4ff076909fe13f879f043d09c613f859d04e208722ffc29f0a9607ca2fec2af04430a840b1859b1eca023e04780a1028d07ce110828503e615aa25ec139086a0e9c25e45fb89be382448b45f38b6a206c7c887928baf0bf447345d19336240c5a68a608a5b14342968dbb0a4113de53c84f713d50f6e2e183da887b051c79e40378dd600dc6fb86c908790e8621d828d8a3201b41d0422d8a3208b213fc267051905ee0bd811f04fe05922ddc30910d116de4ca89a1066e268a280c50107ed098e2db85bb14ed08963838ecd0ba1088611282630441174653c8a611f562a0a2dfc5b70b7b36fc3a58a9a8b770d141a48a5e8b6f0d1c1a48a5488a7168c22945b58b92) (ReplayFast.packedGroup 6 0xe62178d4c806300242a58acb075900b606d8586804700b401c80231b3e03f407c8c4d038e06ec14e843b1ea2007c2e981311f66179477b811f043200c470f804b80a202da018ce551a8e30f423d800902ce01942fa83670ae214642e2841f00620c1c027804b123d013e183847b0ac61494365869d0825012e2fd890912222474480869b068a1d3a018cc3d08f600c42f585ad10561484365869d08822042018c47b03ae16d41a980090dd61b242db850107fa17ca016c0390046367c07e8c4d0392071c14e843b0ba604c408f802d012e01446a380b709ae11e2016c01f004600e47a885d3005a17d44228571042600c2016c0390046367c00f80f91ea202641b082eb1b3e03e462681bb150a0c1c17a84448047008c2e9802d041d00ee4b385868047007c016804b0376008c00482eb045e0d3429981ac8047013c02581c9007600e408380231ad60a2c7ba817b0712023a027c04b007606ec00f802d069a14cc42285c90072007c15684a100e60514112404b805a00e400f8d6f0a6609b4004403b8ba600e42fa802d003e00ec0e485710096041c02784d70af215ec2c981a8809f03e449581bb06a6084c0a2849f17a213dc1158ef10b79012e1598f6505420cc40f7403b80720adc1588d6f020603f414f879f026600ec1d382db04a60b9c1a98009196a371c029402d8072012c01685d3009e0abc028843a809f00b401c804b01fa0c4404a804f02060ac414f879f010600ee01d816081070c7c0ce80d5033e0872025c039005a0acc15b829f0542072402584dd023102062628444809f00e42e9802d03d617d426b857f0b02156402581a901d20b740818095076900b62b9804f005a007c032ce210225013e01c81eb0ba6012c07e81031b6a00b45c7804f05620a7c0f7879f007605841d38c3d0bfd00ee01d828f0439013e01c801f03760d4c00482d90bca30f46f0820d043207bc1d38161076a020404f85010f1a1f3c19084370f9a1434032404b85660adc0e48220805b00e46b781070046071422681c703920acc6348009011611ec0b1833100460d046b781bb009600b436286e1009e0f2c71483f0809f312c2d685ed0fd229fc3ec404b9086012c1ab858a809710041244039809631340e482311b3e174c01c804f06a207240e3829d0ba612e409e8560809f00e4118804b189a07240e3804f187a07ec141849a809f00e4025829d189a07246cf82c30ae6012c1188c4d0392071c254812f007308c40258c4d0392071c14e8d9f0ba60f8c027803900eb395c534404f80ea3bdc0ca40398096367c62680f90122007c11b804f003e012c14e8c4d1b3e07242cf81c702ce0f8c11881f70376174c25480390bea0a0c26982c704160dcc2248571080e0e441d28241062a0b7c082819f0a02211446b8871133627242868083068e0f02120c57b05e508c60258d9f189a071c0e4829d00f601d423b85d317ae0e5203ac29d0ba6040403a84ec82d70b2c77785c482ab0d7c296409393f222640498a8a828b098c0aa404b809605ac2b9814509ba10bc2fc83751cf23b841788478835b06b42df414582d6007c2b98ef700120514118416b82d611f20e6c79f0b66087405e84e509c505ae025829b04ea007c12085e5187a11ec2bf81cd0a560dbc07289970a560dbc07c826b0b5a110a072ccf101ca05aa135c353001209d420b80ef04d600f410c852884d7066c04f839906ba069c2488800839b012c0e684dd0bf21c3c1ba82b3031636cc73c41cd891609d40cd829b082e0a1c2e485cb0b2e09ac0e68ab2850f09d41668009082e03bc15b809107fe37fc1434241857e090214dc2750096007c11985e704830024077854b074221142628701197209040d3880c84eb012c69c870f0142387c2b584fc84d717242e5826a84db0bac117834d06f109ae76f888e848327e444c8a8b06522722118c0ef14be2a5c4fb8897151208ac09483930aad08be54b89f7138a2d4c490422b875e2a5a0a2c9ef01de0de2097c01f02270d4c0048a650932105c1cd404b8096174c107822f022604bc532801f01f20d82097c22f028a044c02584290626040408482ff005204bc7a34113845e0514025822b08da127c26985d3192a044c17085f4845f0514025822f1dee30f4118849b1b460a6c64e82408463134c118422f828a012c00f834d04d609dc117426b828a012c115846d0602127a117ca65045e21120a2c04b0ba60514107cef71f45051600f826c81bb12443e64059856a016414f879f0a9609d2025c0dd0552007c2b9838b01ba0514157829f05420aa4086803d0ae616cc2e985c10096048c00f826b187a3784004849b0f3e02f426c820f0a021f143e387cf00ba1f320a2c2a901ba007c2b9814507170fec71082d8828b0aa40a282b71c42116a0a2c0dd028a15cc15482a102460a7c3cf82b70122116c2f28c3d1bc208641a98009074e117c1aa42a981ba0a8414f85c308a6037414f82a91dee30f424b838b055e0424138c29500de09c214ac0a1014a0a521c5c2a9187a125c0cd80dd053e1e7c23d80091dee179420b8de1028a0a8409182b70376024410c83ff06aa0d041ab858b050f066c14383eb0ed10d5e37086e30d8a1a04292860b07150d560a685010eb50c8e17e8b510e010aa615480dd055e04242b985fe8553007c26280ef056e06ec168844481bb)))) (q (q (ReplayFast.packedGroup 6 0x181c18d4023804e008c00f802c8047001c00d8577003e14cc01184c5021200ac3d1884f0b8204ac19782270012211422485c90e9a1fac38086ef07221b3c3478383101a0a34127884c804f006c003801f1c3a15f43d18533108a0bac029884c8047009c00f8023005b1314299802c8047006c00385771a721c3c0c385a10306008c150818b06d214dc2a180fb043d008e00385d3056a071c0e48022804f006c003801f1c3a15dc01080270956016c1458503011e3dd2013c533004e21347a5834115d900d669c84cf03061c3a015c01b000e174c213810102123cb417d402383da00aa00dc0071ce2007c003801b0afa0d3429980230d4a2114532803389220022013c897153224841158a9113ee27140c8827d00ed008e00d8033004e006c13b85d3004e10a401a81b500360404084826f004604ac12c8380806b009c12f8006804f007c00d8027004221343528f1914ca211478d8008804f006c0138033894201ca013c01f00360084262884d05fa21142e487010d4617c433287a30fd608a44198b4d007e26fc66589ac804315f4003401b80360084255833b000e006c01084ab05d6007c2be834d0a6608bc352884d1e32143c01387d50be219945a682971f52244a013c01f0fd50086003857d003e0084175833b0f46009c3f582970fa90086003857d0576007c11c8533108a172401083411236040408487a300460a44013c533069a17c4332884d0fd608a401f82e88047001c0d085d305f617140e381e880433d2c426401b800e15dc2e9857d1f45001e2e9801b000e387c010843b00460a7402540238036008401180071c3e10ec00e802700523bdc2e985e5187a002409b8d9719ea072c2738dc9067a028c0ce8c3b00de10f40e683cf042e010a010c5d30066006c003829d189a071c6cf81c9012e1714285803701f206ec77b8e1f0046179461e80350012085c10c80c308f60ce464d803908f2048401084c1061e066c02183fd007a13cc35b86c10d8a19c402a85210e7a0e6402b895d121100f60cd804307fa10ac01e8fd312d217ac3708a87182e245201ec82b0b1a29c201bc01b0bce001a019c01b000e179c61e80370a56038c26680f90bca002477b8e1f0046174c072879f006606ec0e482af043204341ca804f1a7a10cc2858479187a11ec01e404380ea0c8404f403d898203bc2b483fd007a0a647e98842807b03bc2c586e10dd218ec33589690d7a0e6441584f305ca382463e888c8067006c0038c3d0bce00dc071879f01ca14ac2668e1f0336002477b8d3d0a5200f42d9821d017a00cc2808e87013d00de00d80071c3e30f40cd847b0bca179c0048ef7056e06ec0e4820d0432010c0e584dd09ce11a46e482cd067a028c61d808d06aa0d042da89ef01de018442180371035018662583991d6620d2021c2b70392006c0038c3d0046174c1468121059a03ec2cd843301ee1712003c01b0086367c62681c9038e0a7401185d31f663bdc01a808118aa34dc6b980e70666063472a800704b611dc21a85f7096d015e53a873d151d001e08e83b7000e0f4a021c0230086006c2e985e51dee30f46f08009089e365c67a81cb00ae040c07e814f09360e9c27c813318be058421d806f079e0f2401483db0f3e0ac428082170f1a1f4c13e807480af006c0118043187a113c15982a109360e9c099815e8087006c61e80570936006c0408ef70396015c61e80230ba6134c27c806106fa0d44295804305710186040801b1dee072c26989ef187a03bc02b847b00120adc0dd85a900c1015e00d8c3d1dee020401185d31ce6020c0808109099a111c02b81c7055e07940b58e55052a023478783d280af006c0418109004639cc77b82b1053e015c12c82708107077c011407591fe01b62aa850880730a742e98457070e00e40e380fb00ea02b201cc29d0ba63684102852b00721162010c1211cd6039c6fa81408037006c036801f0102008c010884480db007c11b808100360a74168806501060ac2032c5e91099006e011801b014e01b415b810300c901b603682eb0102007c299834d010706ec222408183a2008a036c0230956006a02cc0290665006e00d85d30c82008a029ce130fd500fe2628751064604a443840319122224c6de8894805b21141d680088037008c00f85d3005a00c400d81bb038e072401f82590256013a01fc2eb01de020200dc031005a007c077801b0012152c25188b915960eb4422401b9a721c3c05084fd0a9601bc00d827e806300b400f80ef1c3a08cc213854b098a0e8438386bf006206ec0c440318ba60adc0848285036607ca016c01f01de00b4422803f093a2994018403f805a03bc011803f0376071c029825905aa09da029c01f108a17242628fd30696143407c835d012500fe00f802d056e00fc1378bf5033600242a584a1055a014c0b48c06807f00b400f88450f4603bc262896b0dc2213c0048517182d00b600f80ef005a00242a58213093e2b2c1628844805b008c2e98059038e00fc12c82e309a610a416a8d85073a11441e2802d12a900fe02c81c70046007c004854b007e020c08082d502de213c3d1834f00da0dcc13e808b07ba180410a8be317be0ddc1b5408b89f202f2041c23f095a020a01fc0a1007e13f2041c3b9024a050c11a405980b20424032c5ff0561014e2a584a1055a2eb2027c12104b2) (q (ReplayFast.packedGroup 6 0x432018c1fd0e7d00be00785830b0a008c27784d30afa255408e81590bca151c01783fb00623b9c08382b301b500be00780230b0a255408e858309a615f40ac8523027204ca013c0d501b22552011c00f09a617e40c184bb01260d8c2bb8cab0b9e0f1a007c4d3005e25541f785f9001e105409d818300ad003e09284ef005e134c4b389550bf20fbc01d8023023a0ff4007807f019a17942a6800700a609340138001059210c2013c0531c920dc45c380390c79008e0c183031955003e269802f12aa356401380590ae6003c0388023021e0404008402380463252038c02709a635640388429020d01c602c810b004e0fec03885cf0b8901c602c84d3096e156c6cb802f12aa082c03885810ae61bfc0424059805e255426980591e02102c084858680b300bc4aa83ef02b200bc26985f90212060c16f8586804f134c2fc8027030604e405e4027805e25541f7810909a617e402b802701fe028426984bb005e04244aa83ef00ae009c1d18dc080af134c2b98f0102b100be269802f00ae055c25d83f50155015e017812500ab134c6ac84ef0126041c05e402f89a600bc09285cf03ce13bc2bc8e1f0bf2378427f8171016600240678c6300b100be19a805709a613ac0be8055014a02d40cb80d7019e032405083fb1dce047c09285cf09de387c6f0803b0012031c2a7800f02160d4c2e283dd00ea11d4041854d1b3e07d401782ef0aca12ea017c175094a00bc25a825100f202742ae83e10abe2d845838243170d027612884c90d561abc318809d04aa2e8406880e116fd01e60ba83e708ba13247ea86ad04aa19e4583817906fe2c0a017c0790752132435686ab0d5e1834344809d04ae09541fb80d1160e2ba408d802f17aa0314582405582fa134c0b8827307ea015418c40858a96088c3a4405781aa0cd46ef80b302fa134c1fa80559d060662029c12d0f7a17943da812d0f7a014c3dd854901b5014e09687bd0b9e01540298cf500ad015609687bd187a1ecc09687bd0b12172423d81130292044405f84930f5609143d487af00aa021473d84c1098639dc3d84085868e1adc35c86bb0d8a1a3434086050a4a0f0c1c78f3901090446089847b0f6604b43de85cf0f5a044403181810f55044e3d487b307f211ec20284670f1502fe2dd80578f7206e43c5405380a61edc73980570225014e3d481250a4e1eac05f87bb068e014c3d881731c65014e70f84ef0f5e014c3d640bf8f6e10043da8347008100c60188cf680d301a405f835f101d0436039873e807f00fc08641318b92312c37782ab03761a7470d412f8bca1e22096c5e1024904ae16487ce8177058405d85b882531794092c0111d15030e66180c281f703ec3e941198822320202bc7ad0afa1ee43d48eb10f66387c02b87ae82231e9c1dd8110822715dc3dd40538daa014a088c32b0bda1eb43d484910f69036e6fe80da821b1e6c3da81bd0f0102ae055810989a6259a083c10f021a012462641058c020f4a081c5cf04b5040604585e4810310a404040fd8f8e0b3c3bd406980d21fba07dc2c90f7503de224893a80ef01dc11640e99bae0572071c10703bd036e3d282cf0edd034656a8b5b06fe2d7a061c16502c2039c08840ad822e02b42fc403d807a1d1a05ccc49173610341e840a18146028418c40ad830e112a046c3d302be023204fc5371bc1026617682a6812f0bb46e8409585ee06aa049c17d02fe17e2048c28104f21e82047c12d1d75021e38d808706fe1bc200cc0250032074a045c0070a99021e0a58b9f02962d3c5b540838b6214f41bf838517d902061d18c2880fb1df403dc2d30f610186030877480ab1e9c1dd805480ef0004123824b16f901ce039820907ca2bc2039c20303f2081c57d403f807e1db40e0878a80df157c2a9406583860552030c4910692004a029c34900a5016e1a381e3066d00d6286803480b30af41a983dc80af108423f8f1a80ab17b40f0405386be176c5c6869b0da6068a027c50d03b901160228608802716b42d78013034a10fa025cbb917760dfc28f403f8386307a01ec0071d1500e62168566806f034c20c40358b92306a00fc01f1a0d00c61cf83e8805b05840b280e7124d00ae73a8e54804f356c2824023995604fa010c2f70365007e00385d31a25006e2c08540802f001c09a4011800e1d1c16b800707e500360df8fd2800f001c73885d3000e006c14e80111362003421d801e801b174c003801b053a00444d884dd001a0be405c8e78801b00442e9801b053a10bc2e284dd000e24a409e8023002e00341d5401f8022009c00d829d0ba6001c4d881b70a2603a4199401789ae0762008c00700360a742e98027002203440818131003e357c09c8017062a02dc2578480803f174c00d8007053a009c00880d10b8a03f408380870872008400d80b70ba6006c14e80071caa00a409885770bea30842be8c530ae2056c08e83d28023007c11b802700560044016807d01c603e400d829d0042019462981270be21bbc31f869d006216ac0a9402d800e131c00d401180360a740038011020211ca015c027000e006c14e85d3005614ac0718c430b8a144c03d402b8ba6001c00d829d004e0424080805905f5009e6cf801a8047006c6d081c9038e001c0fd85150549006e0038e7100350036084800c8037006c0118035077a128c26e8007065e) (ReplayFast.packedGroup 6 0x6e661806b07aa0f62002c5e5000614140078007187a016c24b849500a2151c0108549013e053c2fc8003001217ac0068265000a00b466180cf012605c400d83f509e2343a016c47b0a0211bc06e400599fa087403a8ae28007001402c800f000630f424a8497001a366c621810f09f2259c2fc84ff062e343c05d811d005e38940244005800630f424b800d021e13e427f800501ce02ec0254005801a043c2fc800f1f3200b2001c005187a000c27f816500b201f2002cc3d09f2000c2fc8967000a0f340254037801a30f4029847b001e001c02d81930d361b2438988bc800b001408e4003825230f427c83ef09fe0cfc02885470076000c03980368007000c0068c3d092e13fc24a809f012a01442a38009001e0084029821d008a0064045814d0eae1d943b1804d0ebd02560288c3d09f213fc19f83ef092e151c1a98073007502462a38de08117003c0c28165028102161ee854700a1016e24b805a81030204041c3dd0a8e008410e40819ce2378203ec0cd0a7d004670f8011036200242a6854480f717ac41283df122100d62f5875f084a00d202ece3f123a098448840358eb61d7c3b187650526177c01a402b80ba00aa010c05d004101e602e816c80470174011407580ba0252039c05d19e901c602e846280db0174691406780ba06ca032c05d0355012e02e85f4809301742e2401f80ba3c8c00f400790560124003403d9dee0142003c04b007a07fc003889c80c7034c1f78e2280c30d24004405d8b9e049202dc00d0a390086010879e80af39c4028402b801a00ac1d8405180a2012e006805303ea37f2024c00d00960122026c5db00c9012e77b807c80930124418800d00f620440048eb11052014470f8e71103e01744164049804a20c43cb827d009239cc4144049801210140e1858f0dc21b1403c8dbf105e15f44164027879e05840b280e701ed009600680528047003401140178096147c1c285508027028c667401189b60c244b1400d804a004c00b80110ba6003470f8e73001e0254003832d0811009600980170092003400880071ce6179401385d3072a14c42a64017800e004c65f8071004e0a2402b4013856e00440068e730bca009c00381bb18a2005c004828901220134012400d800e014400380270512016c008807100c61794040806d0012001c0138075001a17b4202847b000e0a0416780610f9a105c2e480131d1a1f14071875a80b70044033807100c61794040807300da0024003802700ea101402d847b0ba60a742658d9f09361d1429b81fd082e096c08380eb08f2130427986bb0c0a0a042c7407180e20042040c00718a232fc15b40758f0e0b3c3e9406180c22c32038c007022a1792036c0a900cf00442f280270115018e61e801080b7004461e80ad01ca367a02bc07300ad01662ca85e4804f08ec0084025987a04a470f8007004a009c02c8bb3176e0dec5da8cc700e6005a02cc00700b201d402d806197860804028405b8a760c9a02cce1f000e005c100832d185a045428d4027804a387c0038b0d15e613e4587832d00ce30b409188bb01f9009670f809f00d900561af80088027101471c8e34801b016400687e1090e004c2e58e730fb5004e004800d0fc2003c24580130fb61c1c34c800d0fc2016470f87dd18ae1f8a009c00d0fc239cc02c400d80c6005400687e9002612c40f08008802b016c077401380b603bc3f1800d0fd2172400480130fb207842b6800900b6122c090857d0fba02e43f2848300ba0d7c3ed8ac7002a020401287bf022e1e7c55682c11581004e004800d0fd2172402d83b3068e009c35d86eb0916004c3ed8015072e0d6a006c0591dee016c07785770fca15cc3f38511096201443f1800d0f1d016e03087e70ae6018c3f4805b0f1e01c43ec848704fa100c188848a80e3018404187e680b71f7400480710fca01843f380830fb2016c3f1408395020162038c0610afa1f9a030c06100e21f92031c5c90fc501863f180610fd21e3c03c86c50dc2018c00440799c161d8402880070386014a031c40500b2163c13d806280e301e403887dc80f3020c3ef80590fc601e43ec80f50bce1f6a041c52700e21f7453484dd1b6605da038c7e300e21f6403cc78f03723e9c3f480a700a501c602d800880c739c4028406198d6016626a87ea80af001c02840398072392202ac07300a31cfc00bc0590ee201443c080550b92005c3c285e90be21db405b8665169a1dca00bc1d1002d0146038805901c6005e00b800f0efa17ac03040178eee1dfc02b80510f0e01643c08c3d08f6018c00b877880c31e0402a8059002e020c3bc405180ae0184053805118d61e0a030c5e9064a1e12028c7810eee0154028405980b21de402a878100f21dfc3ba848900c1020e060813080f30164038c7790eea1e0402a800f0efa17ac1a484e907be1e142be878280b31d0c3c4875500b204bc2a680710bd215f43c240718f021e1c3ba85c90bce1dec0388e730efd01c6241830c80b31dc43ba85e718d61dec3c1835f1ce62dbc04d8de103363a145c482c11749015e096878880ab0c1c3b64051834e1dd2018c0f3013100be0c18096804f181471440239cea0142007c125001e160c70f85cf005e02ac1fd80ed0b0a008c03f80cf09a617e40d7802709de015425985cf0bca367c29c85471c06002421a80311d4a))) (q (q (ReplayFast.packedGroup 5 0x2e021812b0049001600780510036010c0058005002e007c022402d801a00ae0108040804f00040068ee507de02f475d841b007e028c04480a1004e00ac01a802d007203a2023c00d01f5008607d805300423cca022c41b06ca09a2000c0010249010600d8125187a049400680510252151c02982c90f9e03ec45e804100721f1c00a83050b9a11ec24b8f331bc22b140ed40418f8a01840204005815e029405883ed000900260a886f100121c6a021c057024900160c78004807f0f5c20b403b817a00ec68080de807b00ac002c00b000900ee7dd80de8073179c0924037892a049201ac3ed01bd00261bd8008805f12940a1402d894a051a003c4bf000d00ae1d18006805310bc0034027803634da000c001020500862028008803b30f4092401b807a049200bc0670f3d004626e8006801f0004092400b8852001a002c4b7000d000e03c8d3c800330f40048003000a13ec00b80010016010c2f28c3d000a125468d801d005237240058001012214ec0e780548017000400b8003187a002424a800f000e17ac00680510252053c1088091005a016a000c5e5003630f46288cc308f6003c00385eb001a014c185800101f2075402d4001801a30f4029830b0022005c00284fb0982125c007800700020574093800b00b500060298009004200041a1842d03862dea010c0390075006e61e85e50022002424a849708f601442a3879b0f261e543ce8563009d005e61e8011092e0d4a008cc3d000a13ec0018009092e003c006801b0146004408780170682345c3818619047a0b3404380370ead005e008801b04ce028c61e84970006001427d84d909b6002424a800f001a005c09d83d907a218040178c490a6a0214041854c802f099c051856d047a0b34015800d021e002408283d3011a00bc00e836d010600fc00b40118036099c0518c3d092e000c00284fb00121254007800d0042012c2b780c30022009c1e98081005f01d46064027801a030c0048c49079225340414021987a001427d800d004e012a00dcc3d092e000c00284fb09b2136c007800d00fe006c01080271a1d008604483d302ca04646cd856d188d006e61e84970006001426d84d900fe13ec2608009092a11ec0078007001a179402880910a8e1524010805f1986086c628806b003615b402d8d37084600bc08283911b1e392478d8cc4805f108c429810f00120d04036819304ba1a6c34a86c90d061b4c350838d005e01a403b402f80f6017463a8922804300340878009000e00bc1a08c390282014c0108035010e011c06583590e0a087201dc053000e17ac7248b25170d00be006810f00de053c71680210a01) (ReplayFast.packedGroup 3 0x6000800d000a00e47e280528003006c00780030bd6002c00a800d1afe006c02084170002011c4298dfe8017003c00d802d0006003c094801b0016010c028801d001a105c772801300c60fbc01d80bd06320cf41b28ebb08361184011856d019a005c10e81bb00ca3a940f880110032009a008c00d077617ac017831d0b4e1d8a001c043001e007424d801d001a00a400885f908f236cc19c80710006001c1518030802b003401040058036003c006802b0016005422a801b0086003c00e83fd082e004c00283ef0b0e126c00e847b001a00f40298f33098603c2002c00f00363b9422a8035000a003c22a849b0039)) (q (ReplayFast.packedGroup 2 0x11ac01c8005023e30e4016808f193624a40068053000603340ae8009001d000e006801d002200dc029800100720014016801312521194234847b031e001c2f582c90005001600e80050023026c000400f85921d6a005c001003a00345fb803700563b9468e8c2e800b00dc772802c80071f343e283050065) (ReplayFast.packedGroup 0 0x1b003a004401b800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22746 : (runProg 6 (evenMask 217) (s22746,get4 s22746 0) p22746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h52 h54 h64 h69 h76 h86 h91 h94 h100 h110 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4849 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z978 28),(R Z5655 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2042,Z7823,Z2042,Z2042⟩,Z3326⟩,⟨⟨Z247,(R Z4995 u100 100),Z247,Z247⟩,⟨(R u32 Z1200 32),Z5800,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2245,Z3654⟩,⟨⟨Z476,(R (R Z5262 u86 86) u114 114),Z476,Z476⟩,⟨(R u62 Z1509 62),Z6813,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2501 u110 110) u128 128),Z3873⟩,⟨⟨(R u71 Z742 71),(R (R Z5443 u91 91) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z7145,Z1827,Z1827⟩,(R u127 (R u119 Z2866 119) 127),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4869 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1020 u92 92),(R Z5675 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u57 Z2086 57),Z3386⟩,⟨⟨(R u71 Z320 71),(R Z5128 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),Z6031,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2293 u76 76) u100 100),Z3716⟩,⟨⟨(R Z541 u76 76),(R (R Z5301 u86 86) u114 114),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6867 u52 52),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2582 u52 52) u54 54),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5467 u91 91) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z7336,Z1903,Z1903⟩,(R Z2930 u128 128),(R (R (R Z4781 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z5695 u100 100) u114 114),Z1078,Z1078⟩,(R Z2159 u46 46),Z3470⟩,⟨⟨(R u7 Z342 7),(R Z5205 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1349 28),Z6423,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2401,Z3764⟩,⟨⟨(R Z647 u69 69),(R Z5353 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,Z6897,Z1712,Z1712⟩,Z2655,(R Z4469 u100 100)⟩,⟨⟨Z879,(R (R Z5494 u91 91) u114 114),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),Z7581,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4930 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),Z5748,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2216,Z3581⟩,⟨⟨(R u1 Z392 1),(R (R Z5229 u86 86) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6753,Z1461,Z1461⟩,(R u127 Z2441 127),Z3827⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5382,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,(R u119 Z2757 119),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z940,Z5532,Z940,Z940⟩,⟨(R u7 Z1986 7),Z7713,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4854 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z987 28),(R Z5659 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2053,Z7834,Z2053,Z2053⟩,Z3341⟩,⟨⟨Z288,(R Z4999 u100 100),Z288,Z288⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5826 u114 114),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,Z2253,Z3663⟩,⟨⟨Z486,(R (R Z5271 u86 86) u114 114),Z486,Z486⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6831,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2506 u110 110) u128 128),Z3877⟩,⟨⟨(R u71 Z749 71),(R (R Z5447 u91 91) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,Z7195,Z1836,Z1836⟩,Z2878,(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4876 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5681 u100 100) u114 114),Z1032,Z1032⟩,(R u121 Z2115 121),Z3425⟩,⟨⟨(R u71 Z328 71),(R Z5133 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z6115,Z1288,Z1288⟩,Z2313,Z3739⟩,⟨⟨Z609,(R Z5316 u91 91),Z609,Z609⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2629,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5475 u91 91) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u69 69),Z7463,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2939 57),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4896 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1087,(R Z5700 u100 100),Z1087,Z1087⟩,Z2177,Z3501⟩,⟨⟨(R u71 Z362 71),(R (R Z5211 u86 86) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6666 u52 52),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2425 u63 63),Z3780⟩,⟨⟨Z652,(R (R Z5357 u100 100) u114 114),Z652,Z652⟩,⟨Z1726,Z6923,Z1726,Z1726⟩,Z2710,Z4514⟩,⟨⟨Z904,(R Z5501 u91 91),Z904,Z904⟩,⟨Z1960,Z7607,Z1960,Z1960⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4805 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4935 u86 86),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),Z5759,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2222,Z3613⟩,⟨⟨(R u65 Z421 65),(R (R Z5247 u86 86) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,Z6764,Z1472,Z1472⟩,Z2449,Z3831⟩,⟨⟨(R u7 Z710 7),(R Z5391 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z7061,Z1805,Z1805⟩,(R Z2770 u125 125),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z947,Z5544,Z947,Z947⟩,⟨(R u71 Z2007 71),Z7798,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4823 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4860 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R (R Z5666 u100 100) u114 114),Z1003,Z1003⟩,Z2071,Z3357⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z5019,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1235,(R Z5841 u114 114),Z1235,Z1235⟩,Z2269,Z3689⟩,⟨⟨(R Z490 u76 76),(R (R Z5279 u86 86) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 Z1554 32),Z6856,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 Z2518 57),(R Z3927 u100 100)⟩,⟨⟨(R u32 Z774 32),(R (R Z5451 u91 91) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1871,Z7267,Z1871,Z1871⟩,(R u119 Z2905 119),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4880 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,(R Z5685 u100 100),Z1060,Z1060⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨(R u71 Z332 71),(R Z5151 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6295,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2334,Z3756⟩,⟨⟨Z628,(R Z5320 u91 91),Z628,Z628⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2640 119),(R Z4218 u86 86)⟩,⟨⟨(R u65 Z851 65),(R (R Z5482 u91 91) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u69 69),Z7494,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2944 57),(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4909 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u54 54),Z5708,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2187 u110 110),Z3517⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5216 u86 86) u91 91) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6715,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2429,Z3786⟩,⟨⟨Z663,(R Z5361 u100 100),Z663,Z663⟩,⟨Z1756,Z6935,Z1756,Z1756⟩,Z2738,Z4714⟩,⟨⟨(R Z914 u114 114),(R Z5523 u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1971 u110 110),Z7663,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4809 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4964 u91 91),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5768 u114 114),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R Z2236 u123 123),Z3619⟩,⟨⟨(R u65 Z428 65),(R (R Z5251 u86 86) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z6793,Z1490,Z1490⟩,Z2472,Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5405 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u100 100),Z7074,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2821 u86 86) u114 114),(R (R (R Z4753 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z968 u91 91),Z5563,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u71 Z2016 71),(R Z7806 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R (R Z4840 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4864 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1012,(R Z5670 u100 100),Z1012,Z1012⟩,(R Z2079 u100 100),Z3375⟩,⟨⟨(R u7 Z315 7),Z5049,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1253 57),(R Z5860 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2289 u100 100),Z3710⟩,⟨⟨(R Z517 u12 12),(R Z5288 u86 86),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6861 u52 52),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u121 Z2550 121),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5459 u91 91),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1897,Z7298,Z1897,Z1897⟩,(R u119 Z2914 119),(R (R (R Z4777 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4885 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1073 u69 69) u86 86),(R Z5690 u100 100),(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,Z2131,Z3449⟩,⟨⟨(R u7 Z336 7),(R Z5199 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1342 28),Z6351,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R (R Z2344 u110 110) u125 125),Z3760⟩,⟨⟨Z635,(R Z5324 u91 91),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6893,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u119 Z2646 119),(R Z4266 u100 100)⟩,⟨⟨Z859,(R (R Z5488 u91 91) u114 114),Z859,Z859⟩,⟨Z1931,Z7539,Z1931,Z1931⟩,(R u121 Z2951 121),(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4925 u86 86) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5730,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2200,Z3534⟩,⟨⟨(R u71 Z370 71),(R (R Z5223 u86 86) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6733,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,(R u127 Z2435 127),Z3805⟩,⟨⟨Z680,Z5375,Z680,Z680⟩,⟨(R (R Z1762 u100 100) u114 114),Z6941,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u119 Z2746 119),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z926,(R Z5527 u100 100),Z926,Z926⟩,⟨(R Z1976 u110 110),(R Z7680 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3022 57),(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4991 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u32 Z1193 32),Z5784,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2241 u123 123),Z3645⟩,⟨⟨Z440,(R (R Z5255 u86 86) u100 100),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),Z6801,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2485,Z3862⟩,⟨⟨(R u71 Z733 71),(R Z5420 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1820,Z7084,Z1820,Z1820⟩,(R u127 (R u119 Z2859 119) 127),(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5579,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7813 u52 52),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R (R Z4844 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4850 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),(R Z5656 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,Z7824,Z2044,Z2044⟩,Z3331⟩,⟨⟨Z267,(R (R Z4996 u100 100) u114 114),Z267,Z267⟩,⟨Z1205,Z5812,Z1205,Z1205⟩,Z2247,Z3656⟩,⟨⟨Z483,(R Z5266 u86 86),Z483,Z483⟩,⟨(R u62 Z1510 62),Z6821,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2503 u110 110) u128 128),Z3874⟩,⟨⟨(R u71 Z745 71),(R (R Z5444 u91 91) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z7147,Z1829,Z1829⟩,(R u127 (R u119 Z2868 119) 127),(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1021 u92 92),(R Z5676 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u57 Z2089 57),Z3388⟩,⟨⟨(R u71 Z321 71),(R Z5129 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z6041,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2294 u76 76) u100 100),Z3733⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5303 u86 86),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6874,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2585 u54 54),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5468 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z7375 u52 52),Z1905,Z1905⟩,(R u57 Z2935 57),(R (R (R Z4782 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5696 u100 100) u114 114),Z1079,Z1079⟩,(R Z2161 u46 46),Z3489⟩,⟨⟨(R u7 Z343 7),(R Z5206 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1352,(R Z6622 u52 52),Z1352,Z1352⟩,Z2402,Z3775⟩,⟨⟨(R Z649 u69 69),(R Z5354 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1720,Z6898,Z1720,Z1720⟩,(R u119 Z2658 119),(R Z4470 u100 100)⟩,⟨⟨Z882,(R (R Z5495 u91 91) u114 114),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z7583,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4931 u86 86) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),Z5750,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2217,Z3589⟩,⟨⟨(R u1 Z398 1),(R Z5231 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z6756,Z1464,Z1464⟩,(R u127 Z2443 127),Z3828⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5386,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1788,(R Z7029 u52 52),Z1788,Z1788⟩,(R u119 Z2758 119),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨Z941,Z5534,Z941,Z941⟩,⟨(R u7 Z1990 7),(R Z7716 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3092 u52 52) u64 64),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4856 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z997,(R Z5661 u100 100),Z997,Z997⟩,Z2058,Z3351⟩,⟨⟨Z291,(R Z5000 u100 100),Z291,Z291⟩,⟨(R Z1231 u86 86),Z5830,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2254,Z3670⟩,⟨⟨(R Z487 u76 76),(R Z5272 u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u62 Z1518 62),Z6832,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2507,Z3878⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5448 u91 91) u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1839 u52 52),Z7222,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R Z4768 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4877 u12 12) u76 76) u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1044,(R Z5682 u100 100),Z1044,Z1044⟩,(R u121 Z2117 121),Z3427⟩,⟨⟨(R u71 Z329 71),(R Z5134 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1289 28),Z6179,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R Z2316 u46 46),Z3752⟩,⟨⟨Z620,(R Z5317 u91 91),Z620,Z620⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2633,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5476 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u69 69),Z7469,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2940 57),(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4898 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5702 u100 100),Z1088,Z1088⟩,(R Z2183 u110 110),Z3503⟩,⟨⟨(R u71 Z363 71),(R (R Z5212 u86 86) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1396 28),(R Z6695 u52 52),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2426 u63 63),Z3782⟩,⟨⟨Z653,(R Z5358 u100 100),Z653,Z653⟩,⟨Z1729,Z6924,Z1729,Z1729⟩,(R (R Z2713 u100 100) u114 114),(R Z4530 u114 114)⟩,⟨⟨(R Z911 u86 86),(R Z5504 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1962,Z7613,Z1962,Z1962⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4806 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z179,(R Z4940 u100 100),Z179,Z179⟩,⟨(R u71 Z1169 71),(R Z5762 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2224,Z3614⟩,⟨⟨(R u65 Z422 65),(R (R Z5248 u86 86) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1484,Z6785,Z1484,Z1484⟩,Z2454,Z3833⟩,⟨⟨(R u7 Z714 7),Z5393,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1808,Z7063,Z1808,Z1808⟩,(R u126 Z2800 126),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z964 u91 91),Z5549,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u71 Z2010 71),Z7799,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4824 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4861 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,(R Z5667 u100 100),Z1006,Z1006⟩,Z2072,Z3359⟩,⟨⟨(R u7 Z306 7),Z5027,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),Z5848,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2271,Z3691⟩,⟨⟨(R Z492 u76 76),(R Z5283 u86 86),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1579 u63 63),Z6858,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2544 121),(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R (R Z5452 u91 91) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,Z7273,Z1879,Z1879⟩,(R u119 Z2907 119),(R (R (R Z4774 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4881 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,(R (R Z5687 u100 100) u114 114),Z1067,Z1067⟩,(R u121 Z2125 121),Z3445⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5193 u86 86) u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6329,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2336,Z3757⟩,⟨⟨Z629,(R (R Z5321 u91 91) u114 114),Z629,Z629⟩,⟨(R u65 Z1695 65),Z6889,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2642,(R Z4246 u86 86)⟩,⟨⟨(R u65 Z853 65),(R Z5484 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z7514,Z1924,Z1924⟩,(R u57 Z2945 57),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4921 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5711 u114 114),Z1129,Z1129⟩,(R Z2188 u110 110),Z3519⟩,⟨⟨(R u71 Z367 71),(R (R Z5217 u86 86) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6716,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u127 Z2430 127),Z3789⟩,⟨⟨(R Z675 u46 46),Z5365,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6937,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R Z2740 u54 54) u55 55),Z4722⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z5524 u100 100),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R Z1972 u110 110),(R Z7665 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4810 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4967 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5772,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R Z2238 u123 123),Z3620⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5252 u86 86) u100 100) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6795,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3859⟩,⟨⟨(R u7 Z722 7),Z5410,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u100 100),Z7075,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u127 (R u119 Z2853 119) 127),(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R Z969 u91 91),Z5564,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),Z7808,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126),(R (R (R Z4841 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4865 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1015,(R Z5672 u100 100),Z1015,Z1015⟩,(R Z2081 u100 100),Z3382⟩,⟨⟨(R u7 Z316 7),(R Z5076 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1254 57),Z5864,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2290 u76 76) u100 100),Z3712⟩,⟨⟨(R Z518 u12 12),(R Z5290 u86 86),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6864,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2551 121),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5462 u91 91),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1898,Z7299,Z1898,Z1898⟩,Z2916,(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4886 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u86 86),(R Z5691 u100 100),(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,Z2138,Z3452⟩,⟨⟨(R u7 Z339 7),(R Z5200 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),Z6375,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2345 u110 110) u125 125),Z3761⟩,⟨⟨Z641,(R Z5325 u91 91),Z641,Z641⟩,⟨(R u65 Z1703 65),Z6894,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2649,Z4274⟩,⟨⟨Z864,(R Z5489 u91 91),Z864,Z864⟩,⟨Z1937,Z7541,Z1937,Z1937⟩,(R u121 Z2952 121),(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4926 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5732 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2206,Z3550⟩,⟨⟨Z386,(R Z5224 u86 86),Z386,Z386⟩,⟨Z1447,Z6740,Z1447,Z1447⟩,(R u127 Z2437 127),Z3806⟩,⟨⟨Z683,Z5378,Z683,Z683⟩,⟨(R (R Z1764 u100 100) u114 114),Z6975,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u119 Z2748 119),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨Z928,(R Z5528 u100 100),Z928,Z928⟩,⟨Z1977,Z7705,Z1977,Z1977⟩,(R u57 Z3032 57),(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4992 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,Z5786,Z1195,Z1195⟩,Z2242,Z3647⟩,⟨⟨Z459,(R (R Z5256 u86 86) u100 100),Z459,Z459⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2487,Z3863⟩,⟨⟨(R u71 Z736 71),(R Z5421 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1822,Z7087,Z1822,Z1822⟩,(R u127 (R u119 Z2860 119) 127),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z973,Z5582,Z973,Z973⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7815 u52 52),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3318,(R (R (R Z4845 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4852 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z5657 u100 100) u114 114),Z982,Z982⟩,⟨Z2047,(R Z7825 u52 52),Z2047,Z2047⟩,Z3335⟩,⟨⟨Z268,(R Z4997 u100 100),Z268,Z268⟩,⟨Z1227,Z5819,Z1227,Z1227⟩,Z2248,Z3658⟩,⟨⟨Z484,(R Z5268 u86 86),Z484,Z484⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6823,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R (R Z2504 u110 110) u128 128),Z3875⟩,⟨⟨(R u71 Z746 71),(R (R Z5445 u91 91) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z7153,Z1831,Z1831⟩,(R u127 (R u119 Z2869 119) 127),(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4871 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1022 u92 92),(R Z5678 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u57 Z2095 57),Z3390⟩,⟨⟨(R u71 Z322 71),(R Z5130 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z6043,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2295,Z3737⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5308 u86 86),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1659,Z6875,Z1659,Z1659⟩,(R (R Z2586 u52 52) u54 54),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5469 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,Z7416,Z1908,Z1908⟩,(R u57 Z2936 57),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1081,(R Z5698 u100 100),Z1081,Z1081⟩,(R Z2162 u46 46),Z3498⟩,⟨⟨(R u7 Z344 7),(R (R Z5208 u86 86) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6635,Z1358,Z1358⟩,Z2408,Z3776⟩,⟨⟨(R Z650 u69 69),(R Z5355 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1723,(R Z6899 u52 52),Z1723,Z1723⟩,Z2697,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z885,(R (R Z5497 u91 91) u114 114),Z885,Z885⟩,⟨Z1951,Z7600,Z1951,Z1951⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z164,(R Z4932 u86 86),Z164,Z164⟩,⟨(R u71 Z1163 71),Z5754,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2219,Z3596⟩,⟨⟨(R u65 Z415 65),(R Z5232 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1469,Z6757,Z1469,Z1469⟩,(R u127 Z2444 127),Z3829⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5387,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1790,Z7059,Z1790,Z1790⟩,(R u119 Z2761 119),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z942,Z5540,Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z7725 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z4821 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4857 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1000,(R Z5664 u100 100),Z1000,Z1000⟩,Z2064,Z3353⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z5014,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5833,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2256,Z3672⟩,⟨⟨(R Z488 u76 76),(R Z5275 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),Z6834,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2509 57),Z3879⟩,⟨⟨Z758,(R (R Z5449 u91 91) u100 100),Z758,Z758⟩,⟨(R Z1842 u52 52),Z7260,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z4769 u12 12) u76 76) u86 86) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z4878 u12 12) u76 76),Z35,Z35⟩,⟨Z1046,(R Z5683 u100 100),Z1046,Z1046⟩,(R u121 Z2119 121),Z3428⟩,⟨⟨(R u71 Z330 71),(R Z5135 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1313,Z6207,Z1313,Z1313⟩,(R Z2318 u46 46),Z3753⟩,⟨⟨Z621,(R Z5318 u91 91),Z621,Z621⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2634 u52 52) u55 55),(R Z4190 u86 86)⟩,⟨⟨(R u65 Z847 65),(R Z5479 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u69 69),(R Z7484 u52 52),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2942 57),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4899 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u54 54),(R Z5703 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R Z2185 u110 110),Z3505⟩,⟨⟨(R u71 Z364 71),(R (R Z5214 u86 86) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1398 28),(R Z6702 u52 52),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2427 u63 63),Z3783⟩,⟨⟨Z654,(R Z5359 u100 100),Z654,Z654⟩,⟨Z1732,Z6925,Z1732,Z1732⟩,(R (R Z2715 u100 100) u114 114),Z4546⟩,⟨⟨(R (R Z912 u86 86) u114 114),(R Z5521 u100 100),(R (R Z912 u86 86) u114 114),(R (R Z912 u86 86) u114 114)⟩,⟨Z1966,Z7624,Z1966,Z1966⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4960 u91 91) u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5764,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2226,Z3615⟩,⟨⟨(R u65 Z424 65),(R (R Z5249 u86 86) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z6786,Z1485,Z1485⟩,Z2459,Z3837⟩,⟨⟨(R u7 Z716 7),Z5395,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u100 100),Z7071,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2806 126),(R (R (R Z4751 u12 12) u76 76) u86 86)⟩,⟨⟨Z966,(R Z5560 u114 114),Z966,Z966⟩,⟨(R u71 Z2012 71),Z7800,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4838 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R Z5668 u100 100),Z1008,Z1008⟩,Z2076,Z3372⟩,⟨⟨(R u7 Z309 7),Z5040,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),Z5850,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2274,Z3707⟩,⟨⟨(R Z514 u12 12),(R Z5285 u86 86),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1594 127),Z6859,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2547 121),(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z788,(R Z5454 u91 91),Z788,Z788⟩,⟨Z1894,Z7284,Z1894,Z1894⟩,(R u119 Z2910 119),(R (R (R Z4775 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1070 u69 69) u86 86),(R Z5688 u100 100),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,(R u121 Z2126 121),Z3446⟩,⟨⟨Z334,(R (R Z5196 u86 86) u100 100),Z334,Z334⟩,⟨(R Z1339 u94 94),Z6335,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2339,Z3758⟩,⟨⟨Z631,(R Z5322 u91 91),Z631,Z631⟩,⟨(R u65 Z1698 65),Z6890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2643,(R Z4254 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5485 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z7515,Z1925,Z1925⟩,(R u57 Z2946 57),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4922 u86 86) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2189,Z3524⟩,⟨⟨(R u71 Z368 71),(R (R Z5218 u86 86) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6719,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2431,Z3801⟩,⟨⟨(R Z678 u46 46),Z5371,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1760 u100 100),Z6938,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2741 u54 54) u55 55),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R Z5525 u100 100),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨(R Z1974 u110 110),Z7667,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3020 57),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4973 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1187 32),(R Z5776 u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R Z2239 u123 123),Z3642⟩,⟨⟨(R u65 Z431 65),(R (R Z5253 u86 86) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6798,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z3860⟩,⟨⟨(R u7 Z723 7),Z5412,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,Z7077,Z1817,Z1817⟩,(R u119 Z2855 119),(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨Z970,(R Z5566 u114 114),Z970,Z970⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7809,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4866 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1017 u92 92),(R Z5673 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2082 u100 100),Z3384⟩,⟨⟨(R u7 Z317 7),(R Z5094 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z6029,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2291 u76 76),Z3713⟩,⟨⟨Z519,(R (R Z5298 u86 86) u114 114),Z519,Z519⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6865,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2556 u114 114),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5464 u91 91),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1899,Z7300,Z1899,Z1899⟩,Z2920,(R (R (R Z4779 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4887 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u69 69),(R (R Z5693 u100 100) u114 114),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2145,Z3454⟩,⟨⟨(R u7 Z340 7),(R (R Z5202 u86 86) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z6379,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2346 u110 110) u125 125),Z3762⟩,⟨⟨Z644,(R Z5328 u100 100),Z644,Z644⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u119 Z2651 119),Z4306⟩,⟨⟨Z875,(R Z5490 u91 91),Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),Z7547,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2953 121),(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4927 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z5736,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2207,Z3564⟩,⟨⟨Z387,(R Z5225 u86 86),Z387,Z387⟩,⟨Z1453,Z6741,Z1453,Z1453⟩,(R u127 Z2439 127),Z3809⟩,⟨⟨(R Z699 u94 94),Z5379,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,(R u119 Z2749 119),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨Z935,(R Z5529 u100 100),Z935,Z935⟩,⟨(R u7 Z1981 7),Z7707,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57),(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4993 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u32 Z1197 32),Z5792,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2243,Z3649⟩,⟨⟨Z472,(R Z5258 u86 86),Z472,Z472⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6810,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2489,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5424 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1823,Z7107,Z1823,Z1823⟩,(R u127 (R u119 Z2862 119) 127),(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),(R Z5653 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2030,Z7818,Z2030,Z2030⟩,Z3319,(R (R (R Z4846 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z984 28),(R Z5658 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2052,(R Z7828 u52 52),Z2052,Z2052⟩,Z3337⟩,⟨⟨Z269,(R Z4998 u100 100),Z269,Z269⟩,⟨(R (R Z1229 u86 86) u96 96),Z5820,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2250,Z3661⟩,⟨⟨Z485,(R Z5269 u86 86),Z485,Z485⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6824,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R Z2505 u128 128),Z3876⟩,⟨⟨(R u71 Z748 71),(R (R Z5446 u91 91) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z7158,Z1833,Z1833⟩,(R u119 Z2874 119),(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4874 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5680 u100 100),Z1023,Z1023⟩,(R u121 Z2112 121),Z3422⟩,⟨⟨(R u71 Z327 71),(R Z5131 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u91 91),Z6047,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2310,Z3738⟩,⟨⟨Z599,(R (R Z5315 u91 91) u100 100),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6876 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5471 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,Z7461,Z1914,Z1914⟩,(R u57 Z2938 57),(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4895 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5699 u100 100),Z1082,Z1082⟩,Z2166,Z3500⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5210 u86 86) u91 91) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1359,Z6639,Z1359,Z1359⟩,Z2423,Z3778⟩,⟨⟨(R Z651 u69 69),(R Z5356 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1724,Z6920,Z1724,Z1724⟩,Z2701,(R Z4506 u100 100)⟩,⟨⟨Z892,(R Z5500 u91 91),Z892,Z892⟩,⟨Z1953,Z7605,Z1953,Z1953⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4804 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4933 u86 86),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5757,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2220,Z3610⟩,⟨⟨(R u65 Z418 65),(R Z5233 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1470,Z6759,Z1470,Z1470⟩,(R u127 Z2446 127),Z3830⟩,⟨⟨Z705,Z5388,Z705,Z705⟩,⟨Z1791,Z7060,Z1791,Z1791⟩,Z2764,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z943,Z5543,Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z7774 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z4822 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4859 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R Z5665 u100 100),Z1002,Z1002⟩,Z2070,Z3355⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z5015 u114 114),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5840 u114 114),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2259,Z3677⟩,⟨⟨(R Z489 u76 76),(R Z5277 u86 86),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z6836,Z1553,Z1553⟩,(R u57 Z2512 57),Z3881⟩,⟨⟨(R u32 Z761 32),(R (R Z5450 u91 91) u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1844 u52 52),Z7265,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4770 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4879 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5684 u100 100),Z1049,Z1049⟩,(R u121 Z2121 121),Z3430⟩,⟨⟨(R u71 Z331 71),Z5138,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z6286 u52 52),Z1322,Z1322⟩,(R Z2320 u46 46),Z3754⟩,⟨⟨Z625,(R Z5319 u91 91),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4194 u86 86) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5481 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u69 69),Z7490,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2943 57),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4901 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5705 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2186,Z3506⟩,⟨⟨(R u71 Z365 71),(R (R Z5215 u86 86) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6713,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2428,Z3784⟩,⟨⟨Z657,(R Z5360 u100 100),Z657,Z657⟩,⟨Z1743,Z6927,Z1743,Z1743⟩,Z2719,Z4582⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z5522 u100 100),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1969,Z7662,Z1969,Z1969⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4808 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4962 u91 91),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),Z5766,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2233,Z3617⟩,⟨⟨(R u65 Z427 65),(R (R Z5250 u86 86) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z6788,Z1487,Z1487⟩,Z2463,Z3840⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),Z7073,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2812 126),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R Z967 u91 91),Z5562,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7801 u52 52),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u62 Z3183 62),(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4863 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R Z5669 u100 100),Z1009,Z1009⟩,(R Z2077 u100 100),Z3373⟩,⟨⟨(R u7 Z314 7),(R Z5045 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z5858 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2280,Z3708⟩,⟨⟨(R Z515 u12 12),(R (R Z5286 u86 86) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 Z1595 127),Z6860,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2548 121),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z799,(R Z5456 u91 91),Z799,Z799⟩,⟨Z1895,Z7296,Z1895,Z1895⟩,(R u119 Z2911 119),(R (R (R Z4776 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4884 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z5689 u100 100),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R u121 Z2128 121),Z3447⟩,⟨⟨(R u7 Z335 7),(R Z5198 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6341 u52 52),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R Z2342 u110 110) u125 125),Z3759⟩,⟨⟨Z632,(R Z5323 u91 91),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6892,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u119 Z2645 119),(R Z4265 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5486 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z7517,Z1928,Z1928⟩,(R u57 Z2948 57),(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4923 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5717,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z3531⟩,⟨⟨(R u71 Z369 71),(R (R Z5220 u86 86) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6732,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u127 Z2433 127),Z3803⟩,⟨⟨Z679,Z5374,Z679,Z679⟩,⟨(R (R Z1761 u100 100) u114 114),Z6939,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2744 u54 54),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩,⟨⟨Z924,(R (R Z5526 u100 100) u114 114),Z924,Z924⟩,⟨(R Z1975 u110 110),Z7668,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3021 57),(R (R (R Z4814 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4977,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 Z1191 32),(R Z5777 u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2240 u123 123),Z3644⟩,⟨⟨Z436,(R (R Z5254 u86 86) u100 100),Z436,Z436⟩,⟨(R (R Z1497 u94 94) u125 125),Z6799,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3861⟩,⟨⟨(R u7 Z725 7),Z5413,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,Z7083,Z1819,Z1819⟩,(R u127 (R u119 Z2856 119) 127),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z971,(R Z5575 u114 114),Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z7810 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u119 Z3257 119) 127),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1018 u92 92),(R (R Z5674 u100 100) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2083,Z3385⟩,⟨⟨(R u71 Z319 71),(R Z5127 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z6030,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2292 u76 76) u100 100),Z3715⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5300 u86 86) u114 114),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u32 Z1614 32),Z6866,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5465 u91 91),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1902,Z7302,Z1902,Z1902⟩,Z2923,(R (R (R Z4780 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5694 u100 100) u114 114),Z1077,Z1077⟩,(R Z2157 u46 46),Z3458⟩,⟨⟨(R u7 Z341 7),(R Z5204 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1348 28),Z6383,(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R Z2347 u125 125),Z3763⟩,⟨⟨(R Z646 u69 69),(R Z5352 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1706,Z6896,Z1706,Z1706⟩,(R u119 Z2652 119),(R Z4362 u91 91)⟩,⟨⟨Z877,(R Z5492 u91 91),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),Z7580,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4928 u86 86),Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5741 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2210,Z3566⟩,⟨⟨(R u1 Z389 1),(R Z5228 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1455,Z6743,Z1455,Z1455⟩,Z2440,Z3823⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5380,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1773,Z6977,Z1773,Z1773⟩,Z2755,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z938,(R Z5530 u100 100),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z7710 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4994 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 Z1199 32),Z5794,(R u32 Z1199 32),(R u32 Z1199 32)⟩,Z2244,Z3651⟩,⟨⟨Z473,(R Z5260 u86 86),Z473,Z473⟩,⟨(R u62 Z1507 62),Z6811,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2498,Z3868⟩,⟨⟨(R u71 Z740 71),(R (R Z5425 u91 91) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1825,Z7111,Z1825,Z1825⟩,(R u127 (R u119 Z2865 119) 127),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z976,(R Z5654 u100 100),Z976,Z976⟩,⟨Z2041,Z7820,Z2041,Z2041⟩,Z3321,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22746 ok22746)
