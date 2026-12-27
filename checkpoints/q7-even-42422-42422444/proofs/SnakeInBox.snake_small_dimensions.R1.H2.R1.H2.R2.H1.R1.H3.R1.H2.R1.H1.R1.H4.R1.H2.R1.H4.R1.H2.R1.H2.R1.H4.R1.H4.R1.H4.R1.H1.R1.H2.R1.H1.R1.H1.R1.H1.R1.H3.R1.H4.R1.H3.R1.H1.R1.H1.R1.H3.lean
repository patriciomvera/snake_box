import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264979100320919928860) (lf 155653) (lf 155653)) (node (lf 12550774955) (lf 1035944474742407252) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298487312) (lf 1130534358689366042) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3318163)) (node (node (lf 253969) (lf 864783494143279144) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 9150503900445091135552) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 1130522266879852612) (lf 136904298930389) (lf 136904298930389)) (lf 3309887)) (node (node (lf 14496743572) (lf 918828889097732140) (lf 14496743572) (lf 14496743572)) (node (lf 4362592315) (lf 9150593983432754987092) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 7453232293481722200100) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 1351717) (lf 918833287144243252) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 138004682154094) (lf 5436399625) (lf 5436399625)) (lf 13651122103079349665842) (lf 116554273030155))) (node (node (node (lf 2483101701) (lf 1035913683048022044) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 123157516943456) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 1812127763) (lf 1008898682622050344) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 105559827890240) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803997) (lf 1130534363252768862) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 102265051635858) (lf 1116987273641672748) (lf 102265051635858) (lf 102265051635858)) (node (lf 11806208975238779502624) (lf 8855446079352376918102) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8120999977) (lf 8781650069469870669862) (lf 8120999977) (lf 8120999977)) (lf 100067101212683)) (node (node (lf 774711505958748292) (lf 1035926877187555380) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979639883) (lf 1130534357481406472) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056518695862450) (lf 1035951066443415563))) (node (node (node (lf 7231862348606289805445) (lf 8486276985408123666472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1958065) (lf 864793389076840506) (lf 1958065) (lf 1958065)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 10537312403) (lf 810742497637990444) (lf 10537312403) (lf 10537312403)) (node (lf 171528109326376) (lf 1116998268758081600) (lf 171528109326376) (lf 171528109326376)) (node (lf 1585320401457315920) (lf 7453223273088327909388) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391845)) (node (node (lf 120956816408724) (lf 918834391621926964) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161600707) (lf 131948912345178) (lf 14161600707) (lf 14161600707)) (node (lf 131957301805228) (lf 8191327254005001420868) (lf 131957301805228) (lf 131957301805228)) (lf 1080962874132037643)) (node (node (lf 1384489) (lf 1116991671688314932) (lf 1384489) (lf 1384489)) (node (lf 1495237412451287052) (lf 1130488178797658132) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577781975) (lf 7822176177757792567324))) (node (node (node (lf 24740957921293) (lf 1008906383364194344) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914660876304) (lf 9150593969139103825978) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348821) (lf 1130517867491098672) (lf 53332287348821) (lf 53332287348821)) (lf 3178801)) (node (node (lf 1237015) (lf 837764094731173932) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 8855473095452583051340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007331) (lf 7453232284685629177876) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 10625612834976808796176) (lf 8855274923874838855732) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112163408068740) (lf 1080990361923141732) (lf 112163408068740) (lf 112163408068740)) (lf 132507191877809) (lf 963875879145439243)) (node (node (lf 92919941079177) (lf 105565330899008) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 1130512368188047382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 137455329968348) (lf 810733700873879580)))) (node (node (node (node (lf 548899) (lf 9150422815860589019164) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 117659958722646) (lf 1417261) (lf 1417261)) (node (lf 16107839692) (lf 134701985955872) (lf 16107839692) (lf 16107839692)) (lf 3178761)) (node (node (lf 2214731789) (lf 954855486690852904) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 954868680830386240) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570708) (lf 1130517868967493702) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293511)) (node (node (lf 1269787) (lf 954857686116761644) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1117009263874310228) (lf 12953575611) (lf 12953575611)) (node (lf 8121016421) (lf 7453277329477995986980) (lf 8121016421) (lf 8121016421)) (lf 3473791)) (node (node (lf 55528894308389) (lf 954862083760619572) (lf 55528894308389) (lf 55528894308389)) (node (lf 663621) (lf 1130488177992351752) (lf 663621) (lf 663621)) (lf 2007251) (lf 1117009263874179079))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1117015865104990304) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 1130514568150859812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277079)) (node (node (lf 10403094675) (lf 1116985074618499112) (lf 10403094675) (lf 10403094675)) (node (lf 134152566636692) (lf 1116998268757950528) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510338139) (lf 7453277314084833198088) (lf 6510338139) (lf 6510338139)) (lf 3359067)) (node (node (lf 18143888236557) (lf 9150593961442522431532) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567408) (lf 1080981565830103126) (lf 12953567408) (lf 12953567408)) (node (lf 925737) (lf 7231979457584931782704) (lf 925737) (lf 925737)) (lf 1035922479140667403)) (node (node (lf 1368103) (lf 1008905279289163828) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 137998104789004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 958517) (lf 126450683117579))) (node (node (node (lf 581639) (lf 7527082322370501181480) (lf 581639) (lf 581639)) (node (lf 1564839) (lf 9150449853951027707962) (lf 1564839) (lf 1564839)) (node (lf 103367511432038939215052822) (lf 1130511270018580522) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227943)) (node (node (lf 117110136283283) (lf 9150395803058917769260) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487963) (lf 8265105227498765598796) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025212113) (lf 8191120057635816423436) (lf 123710025212113) (lf 123710025212113)) (lf 3539301)) (node (node (lf 2214846491) (lf 1008906384169500724) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1117019159478976602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211047) (lf 105565330604043)) (node (node (lf 3288670247) (lf 102266795933754) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 1130500273425743892) (lf 114912724082829) (lf 114912724082829)) (lf 991321) (lf 9150341751067296202780))) (node (node (node (lf 81000833945388945089052676) (lf 1080963977402253352) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460905) (lf 1116994970223149114) (lf 12953460905) (lf 12953460905)) (node (lf 66526963769431) (lf 1130511271360757822) (lf 66526963769431) (lf 66526963769431)) (lf 3473717)) (node (node (lf 1252047977422446598) (lf 9150422824656682041388) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9224227823600260169882) (lf 963886874530332756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 7231862349700968775702) (lf 1892455) (lf 1892455)) (lf 3506547)) (node (node (lf 1335331) (lf 7896071253637961613364) (lf 1335331) (lf 1335331)) (node (lf 6912925767) (lf 1117024657037197412) (lf 6912925767) (lf 6912925767)) (lf 1085498367919390896) (lf 1035933474257109003)) (node (node (lf 96768366002340) (lf 1116998272918945856) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (lf 7449862207) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597573) (lf 864776897073512476) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 117659958853718) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 138001863180320) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 3288473609) (lf 8265105207707556298792) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 9150539929242110165056) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1130517869235929162) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440973)) (node (node (lf 50031738707987) (lf 963864884968865836) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1008923970718351446) (lf 1581121) (lf 1581121)) (node (lf 925799) (lf 8191264186018032074788) (lf 925799) (lf 925799)) (lf 100066027339787)) (node (node (lf 95119098552483) (lf 9150539922645040398388) (lf 95119098552483) (lf 95119098552483)) (node (lf 565257) (lf 1130500272620437512) (lf 565257) (lf 565257)) (lf 2023635) (lf 1035945568885194763))) (node (node (node (lf 11074084997) (lf 1116978477548732444) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 136351656640612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (lf 3293467)) (node (node (lf 12013723795) (lf 9150666016837537234984) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9150593972437638709312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087583) (lf 7969885227341442498568) (lf 6376087583) (lf 6376087583)) (lf 3490139)) (node (node (lf 10478020867438799962132) (lf 1116987273641754668) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5033746499) (lf 1117010363385987158) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 7453367415764194721854) (lf 58830516477995) (lf 58830516477995)) (lf 864790088797028359)) (node (node (lf 1324114368157466630) (lf 9150593965840568942644) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663170) (lf 1130500272888872972) (lf 1663170) (lf 1663170)) (lf 2023543) (lf 136347495727115))) (node (node (node (lf 11342520453) (lf 810740298614734888) (lf 11342520453) (lf 11342520453)) (node (lf 1450033) (lf 9150503897146556252218) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1130522265135022122) (lf 122609976533143) (lf 122609976533143)) (lf 3260715)) (node (node (lf 12147925125) (lf 963870387358842924) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 9150548943038434689100) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095064) (lf 7453340366678639755276) (lf 123709958095064) (lf 123709958095064)) (lf 3457387)) (node (node (lf 2080595991) (lf 1080963978207559732) (lf 2080595991) (lf 2080595991)) (node (lf 6778626117) (lf 1035951066443448416) (lf 6778626117) (lf 6778626117)) (lf 13503521126143666995278) (lf 12214632459)) (node (node (lf 2751782921) (lf 102266796064826) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323589) (lf 1130534358286712852) (lf 130306155323589) (lf 130306155323589)) (lf 16712106200) (lf 774704904525938716))) (node (node (node (lf 112711552835717) (lf 8486340035802906968104) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030833321) (lf 1080966172667363386) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901717) (lf 1130517868430622782) (lf 8120901717) (lf 8120901717)) (lf 3211577)) (node (node (lf 118209782145171) (lf 8265006130714777223212) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 8855401042256591503444) (lf 4094124061) (lf 4094124061)) (node (lf 56631493189671) (lf 7453250302382673575962) (lf 56631493189671) (lf 56631493189671)) (lf 3219847)) (node (node (lf 3422904355) (lf 8486367063997741006900) (lf 3422904355) (lf 3422904355)) (node (lf 15436669122) (lf 1117024657037197418) (lf 15436669122) (lf 15436669122)) (lf 958563) (lf 1116998268757737479)) (node (node (lf 96768365985928) (lf 1008918478931624012) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989319) (lf 1130496975293464602) (lf 6375989319) (lf 6375989319)) (lf 210014103650366) (lf 100066027929628)))) (node (node (node (node (lf 106663500726404) (lf 954848890023739420) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068316686594672508964) (lf 12214632538) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 138003205521440) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 5436219409) (lf 92365688356904) (lf 5436219409) (lf 5436219409)) (node (lf 4094074917) (lf 963875880487796800) (lf 4094074917) (lf 4094074917)) (node (lf 15101305045) (lf 1130534361910591562) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 85232590957989897410068490) (lf 94564711612460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 1080981565830021206) (lf 4362592289) (lf 4362592289)) (node (lf 8121098341) (lf 7453340380972290916390) (lf 8121098341) (lf 8121098341)) (lf 100066832744459)) (node (node (lf 95119098552453) (lf 963869283418030132) (lf 95119098552453) (lf 95119098552453)) (node (lf 729097) (lf 1130514566271811592) (lf 729097) (lf 729097)) (lf 2056371) (lf 7114276871))) (node (node (node (lf 13221601413) (lf 1116978477548781596) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 131953610063978) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1130514568285077542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490077)) (node (node (lf 1220629) (lf 7822230229749414133804) (lf 1220629) (lf 1220629)) (node (lf 4362510377) (lf 1116998268758032448) (lf 4362510377) (lf 4362510377)) (node (lf 15034212566) (lf 7453178237092054122508) (lf 15034212566) (lf 15034212566)) (lf 3408225)) (node (node (lf 86322065875085) (lf 1080958476085968940) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1080987063388209242) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 7674737355146901635140) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963869282075574283)) (node (node (lf 15503532199) (lf 1116991671688265780) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 131948912394247))) (node (node (node (lf 352267) (lf 864791195288076328) (lf 352267) (lf 352267)) (node (lf 62125695672337) (lf 9150548933142830039098) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 1130507971886301232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440941)) (node (node (lf 117108525670533) (lf 100067101720620) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584825526706189451290) (lf 9150593979034708475980) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 6375596055) (lf 837768492777685044) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 9150621011627589025888) (lf 117111747289283) (lf 117111747289283)) (lf 7584210993) (lf 963872580610506763)) (node (node (lf 401449) (lf 954868686333313088) (lf 401449) (lf 401449)) (node (lf 8707854109071898132676) (lf 1130494776001740822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056429) (lf 819754098697338908))) (node (node (node (lf 112161729912964) (lf 7822284270745919422504) (lf 112161729912964) (lf 112161729912964)) (node (lf 3959857203) (lf 918839883140268096) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 1130534361105285182) (lf 14564384981) (lf 14564384981)) (lf 3473723)) (node (node (lf 14563860617) (lf 8855301941074556616748) (lf 14563860617) (lf 14563860617)) (node (lf 4094074925) (lf 1117009263874228308) (lf 4094074925) (lf 4094074925)) (node (lf 135805189808295) (lf 8191210137324945391642) (lf 135805189808295) (lf 135805189808295)) (lf 3441021)) (node (node (lf 12013838499) (lf 918833286070501428) (lf 12013838499) (lf 12013838499)) (node (lf 5973270597) (lf 138000118751274) (lf 5973270597) (lf 5973270597)) (lf 974899) (lf 1035940071326973963)) (node (node (lf 10994520700901422022666) (lf 963886880704348244) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6510223437) (lf 1130512368456482842) (lf 6510223437) (lf 6510223437)) (lf 3219847) (lf 7527109337371195686940))))) (node (node (node (node (node (lf 286725) (lf 837755299309240348) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 116560447225940) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 137999715434528) (lf 132506252353741) (lf 132506252353741)) (lf 3416479)) (node (node (lf 647199) (lf 864783494545932328) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 7896161332227578953792) (lf 12550840499) (lf 12550840499)) (node (lf 15101272277) (lf 1130525565414785092) (lf 15101272277) (lf 15101272277)) (lf 3522881)) (node (node (lf 118757323341960) (lf 9150503889449974857772) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228341791) (lf 1035944469373681748) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720617126) (lf 8191102056431446442020) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 55528894275619) (lf 9150503893848021368884) (lf 55528894275619) (lf 55528894275619)) (node (lf 729159) (lf 1130480481410842632) (lf 729159) (lf 729159)) (lf 2023669) (lf 116554944118795))) (node (node (node (lf 4630585349) (lf 85769021243420) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 1035951071812173920) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734814781461) (lf 1130500274499485732) (lf 46734814781461) (lf 46734814781461)) (lf 3162391)) (node (node (lf 3422773267) (lf 9150593959243499175976) (lf 3422773267) (lf 3422773267)) (node (lf 134152566751396) (lf 1035933474257322048) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 12483518610) (lf 1008900881242652716) (lf 12483518610) (lf 12483518610)) (node (lf 12953567408) (lf 9150593984532266614870) (lf 12953567408) (lf 12953567408)) (node (lf 827433) (lf 7231979454286396899370) (lf 827433) (lf 827433)) (lf 864785690750451723)) (node (node (lf 810740302977712260) (lf 98963160776756) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979607107) (lf 1130484879725854732) (lf 58829979607107) (lf 58829979607107)) (lf 991349) (lf 123152416636939))) (node (node (node (lf 73735) (lf 9150359772062875484200) (lf 73735) (lf 73735)) (node (lf 1400999) (lf 8486367067296275890234) (lf 1400999) (lf 1400999)) (node (lf 52232641372183) (lf 1130500274902138922) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 12147925139) (lf 8486313016404165951532) (lf 12147925139) (lf 12147925139)) (node (lf 171531867521064) (lf 9150666030031676768320) (lf 171531867521064) (lf 171531867521064)) (node (lf 1585320401457315872) (lf 7010528436916257636364) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 120956816408716) (lf 954863188640956468) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235342531) (lf 136347495727194) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 7969930297422576746566) (lf 1957999) (lf 1957999)) (lf 1116991671687872523)) (node (node (lf 26940786663461) (lf 9150666023434607001652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 137998641659924) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16577781943) (lf 7895963154052764991516))) (node (node (node (lf 42334217707533) (lf 100066833236008) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333628944) (lf 1035930175722520634) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5973401685) (lf 1130522265537675312) (lf 5973401685) (lf 5973401685)) (lf 3211569)) (node (node (lf 1252017190627065862) (lf 837764095402262572) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1126004372998078618) (lf 9150621000632472748108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806341) (lf 8191102047635353419796) (lf 6778806341) (lf 6778806341)) (lf 3391859)) (node (node (lf 10625756950164884652048) (lf 9150422829054728552500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561454579844) (lf 1117019159478976612) (lf 116561454579844) (lf 116561454579844)) (lf 132507057660081) (lf 105559156588555)) (node (node (lf 97318121824393) (lf 1035933479626129472) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 1130514567211335702) (lf 5436465227) (lf 5436465227)) (lf 7986864223) (lf 8264952078723155656732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284264148849655836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1008923976489762902) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107962577) (lf 138000520839200) (lf 16107962577) (lf 16107962577)) (lf 3211529)) (node (node (lf 3288473613) (lf 8486457129393218813992) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8486457142587358347328) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130522267014070342) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 50029725442067) (lf 9150539918246993887276) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575607) (lf 9150621005030519259220) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 7231979450987862016036) (lf 843877) (lf 843877)) (lf 3506559)) (node (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 137997836353544) (lf 5436383241) (lf 5436383241)) (lf 2007219) (lf 117653784674315))) (node (node (node (lf 2483200005) (lf 1035913683048103964) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 126456051843172) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 1130525563267301412) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293463)) (node (node (lf 12013707411) (lf 8855473075661373751336) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1008911876358930496) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 8191147077034557440008) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 15944730714125) (lf 1035922479141126188) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581232) (lf 1117010363385938006) (lf 1581232) (lf 1581232)) (node (lf 991273) (lf 8781560002974881234992) (lf 991273) (lf 991273)) (lf 94565113888779)) (node (node (lf 1324080283297005574) (lf 8486511179185817124916) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99740291233317385788735498) (lf 1130493675819008012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053) (lf 7114358795))) (node (node (node (lf 1122313) (lf 7822230227550390878248) (lf 1122313) (lf 1122313)) (node (lf 1958055) (lf 918836584605384762) (lf 1958055) (lf 1958055)) (node (lf 122610110881991) (lf 1130512369530224682) (lf 122610110881991) (lf 122610110881991)) (lf 3260711)) (node (node (lf 10537312389) (lf 837769597792239660) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 963882477154910284) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025179345) (lf 8781415867995595816972) (lf 123710025179345) (lf 123710025179345)) (lf 3359083)) (node (node (lf 2214846487) (lf 100067638542388) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 131948912394330) (lf 1613893) (lf 1613893)) (lf 7584211023) (lf 117659958689803)) (node (node (lf 26940786663433) (lf 1008908583326974010) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 1130507970007253012) (lf 112713566560397) (lf 112713566560397)) (lf 136905708437720) (lf 6641602571436743295004))) (node (node (node (lf 81000834017446539126980612) (lf 1116992774421282856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 1035930175990972474) (lf 16174686377) (lf 16174686377)) (node (lf 8120901719) (lf 1130512370872401982) (lf 8120901719) (lf 8120901719)) (lf 3506485)) (node (node (lf 10256777031044682629126) (lf 7527136367765052981292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575931) (lf 8265105231896812109908) (lf 4362575931) (lf 4362575931)) (node (lf 7449927751) (lf 7674728322658879438870) (lf 7449927751) (lf 7449927751)) (lf 3252619)) (node (node (lf 2617548835) (lf 864790090541957172) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1080990361923174502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507124760752) (lf 105560230330375)) (node (node (lf 792726454291169416) (lf 954875283403079756) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302214727) (lf 137999044313114) (lf 5302214727) (lf 5302214727)) (lf 210014640652382) (lf 9150395794262824747036)))) (node (node (node (node (lf 1335443) (lf 864776897476165660) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1080981570527821910) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 138001997414432) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 5435957257) (lf 8486466136592473571368) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 963875879414054976) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1130522267282505802) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 963864885371519020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592317) (lf 117654455795798) (lf 4362592317) (lf 4362592317)) (node (lf 991335) (lf 8191291207615796346916) (lf 991335) (lf 991335)) (lf 864776894657298443)) (node (node (lf 99517145063587) (lf 963869282344288308) (lf 99517145063587) (lf 99517145063587)) (node (lf 729169) (lf 1130507969201946632) (lf 729169) (lf 729169)) (lf 2023603) (lf 123151745499147))) (node (node (node (lf 13221568645) (lf 1035913683316555804) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 126456051875942) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1130507971215212582) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 12013756563) (lf 819754099771080748) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1035933474257403968) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105784551419033653416149022) (lf 6272568601973985820684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539291)) (node (node (lf 10478020867438799962124) (lf 1035922479409578028) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5570650179) (lf 9150666042126304673878) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098570) (lf 7674728344649111994430) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864790088797028363)) (node (node (lf 100616656707747) (lf 1035926877187637300) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 1130507969470382092) (lf 1679437) (lf 1679437)) (lf 991351) (lf 126450951569419))) (node (node (node (lf 11275411588) (lf 810740299017388072) (lf 11275411588) (lf 11275411588)) (node (lf 35737416605737) (lf 954865382295502906) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 1130525563669954602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309867)) (node (node (lf 14295408773) (lf 100067101589548) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051498) (lf 1008918473160212556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709958095056) (lf 8191210129628363997196) (lf 123709958095056) (lf 123709958095056)) (lf 3506539)) (node (node (lf 4228112411) (lf 1116992775226589236) (lf 4228112411) (lf 4228112411)) (node (lf 6778691653) (lf 123152416669792) (lf 6778691653) (lf 6778691653)) (lf 16175194343) (lf 136351656640523)) (node (node (lf 26940786647049) (lf 1080966177365033018) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 1130488178931875862) (lf 114912724033677) (lf 114912724033677)) (lf 2056379) (lf 8486276978811053899804))) (node (node (node (lf 112711552966797) (lf 837761896781660200) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 1116994970223198266) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967257) (lf 1130522266477199422) (lf 8120967257) (lf 8120967257)) (lf 3359035)) (node (node (lf 117659959222418) (lf 864785693166534700) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575925) (lf 9150548947436481200212) (lf 4362575925) (lf 4362575925)) (node (lf 61029808136231) (lf 7674611231267590848538) (lf 61029808136231) (lf 61029808136231)) (lf 3375485)) (node (node (lf 6644129827) (lf 864790091615698996) (lf 6644129827) (lf 6644129827)) (node (lf 15436792007) (lf 137998105485324) (lf 15436792007) (lf 15436792007)) (lf 958547) (lf 112156226453515)) (node (node (lf 1400875) (lf 112162400665676) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130500273828397082) (lf 7449731143) (lf 7449731143)) (lf 3162371) (lf 100066027978780)))) (node (node (node (node (lf 1089541) (lf 9150539909450900865052) (lf 1089541) (lf 1089541)) (node (lf 11068316686594672508940) (lf 12214681690) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430134467) (lf 138003608223776) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 1204243) (lf 1035920280117788712) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 8855401031261475225664) (lf 4094074901) (lf 4094074901)) (node (lf 15101305037) (lf 1130525566220091472) (lf 15101305037) (lf 15101305037)) (lf 3391829)) (node (node (lf 102814874558611) (lf 1035922479141044268) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 1117010363385856086) (lf 35738356162593) (lf 35738356162593)) (node (lf 925797) (lf 8191246172719034187814) (lf 925797) (lf 925797)) (lf 864783491727163403)) (node (node (lf 99517145063557) (lf 9150548929844295155764) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 1130517864806744072) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 7114276875))) (node (node (node (lf 11074183301) (lf 9150666010240467468316) (lf 11074183301) (lf 11074183301)) (node (lf 1450155) (lf 136351656640618) (lf 1450155) (lf 1450155)) (node (lf 9002984002601856041108) (lf 1130517866820010022) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522845)) (node (node (lf 46732801122323) (lf 7896017206044386557996) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120705077) (lf 1035933474525855808) (lf 8120705077) (lf 8120705077)) (node (lf 1827030) (lf 8191048000041778364428) (lf 1827030) (lf 1827030)) (lf 3490145)) (node (node (lf 121506572230797) (lf 1116987273641803820) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1117015860944044122) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 7969885260326791331908) (lf 16175177933) (lf 16175177933)) (lf 98962757812235)) (node (node (lf 127005875314855) (lf 1035926877456089140) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495239061920104516) (lf 1130525561656688652) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712130791) (lf 131948912394251))) (node (node (node (lf 614411) (lf 918834390816620584) (lf 614411) (lf 614411)) (node (lf 62126769446953) (lf 1008908577555562554) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002144061472918) (lf 1130511270421233712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457325)) (node (node (lf 117110136348821) (lf 1080963977670688812) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 1035940071327170636) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 7231862348601457147924) (lf 7181475939) (lf 7181475939)) (lf 3408241)) (node (node (lf 6375858207) (lf 8264979113515059462196) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1080987063388291168) (lf 117111747289221) (lf 117111747289221)) (lf 62129856716849) (lf 102260621656071)) (node (node (lf 3288670217) (lf 963875885588070464) (lf 3288670217) (lf 3288670217)) (node (lf 8117504253868195217548) (lf 1130496975025029142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056413) (lf 6862999529118679597084))) (node (node (node (lf 112161730035853) (lf 7896071247040891846696) (lf 112161730035853) (lf 112161730035853)) (node (lf 3557187603) (lf 8265060184905422045248) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930391) (lf 1130512371275055172) (lf 136904298930391) (lf 136904298930391)) (lf 3506491)) (node (node (lf 14563844233) (lf 9150449846254446313516) (lf 14563844233) (lf 14563844233)) (node (lf 4094074909) (lf 1008922871475208276) (lf 4094074909) (lf 4094074909)) (node (lf 1108016365720846534) (lf 909818389160312864) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473789)) (node (node (lf 15235063971) (lf 8265060178308352278580) (lf 15235063971) (lf 15235063971)) (node (lf 581701) (lf 138000521404464) (lf 581701) (lf 581701)) (lf 811091) (lf 112157300195339)) (node (node (lf 10994736873683535806474) (lf 116560447094868) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965261) (lf 1130514567479771162) (lf 7583965261) (lf 7583965261)) (lf 3252619) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 286739) (lf 837755299711893532) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 1080980471016194132) (lf 12550758563) (lf 12550758563)) (node (lf 131956429430988) (lf 137999849668640) (lf 131956429430988) (lf 131956429430988)) (lf 3482023)) (node (node (lf 9961593097067841011718) (lf 9150449844055423057960) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12148170915) (lf 954868680159297600) (lf 12148170915) (lf 12148170915)) (node (lf 16711885013) (lf 1130534361507938372) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 14496743560) (lf 8265096202707324796972) (lf 14496743560) (lf 14496743560)) (node (lf 1432179870104240158) (lf 116555346903124) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 9076870067985174806694) (lf 7453250307880231714852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 29140078370853) (lf 954862083089530932) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 1130484879457419272) (lf 5973270537) (lf 5973270537)) (lf 2056437) (lf 1035944469373550603))) (node (node (node (lf 1409392645) (lf 1116978477548650524) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 123157516992608) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 1130507971080994852) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211543)) (node (node (lf 5570256915) (lf 1035920280117870632) (lf 5570256915) (lf 5570256915)) (node (lf 134152566751380) (lf 105560230543424) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826911) (lf 7453223270889304653832) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 1286173) (lf 8486511174787770613804) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1035945568885309526) (lf 12953567408) (lf 12953567408)) (node (lf 991345) (lf 7969849217236121141290) (lf 991345) (lf 991345)) (lf 918828887084204043)) (node (node (lf 810742502000967812) (lf 1080962874132348980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 1130485979237498892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958565) (lf 1080987063388209163))) (node (node (node (lf 188423) (lf 819754099502645288) (lf 188423) (lf 188423)) (node (lf 1564843) (lf 864793390150582330) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 855777395541000234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 14295408787) (lf 810742498040643628) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 9150539935839179931724) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 7305676342096147333132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 990878240020267148) (lf 963870387895713844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 126450951569498) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 8781650087062056714310) (lf 62129856929895) (lf 62129856929895)) (lf 102266795671559)) (node (node (lf 22542605918217) (lf 864793395250855994) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 1130494775867523092) (lf 114912724082885) (lf 114912724082885)) (lf 16577650871) (lf 8264898035527627112476))) (node (node (node (lf 42334217805837) (lf 1035927981128466472) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 102261695742010) (lf 11879686313) (lf 11879686313)) (node (lf 66526426882133) (lf 1130525564072607792) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 10256777031044682629126) (lf 8486340038001930223660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998013082) (lf 1117004865827848268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778806309) (lf 7453250299084138692628) (lf 6778806309) (lf 6778806309)) (lf 3424627)) (node (node (lf 87046201075363972919820304) (lf 7527136372163099492404) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561924366468) (lf 131948912394340) (lf 116561924366468) (lf 116561924366468)) (lf 132507124990160) (lf 1008911876090232843)) (node (node (lf 97318121808009) (lf 105565330948160) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 1130517865746268182) (lf 5436465223) (lf 5436465223)) (lf 7986864191) (lf 810733701544968220)))) (node (node (node (node (lf 1204357) (lf 864776896402423836) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 117659958804566) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 134702925594656) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 5435957261) (lf 9150539916047970631720) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 954868681233039424) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1130525565549002822) (lf 50033349713947) (lf 50033349713947)) (lf 3293515)) (node (node (lf 50031738724379) (lf 963864884297777196) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1117009263874359380) (lf 12819325111) (lf 12819325111)) (node (lf 6913040425) (lf 8191210142822503530532) (lf 6913040425) (lf 6913040425)) (lf 3539327)) (node (node (lf 55528894275589) (lf 954862084163272756) (lf 55528894275589) (lf 55528894275589)) (node (lf 729157) (lf 1130494775062216712) (lf 729157) (lf 729157)) (lf 2056439) (lf 1008923970718318603))) (node (node (node (lf 9463472261) (lf 85769021325340) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 12214681700) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 1130534359360454692) (lf 119311307530437) (lf 119311307530437)) (lf 3195163)) (node (node (lf 14161191059) (lf 9150620980841263448104) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 1008911876761583680) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639)) (lf 3440987)) (node (node (lf 33537051025429) (lf 94565114347564) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 1035945569153761366) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 8781650074967428808752) (lf 61030076801099) (lf 61030076801099)) (lf 1080958476085461003)) (node (node (lf 10847144904496058220550) (lf 1008905279691817012) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13691871426) (lf 1130494775330652172) (lf 13691871426) (lf 13691871426)) (lf 2007253) (lf 131948912345099))) (node (node (node (lf 2751602697) (lf 810740297943646248) (lf 2751602697) (lf 2751602697)) (node (lf 1958079) (lf 8486421110491804434490) (lf 1958079) (lf 1958079)) (node (lf 122610110881943) (lf 1130514568553513002) (lf 122610110881943) (lf 122610110881943)) (lf 3309863)) (node (node (lf 12147990677) (lf 864791195556511788) (lf 12147990677) (lf 12147990677)) (node (lf 34638576115739) (lf 8486466156383682871372) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890961617) (lf 7453277316283856453644) (lf 123709890961617) (lf 123709890961617)) (lf 3391851)) (node (node (lf 4228128799) (lf 1035927981933772852) (lf 4228128799) (lf 4228128799)) (node (lf 5704818755) (lf 136347495776346) (lf 5704818755) (lf 5704818755)) (lf 7449960551) (lf 12214550539)) (node (node (lf 3288670247) (lf 102266796015674) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1130514567077117972) (lf 121509793849485) (lf 121509793849485)) (lf 16712122612) (lf 6862963500321660567580))) (node (node (node (lf 95118293049477) (lf 837761895707918376) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817457) (lf 8855473085556978401338) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 909831586185822270) (lf 6510288981) (lf 6510288981)) (lf 3522869)) (node (node (lf 12282159251) (lf 7896071249239915102252) (lf 12282159251) (lf 12282159251)) (node (lf 4094124085) (lf 963886875201421396) (lf 4094124085) (lf 4094124085)) (node (lf 7449927719) (lf 765696601867157530) (lf 7449927719) (lf 7449927719)) (lf 3449251)) (node (node (lf 2885984291) (lf 8265006135112823734324) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 1117019159479009382) (lf 127008023044291) (lf 127008023044291)) (lf 132506990543024) (lf 105560230330379)) (node (node (lf 92919873962120) (lf 963882482657837132) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989323) (lf 1130493676758532122) (lf 6375989323) (lf 6375989323)) (lf 210014640652350) (lf 837769596718497820)))) (node (node (node (node (lf 1597587) (lf 9150449837458353291292) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1117010367546851414) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 138002265882656) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 3288604689) (lf 963862686348263464) (lf 3288604689) (lf 3288604689)) (node (lf 3557187621) (lf 8265105220901695832128) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 999910175803162698) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 9150548925446248644652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356260897) (lf 1035945568885227606) (lf 35738356260897) (lf 35738356260897)) (node (lf 8121016361) (lf 8191327236412815376420) (lf 8121016361) (lf 8121016361)) (lf 1035913683047514123)) (node (node (lf 99517413499043) (lf 8265105214304626065460) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352457) (lf 1130511267736879112) (lf 5973352457) (lf 5973352457)) (lf 2056419) (lf 6711623691))) (node (node (node (lf 10000375941) (lf 8855473069064303984668) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1080990366620844134) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 1130511269750145062) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 14161240211) (lf 7084360466799689891884) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 105560230625344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034212566) (lf 6272586616372495335436) (lf 15034212566) (lf 15034212566)) (lf 3277151)) (node (node (lf 10478020865789331144716) (lf 8855473077860397006892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6644392003) (lf 123152013983834) (lf 6644392003) (lf 6644392003)) (node (lf 1630363545429098538) (lf 7969876249829001691198) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918833285130780683)) (node (node (lf 127004935774371) (lf 98963160858676) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921869) (lf 1130512367516958732) (lf 44535388921869) (lf 44535388921869)) (lf 974951) (lf 1080990361923141643))) (node (node (node (lf 106507) (lf 9150395800859894513704) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 954865382698156090) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 1130534359763107882) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405)) (node (node (lf 14295670933) (lf 1008906383632629804) (lf 14295670933) (lf 14295670933)) (node (lf 11584834534455804051482) (lf 1117004865827717196) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709823844560) (lf 7453367388276404027404) (lf 123709823844560) (lf 123709823844560)) (lf 3539307)) (node (node (lf 6375596059) (lf 7084387492795500675124) (lf 6375596059) (lf 6375596059)) (node (lf 5704818693) (lf 1080987063388242016) (lf 5704818693) (lf 5704818693)) (lf 16108085478) (lf 864793387331960839)) (node (node (lf 3288670245) (lf 1116994974384062522) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 137998775877654) (lf 121510062301325) (lf 121510062301325)) (lf 958525) (lf 774704904928591900))) (node (node (node (lf 94568470126724) (lf 9150422822457658785832) (lf 94568470126724) (lf 94568470126724)) (node (lf 132504104607913) (lf 9150666026733141884986) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709622509781) (lf 999903578733396030) (lf 123709622509781) (lf 123709622509781)) (lf 3391803)) (node (node (lf 10134659209) (lf 8486367059599694495788) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 116554944168020) (lf 4362575917) (lf 4362575917)) (node (lf 127008828350631) (lf 8191120065332397817882) (lf 127008828350631) (lf 127008828350631)) (lf 3391869)) (node (node (lf 11208532131) (lf 8855301945472603127860) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 16845283360) (lf 126458200121538) (lf 126458200121538)) (lf 974947) (lf 1008918473160097803)) (node (node (lf 58827831877675) (lf 112162400714828) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130507970409906202) (lf 7449862223) (lf 7449862223)) (lf 3187075) (lf 1116992773615976476)))) (node (node (node (node (lf 872488965) (lf 963856089278496796) (lf 872488965) (lf 872488965)) (node (lf 11068316684945203691532) (lf 131953610063962) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134419) (lf 138004682096672) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 1543675923) (lf 92366091010088) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 9150548936441364922432) (lf 3557072917) (lf 3557072917)) (node (lf 15101304989) (lf 1130534362313244752) (lf 15101304989) (lf 15101304989)) (lf 3424597)) (node (node (lf 10470252690) (lf 94565114265644) (lf 10470252690) (lf 10470252690)) (node (lf 4362575905) (lf 1008923970986836054) (lf 4362575905) (lf 4362575905)) (node (lf 7584129065) (lf 8781559997477323096102) (lf 7584129065) (lf 7584129065)) (lf 92365687947275)) (node (node (lf 99517413499013) (lf 1008905279020679220) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 1130522262853320712) (lf 50033081294923) (lf 50033081294923)) (lf 1859763) (lf 131948912263179))) (node (node (node (lf 13221666949) (lf 6641602578033813061672) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 1117024661198012528) (lf 1450151) (lf 1450151)) (node (lf 9003002017000365523092) (lf 1130522264866586662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 46732801187861) (lf 810742496966901804) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120606761) (lf 9150620994035402981440) (lf 8120606761) (lf 8120606761)) (node (lf 1843297) (lf 8781343810401557757964) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 121506572181645) (lf 9150666019036560490540) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 126450683117658) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 7969930296323065118788) (lf 16175177901) (lf 16175177901)) (lf 1035926877187244043)) (node (node (lf 127005875298467) (lf 8855473082258443518004) (lf 127005875298467) (lf 127005875298467)) (node (lf 12248998395249496195084) (lf 1130534357749841932) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130775) (lf 6641584557038233780252))) (node (node (node (lf 1155085) (lf 954863187835650088) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 1035930175722438714) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 1130512369932877872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506477)) (node (node (lf 117110136283269) (lf 1116992774689718316) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 1080976068271964236) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 7305649324896429572116) (lf 7181492323) (lf 7181492323)) (lf 3457393)) (node (node (lf 53328528793629) (lf 837768493448773684) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561924366530) (lf 1117015860944126048) (lf 116561924366530) (lf 116561924366530)) (lf 7583965233) (lf 102261695397895)) (node (node (lf 335881) (lf 105565330817088) (lf 335881) (lf 335881)) (node (lf 8707854109071898132620) (lf 1130500273559961622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007277) (lf 7084360458003596869660))) (node (node (node (lf 918828892453707908) (lf 864783493472190504) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959840803) (lf 918839883811356736) (lf 3959840803) (lf 3959840803)) (node (lf 15101272279) (lf 1130514570298343492) (lf 15101272279) (lf 15101272279)) (lf 3522875)) (node (node (lf 10067542152) (lf 918828888695078956) (lf 10067542152) (lf 10067542152)) (node (lf 4094009373) (lf 1008922871877861460) (lf 4094009373) (lf 4094009373)) (node (lf 1108016365720846502) (lf 882809985133166624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506557)) (node (node (lf 11476983971) (lf 918833286741590068) (lf 11476983971) (lf 11476983971)) (node (lf 4765294601) (lf 138001460928574) (lf 4765294601) (lf 4765294601)) (lf 811059) (lf 1080976068271767563)) (node (node (lf 10994736881380184383498) (lf 1008922876978135124) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62128917192781) (lf 1130517866014703642) (lf 62128917192781) (lf 62128917192781)) (lf 3260675) (lf 7896044218846057807900))))) (node (node (node (node (node (lf 548883) (lf 8855274910680699322396) (lf 548883) (lf 548883)) (node (lf 102266125508770) (lf 1117009268035223636) (lf 102266125508770) (lf 102266125508770)) (node (lf 15034097868) (lf 138000118136864) (lf 15034097868) (lf 15034097868)) (lf 3383707)) (node (node (lf 1140957193) (lf 9150503887250951602216) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 8265096213702441074752) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 1130514570432561222) (lf 16711950553) (lf 16711950553)) (lf 3227975)) (node (node (lf 14496727176) (lf 954857685714108460) (lf 14496727176) (lf 14496727176)) (node (lf 106115691405495) (lf 1080980466318475348) (lf 106115691405495) (lf 106115691405495)) (node (lf 7584145509) (lf 8191120070829955956772) (lf 7584145509) (lf 7584145509)) (lf 3441023)) (node (node (lf 55528357437477) (lf 8265096207105371308084) (lf 55528357437477) (lf 55528357437477)) (node (lf 581641) (lf 1130485978969063432) (lf 581641) (lf 581641)) (lf 2007267) (lf 116555346771979))) (node (node (node (lf 2483134469) (lf 1008892085552283676) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 1080987068085960800) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308436063486623764) (lf 1130512369127571492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227927)) (node (node (lf 10134659219) (lf 1080956277062664232) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1080969471202115648) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690034775) (lf 7453232278088559411208) (lf 53332690034775) (lf 53332690034775)) (lf 3490135)) (node (node (lf 18143888236565) (lf 1008900881645305900) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581246) (lf 117654858530902) (lf 1581246) (lf 1581246)) (node (lf 8121098281) (lf 8781559999676346351658) (lf 8121098281) (lf 8121098281)) (lf 94564711235595)) (node (node (lf 810742502202318980) (lf 1116991671688183860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291179273090748661770) (lf 1130488178260787212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958549) (lf 1117015860944044039))) (node (node (node (lf 319495) (lf 7084360464600666636328) (lf 319495) (lf 319495)) (node (lf 1958059) (lf 8855301948771138011194) (lf 1958059) (lf 1958059)) (node (lf 103367511432038939215151126) (lf 1130507971483648042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211559)) (node (node (lf 99516339626131) (lf 8855247897879028072492) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638710399003) (lf 963882476483821644) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401054597152) (lf 7453250294686092181516) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506533)) (node (node (lf 120956816359564) (lf 100067638460468) (lf 120956816359564) (lf 120956816359564)) (node (lf 15235375299) (lf 1080990361923141722) (lf 15235375299) (lf 15235375299)) (lf 7584211051) (lf 102266795671563)) (node (node (lf 2751782949) (lf 918836590779400250) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 1130496974890811412) (lf 121510062301387) (lf 121510062301387)) (lf 2039929) (lf 756690506419077148))) (node (node (node (lf 80999653353768227677749252) (lf 100066833285160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 1080966172667314234) (lf 16174686381) (lf 16174686381)) (node (lf 6510288983) (lf 1130534360165761072) (lf 6510288983) (lf 6510288983)) (lf 3424565)) (node (node (lf 1252047976952643590) (lf 837764095804915756) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126002723126591642) (lf 9150666036628746534988) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604253569890156580) (lf 8191210134026410508308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473779)) (node (node (lf 10625756967207516225552) (lf 7822284277342989189172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 136347495776356) (lf 1630279) (lf 1630279)) (lf 132507124990128) (lf 105559827677195)) (node (node (lf 792726454291169416) (lf 1080969475899916352) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (lf 7986733119) (lf 810733701947621404)))) (node (node (node (node (lf 1335429) (lf 8265006121918684200988) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 1035945574254035030) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839167571) (lf 138001460477984) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 2214731785) (lf 963862685274521640) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 8855392024062220468288) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 1130534361642156102) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375437)) (node (node (lf 50031738740763) (lf 8265105209906579554348) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583414) (lf 9150666041026793046100) (lf 105565935583414) (lf 105565935583414)) (node (lf 8121098343) (lf 8191246171619522560036) (lf 8121098343) (lf 8121098343)) (lf 810733698323546123)) (node (node (lf 88253503491431971867082756) (lf 8855392017465150701620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973254153) (lf 1130496974085505032) (lf 5973254153) (lf 5973254153)) (lf 2023651) (lf 117654455762955))) (node (node (node (lf 10000343173) (lf 1080949679992897564) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 131953610063972) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 1130496976098770982) (lf 121510330785941) (lf 121510330785941)) (lf 3244315)) (node (node (lf 10403111059) (lf 1116985074618548264) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 8855446067257749012544) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087631) (lf 7969876220142187741192) (lf 6376087631) (lf 6376087631)) (lf 3473755)) (node (node (lf 18143888187405) (lf 1080958476085919788) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 9150621006130030886998) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 7305793463174249873470) (lf 61030076604459) (lf 61030076604459)) (lf 100067638149131)) (node (node (lf 1324114368224616454) (lf 8855446060660679245876) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1671371) (lf 1130496974353940492) (lf 1671371) (lf 1671371)) (lf 2007221) (lf 136347495727111))) (node (node (node (lf 9740061023700435124228) (lf 8264952085320225423400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176731369638) (lf 918836585679126586) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441649815) (lf 1130517867088445482) (lf 119311441649815) (lf 119311441649815)) (lf 3195179)) (node (node (lf 14295474325) (lf 918834391085056044) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 963882477557563468) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764496) (lf 7231979437793722482700) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3441003)) (node (node (lf 6375612447) (lf 100067638591540) (lf 6375612447) (lf 6375612447)) (node (lf 5704884293) (lf 1117024657037197402) (lf 5704884293) (lf 5704884293)) (lf 7449960527) (lf 123157516910603)) (node (node (lf 2751782921) (lf 1035930181091246138) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 1130517865612050452) (lf 130305886871693) (lf 130305886871693)) (lf 136905708437720) (lf 7084324429206577840156))) (node (node (node (lf 112710479093893) (lf 8264979106917989695528) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766697) (lf 9150620990736868098106) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526963769429) (lf 1130514569895690302) (lf 66526963769429) (lf 66526963769429)) (lf 3178809)) (node (node (lf 14429905047) (lf 864785692495446060) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 963886875604074580) (lf 4094124077) (lf 4094124077)) (node (lf 6912794663) (lf 7010528444612839030810) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 2886000675) (lf 864790091213045812) (lf 2886000675) (lf 2886000675)) (node (lf 14362927298) (lf 9150666050922397696102) (lf 14362927298) (lf 14362927298)) (lf 974965) (lf 1080969471201902599)) (node (node (lf 96768366002312) (lf 112162400583756) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731147) (lf 1130494776270176282) (lf 7449731147) (lf 7449731147)) (lf 210014640521278) (lf 918834390011314204)))) (node (node (node (node (lf 1597603) (lf 9150503880653881835548) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 123157516910682) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916739) (lf 138002668584992) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 5436088337) (lf 9150548923247225389096) (lf 5436088337) (lf 5436088337)) (node (lf 3557187605) (lf 963875880085143616) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287405265141786) (lf 1130525565817438282) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 1008900880974168108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 117654858448982) (lf 4362592305) (lf 4362592305)) (node (lf 843817) (lf 7453277330577507614758) (lf 843817) (lf 843817)) (lf 774711497837576203)) (node (node (lf 99517413531813) (lf 963869283015376948) (lf 99517413531813) (lf 99517413531813)) (node (lf 663561) (lf 1130512367248523272) (lf 663561) (lf 663561)) (lf 2056403) (lf 126450683035659))) (node (node (node (lf 11074117765) (lf 9150620974244193681436) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1117019163639873638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 1130512369261789222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473693)) (node (node (lf 7748434236364146507923) (lf 7527082324569524437036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1080969471202197568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1835231) (lf 7010456379322219577356) (lf 1835231) (lf 1835231)) (lf 3318163)) (node (node (lf 10478020867438799912972) (lf 9150620983040286703660) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13356277955) (lf 123152416637018) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 8191327250706466537534) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954862082686615563)) (node (node (lf 12282306727) (lf 1080962874132430900) (lf 12282306727) (lf 12282306727)) (node (lf 42336231399437) (lf 1130514566540247052) (lf 42336231399437) (lf 42336231399437)) (lf 974935) (lf 1117019159478976523))) (node (node (node (lf 221195) (lf 837769597523804200) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 9150539925943575281722) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 1103486374122078256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789)) (node (node (lf 99516339626117) (lf 100067101671468) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455803985946) (lf 1008918473831350348) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1859683) (lf 8191264172823892541452) (lf 1859683) (lf 1859683)) (lf 3244399)) (node (node (lf 4228112407) (lf 7822257255745224917044) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1117015860944076896) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 918836583665713159)) (node (node (lf 3288670217) (lf 918839889314283584) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323533) (lf 1130493676490096662) (lf 130306155323533) (lf 130306155323533)) (lf 25502318652) (lf 9150359765465805717532))) (node (node (node (lf 112160656171140) (lf 7527136365566029725736) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466419) (lf 7896125303430559924288) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 1130525565012131902) (lf 136903762043093) (lf 136903762043093)) (lf 3440955)) (node (node (lf 14563860629) (lf 864785693569187884) (lf 14563860629) (lf 14563860629)) (node (lf 4362575901) (lf 116555346821204) (lf 4362575901) (lf 4362575901)) (node (lf 131407143297191) (lf 8781415875692177211418) (lf 131407143297191) (lf 131407143297191)) (lf 3416479)) (node (node (lf 11476967587) (lf 9150449850652492824628) (lf 11476967587) (lf 11476967587)) (node (lf 5436399685) (lf 137999716098084) (lf 5436399685) (lf 5436399685)) (lf 974931) (lf 112156897542155)) (node (node (lf 58827831861283) (lf 1117004869988712524) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 1130511268944838682) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 7084387479601361141788)))) (node (node (node (node (lf 1409359877) (lf 9150548916650155622428) (lf 1409359877) (lf 1409359877)) (node (lf 11068316686594672459788) (lf 136351656640602) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 963886882651390098) (lf 1130494776941264932) (lf 963886882651390098) (lf 963886882651390098)) (lf 3178773)) (node (node (lf 1812111379) (lf 1116985074618417192) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1008911876090445888) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832804045) (lf 1130534362850115672) (lf 14832804045) (lf 14832804045)) (lf 3473749)) (node (node (lf 12483526811) (lf 1080958476085837868) (lf 12483526811) (lf 12483526811)) (node (lf 4362477601) (lf 1008923971389489238) (lf 4362477601) (lf 4362477601)) (node (lf 991333) (lf 8191291208715307974694) (lf 991333) (lf 991333)) (lf 92366090600455)) (node (node (lf 810742502202319010) (lf 98962758123572) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979623499) (lf 1130525561388253192) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 123152013983755))) (node (node (node (lf 13221798021) (lf 7084324435803647606824) (lf 13221798021) (lf 13221798021)) (node (lf 1564849) (lf 7527136375461634375738) (lf 1564849) (lf 1564849)) (node (lf 9003002018649834291348) (lf 1130525563401519142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244321)) (node (node (lf 10182836931262867980292) (lf 8264952087519248678956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705065) (lf 1080969471202246720) (lf 8120705065) (lf 8120705065)) (node (lf 53332689952801) (lf 909804095509102604) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 86321998758028) (lf 864791196093382708) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 7114358874) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 8191291225207982391364) (lf 15906480301) (lf 15906480301)) (lf 98963160465419)) (node (node (lf 15503646887) (lf 9150620987438333214772) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104460) (lf 1130485979774369812) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130743) (lf 7084306414808068325404))) (node (node (node (lf 24740152582149) (lf 963870387090407464) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215908654132547092496) (lf 102261695660090) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777753) (lf 1130514568956166192) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 7822230220957683957892) (lf 7084387488397454164012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 1117004865827799116) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 8191093040436098662420) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 53330676293661) (lf 837768493851426868) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 9150666047623862812768) (lf 954875284410613892) (lf 954875284410613892)) (lf 1657386792661942320) (lf 954868679756480523)) (node (node (lf 97318121824421) (lf 1008911881861857344) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854107422429315212) (lf 1130507970141470742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941725) (lf 7822230220953321111580))) (node (node (node (lf 139275) (lf 8265006128515753967656) (lf 139275) (lf 139275)) (node (lf 3959840787) (lf 918839884214009920) (lf 3959840787) (lf 3959840787)) (node (lf 16711885015) (lf 1130517868833275972) (lf 16711885015) (lf 16711885015)) (lf 3277119)) (node (node (lf 118757323341960) (lf 8486421102795223040044) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 8855446078252865290324) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 936856480001851424) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 8486421107193269551156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 663623) (lf 138003608412254) (lf 663623) (lf 663623)) (lf 679987) (lf 963886874261880843)) (node (node (lf 10994736881380117200906) (lf 116560447176788) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7584096337) (lf 1130525562596212762) (lf 7584096337) (lf 7584096337)) (lf 3293443) (lf 837755298638151708))))))
set_option maxRecDepth 524288 in
private def p28209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc2a785691bda30e45fd810f1c5f38343e9c095182905762198059049238d42c685950a0a069c155807f0382176c2ec85d31c02050c7178e5f041a022c48d88e5126620843e981f70ad204347298bef17d624940ae8e0c9cbf01645d68ba71752180404a81491bb9394e2e9891b11ca24cc41087d30a5e100c08683af17f538be1f483f507e6392c5da8c89191a0ebc10684b70806208649985471c5d10ce1248e350b1a165428281a7055601fc729824518962e3c1f9809108662ebc00e838106fa313c6248d69189a2ebc5f88e1d0bb6050c60381291cba20cc1cf88209cbb05240948e5b810a01a472cc6150dde1842219c4331ca609145c78c4b07020df46278c491caf0f4c72ac03900f110ce7298245171e312c0d385db0bb23804119803707020e141be8c4f18a231241e9836500ee10cc0a04e53848a09242c685950a0a069c155807f0bb22fc46ff85590ace20d2728c02d00e9393e2e9854714d520d62e98b4714da043441a4dff8bb637fa726c5db005a00bc0a24e4b87de0fcc6434e458bf618640424e438c9a1adc3444e3b8ba62dac53681f504c138d60238049186d18060b781ac80ff070412482ab186238d471d807f1c7e09146218e450c02318471ec09718151806016816f034e2fcc71e86470c9a17e43008e430d123194724ce33008e37b462f84bb1c721104723cc5d09e60cc41b54e459722023c6054e439c66193c3458ded18be14bc24581fb075208241d980789c8307d45364e3f8492381e2e985990b1a0acc7034e3b849230c41558e411c7638fa720c0591c6d38fe71980470382021430c85fb0c9238f60238dd91c6f09146214e35855638cc1248c31008e2ec41228055188638d471b80851c77302c0a4814b17e6069c5ee4e3988a212ea71bc16f008e070430c85fb0c9213b40d64e35976202246054e3387de0fcc718cc5f1b0a3172717c9350a9a24e2716cd85191938ae0228e109c532fe46c28bfa9c4f013c00080e28c27184c331c6f10cc5274e2e989d311b607d451c4e258dd6189a711c095063e3752710c31f1825387e31386eb0c31387602b805917e1386e5f8815117b53866022829d05830b040718e150cdd385e34583a69c2b1bbc3114e13888603aa708c0850c3217ec31380e290e3174c0fa854d10e1381e195830e9b03360412f42ab8556381a707c0850c32376e2fd86491bb10aae6ed82ab0bb2094412282329c1b011c6f3cde70109376e1248ddb174231047068c1c9bb7376c0928dfb180216642c68c1d1bf2049c15980f517a1382600f804e9bb7376c60e4e0583c2014a6edce09055608ac633822518aa376c04a8249188205bc7024e0d9c120aac1158c670396089462a816f008e0254104831f04be36040d54e0b8dde1912704c2ab047e38062ec8245046937f63168dcf8de2185a155cc1d1b9e0aaa6f3cde70c390aae1228c551bf237f41558c4102de30746ed8e011c0a381e11f8c669c0b011c0e4831f0356058432286ef0c79380e0b08dd1810a374431e4e019bfa30742ed8089011e2ef45d0802d034e01d46ffc0f5028137f66fc8de18b3216346f04dcf824a37ec6e78c009bf7174c08f4df98ba60c3c11f832a9bef17d4304804e9beb06ac31486d90c9537ce071804f0c461bbc3044df187660e926f7c097193937b61e483ae9bd70ebc64e83c9177937a602280e2831f0a74015818e9bcf06ac300864c9bcb048c6f1c0150761378612482b29bbf1c14366c6f70d99377632680850c0218720d3c5d31bad067e0cf800f034d376e2e98149029630046eb8be89bb305bc0d54dd7815e048a6eac25f1ba702143308dd18dde18526e7c125024e04a45e88bbd006a01d26e6c3f107da1b766478d851931181630286dc9b97174c0914dc98b1a16142e74dc78b5a11dc2e74dc5890a365a6e1c5ad0bc1370607782b29b7f16cc2f74dbd819a1bd62d786f49b7716fc6dcc5ab0b99181e30386f38de6175a6dbcdb10981368e2dc836908891bd614082a4898b175c2628da30de936d62df8d969b67130c6d8c6b90c07180c37a85d69b5f36942614dad82f200626d5c0cd1b5316ac14182a49b4f13046d2c69b1b471bdc35c4da1819e05026cfc5ad082a11e425080cf087136761fb85649b3716b414180d5054936662de847f1b2f16ac2e746e58dca160234ec6ed0d3936562d585bb0b99364e35886bd0cf5364634c86a98e061aa26c7c4450d321a8e38186a28ccf1bb43334d8d8b2a161c6b34d8b8b4e118c20784249b130b8c12282e69b0f0cfc1d64d85867e0ec2570c5af05452b7656e8ae10a0e14645714ae195ce14245704add95be2b742878ada9b0709846c0c6450dde1982173c5d305cd35fe14182a29afb175c36186ed0df105e60bc817b0b41107e056841e9af7126c1ee4d798b1e166c22b440187c610026bbc4a9098935d624d83e09ae714fc2f045d18b5617426b8c1e500a535be061845b832a006222ac45b0b221152264c4c90bc135b65cc848b173d35a619c8d689ad70cdc1b84d69878a0eb26b3c4a30bc135961cf8d63891e35862eb86a91abf1c0c37946c18dee1b026aec2191ab7175c32d86df0df516262cb85890a7e356624d85e09aaf0e7c24a4d558e061c026a9c417083200626a8c2eb05a5353e2538d4d8826123a6a5ca9d08ce2ac26a4c2570431351e1fd83ff15b1) (ReplayFast.packedGroup 6 0x24cc283892c8c8b0c044f24621834e16642c682b10c4209c446c46218b32163415885850b9a28b451d85191471077e2e9826511cd02fe3398621017e19142e986470b3216344e88e7703be0aba323c5850b3216342e989d1055e077c15185cd12be0aec5394621817e19cc3108645834e16642c685d305622742310c0bf0ce6174c5fa8bf3064a187e18b8a4482fb191c0ff40bf8ce602fa0acc5b7095617ba05fc17d17ea372c0be8bf5034e2f7c022820904fa311c30f8c331bb2193435b862b017e19f4342870d0136038c07381590b6e17ba30fc1a70b321634158861f18b20c944f2831f181d187e2c2859903be3094151894f031628b2181cc6f07de31e213ec5d3040e084e0098dca82fb191417f85990b1a0c040be81a70c3d05f610485d317e205f40b48206817f0bbc05f82ff0c8a0b6413e862102fb08242e98bf1040e003c00b817702fa08ec12383b117da2fbc5f98c0117f6084c02381ab00b60fbc5d3864d00f21adc1d9861d0d1a0e9c1978bf707a62ff404c83030109191617f8645060239dc10485850b3216344e9832513ca0abc55a81bb1576173473cc5091581274e2c285990b1a077c15785cd13ca28ec13a89d30a3228b273bc5850b3216345f682a30c160abc0dd85cd1cee26d44dd8509138139de0c583271569191617f86218602069c2cc858d0c3f0ac4305c32713c902fe17782d505ae09fc13c860b0ce62fd45c986211766069c5ef8c0f029639d45e5804501c6188c31486ef0db2187c32580bf1bb200ac61981e118491886108820d184a079462c460b8ce62fd4607808f1cee010c02786090c161bbc37886450c42376461980bf176608441068c2503be316205fc5d31cea2f2c05f8125023d39d62e98e749cef174c00e801f17662f2c73ac0a902720482739c05d028d19ce126823f00fd181e30386729ce32fc42978bfa9cdf00c40294e6d839230e2735c1c917dd35b66b68b889cd3028470b4e1f87e20fb470f4e6783a6307a5d1c0a91b95049e7338e691746049c5d34e69825e04a45e04e6797862fac0958ba89ccb30540a58be29c7f301c0a4814b17e2069c5ed4dcf810a373c32747b99c7e1ee45d74e6387e60fbc1f48c2b176e398601680529cbf31346c28c4a9c1f011c7074e53875e30ac1d9801d00d139060238dd9035e13cc6254e3f84260834610460d8c7e1bac3064e09808e072c7044e3b8a5e30e2717c3ef07e6387e61c8d85186d385e0228e0d810a387c0754dd38882110c25d8c3e9b07151c1314d5f8e0619ca615cd85075e2ed41e48c88975702540488b8a96d7198c13047b984162eaa2fcca390a9228ca03fce3f048a01fa0a7cc3909e6321a03fc14f049201fc3dc85f91871184e309806a8f33374c13045f984920aac6c285fa8beb2fbc5fd84f31b0a2fe203fc1a7029e0924155807f09da2fba03fc2ab0bea053c03f82490f72069c70e852f0bf230fc71c85fb89d630da2fcc3ef09d2176c2cb858502aa122c59f85f9186e35ac1b98c35089e0d4c2fd45f98f320cc41d5868b0bf2185c042809518091b862c085d71abe1b82472c7010bdd20d62d18dbf0e03175c6af87008fa7322471c8c9a8c8f193c2fc86471bb11ee60a784ed05551be637c85d68bf710dc57b45f5834e38740a782ab00fe07041248c2f17e2011c2798c4b1b0a38e42fa8c4d18a60fbc0aa848b010a185c30c85f90bf61a2c32481ab09e6312c6c28c4d07de00242a683aa82bb00dc03a414f834e0aac03f81c1049205746c28e39029e09146178c5317e231341fa86d780b617d40238e3918a605540fbc1f7010917d604a8c06886737fc72841f78c3217ec32481ae829f057471c81a7055601fc0e08249029e07dc297855117de10cc61f455180b2011c0b7860103f6191c378864e88670aac12481c100fe05740fb852f0b2a1634245825989fa2d120fbc0591c7236140d38bfb1872325c0aa816f07ea38ba0a7c0591c7236140d381c10412082c10681f70ab6095c12c814f17f630e464b8155008e18041fa8ddc829f07041f7852f0aa2053c02384330f31053e0e083ef0a5e154402c814f0bf619243008bef09160cac552414f8c3202140aa814f17d5154602c8bbb185630fc64d8037008e01e430083b307a6191c64185f9065e385a0fbce39034e07040fb83ef0a5e154436b85fb0c9217d461f80470c0117d60e085d90ace1ee45a586010867122c5f741f780b2361461c80470c0219242fd86191b0a069c5fd8e39192e0fd40aa87d301090576155807f049217642ca858d0a0a10cc0ae85f50ace07da2face4f04ae07d41958aba83ef174c7208b6a82bb05742198059049238d42c685950a0a069c155807f038217640fb8bef02de180432286470bea17e4330864f03f614bc5fd8ded0ad22ff404c855b1c7507de2ec843303ee057402c82491c6a16342ca8505055601fc0e088e50ad2360c70688350ab630ec0b786010c8e17e4327854703f520d641a8073075d383602c85d31922392c61c80990ab605bc7068b47021e29b2472c43302ba01641248e350b1a165428281a7055601fc0e08ded11ca360c61c816f0c02191c2fc864f03f6151c41a8dff1041360e297855916d523962ec8566904330e45cc86010122360a0fbc15d08660164124858d0b2a14140d3807f03820aac2ec85d312362394499882103ee)) (q (ReplayFast.packedGroup 6 0xdf461a8c5b02de072c0d64de789163abc72f4c7d848e092c1208043189a317c61c80910396379c2a98387190e35ac1c88c7c9bcf05bc2aa84e9095e0cd21f3c24b0482122c0aa80571cba0f9c6c283b10672379c1c0838b18f5379e7708c8887cf010c6488c5f1872024c1f3816f0396379a72ec24709163972770c37d18fd3b061068e9e9cbb397472f4e5b9cb63b041268c769d830b3c1238c529cb73b0472d824d1d85396e760848b021a043c02b804307e23b841fb824d1d4231bc043801d075e0ecc72d4ee189163b042ed85d91dc20ebc1d8833907c2017412683811d413b861268c6e9dbf05bc0e78de69d830b3c76f82471d813b7e1678e5d87e2122c02b80431dbe0fdc1238c4d180e3b5c1d7808f003a0ecc72e4edf8916176c2ec8edf075e0ec419c83e100ba0e041238ed69dbf0e046484edd8882039276dc39118d13b66650844317d13a8663b8c711766122c7504ed798a62ebc627848b1bda313276acc8f1826392c1f4812918553b4e5ef8be31d4e0eaa745c5e91d153b4675e8c469d6f0b3c297848b091a07f40ff8b7f0bca0bf475b4ecf97ce122c5f14ecd9942122c36e4ecb991e17a46464ec997d20fbc5f14ec788820dba762ce5f07de3152761cc6b18ee36142458c6e9d83397c2458c529d7f0df419c8c689d7b3ac462a4ebb87660eba75cc04301c93ade0b981710dc13ad63868e719ce230021d5c52f07553ace2f48c989d6317a46294eaf86fa3122756c4411d5702840724ea985fa1b82753c2cf000e002408c83a303fd3a962f48c649d47361464b4e4b9c96323c1f58c989d4337b46374e9f86360b3c46f4e9d810a1e6430a86ef0cc2389c623820b18493a6e70e8bf102de0cd2714c3ed07e238a20e8c1d106693a661f683f118de3a5e6c28c6a9c5b0df464243339c5a325a168c37d17ed0b2e2978a5f07560b2c16885e3066537762978a5e866b37740d6433386660cd43704e8187de0fcc74046e38dee1b8c2c048578602215a010c043038a00840274305859e0c1274ac1d11b993a4e0478e9183963732747cc55044230b2746cd850762323419c837d19053a2e2978c969d13007400f8bad1cea2f12743c37d18693a161c88c7a9c4f0c6c1314df3819a051a6e6c0430c1e1adc32681ab000a000c6f9460f8086183c3158e2687eb0fd46e64e838ba60c044e44e81982a36146094e7f8bd2315273ec3ed01091a063468a448ca71adc329422182ee0882318c15300ae0c1408986810d6e18c272cce59010939ee30b80849bfb0b3c0428dfd022539e612085649cef027c04e8bef034e2f62712cc43059e3162110c5d30442081a306c60d02c1378620984a70921374602c81f88f8f1f1c0424bc19b9602a40a348958bb6174c006803b006e22525c4c7050ceb1bdc33a45cf8086023c0a5816101c6389431f411f8b9e2f0408f81c117122ff6017805297131c345c44bbf87022ff25d3c5990b1a0aba386c1dd023d173e05c811f0bb61c3415c82bd0b9e05045d3832b1582204c24280bd15192e9e2ed80b9023e1c3415e85cf02820a745f68ba708fe121c25a8bff16d6049c41184a9104d2e9e2ed81411072049c5b5c22b02b9173e05c85db0b0a16342cb84390b9e2c3405e814110711c3605c85990b0a0a9408f870d0a562702386c9a30b0a16342e7847f090e266425a84ad17fd17fe35b85fe8aa31c342a849d3801a00b444ac147024121ce6e881648f8f1b6430d470d8d1a187c305c2ff064d15462e989d10aa2047c2c285990c16253c1528ba3049239ac11f8bf28c17047c176827905aa19f4342870d057a28ec2c2858d0b9e11fc2438a1102b228922a8c5510c151c7e24887050d571bdc355469b8a8613f22a8c11f0ba60c4418785850b1a0afc51d8a1b0b9e11fc2438a11096a12b463b427f8c3a02120efcbf5034e2f7a08fc5d3017e21cc08f82ff0602077a08fc5d3017e21cc2c28599023e2fac5d18551054a1c1442986f705da09e433a82d4823f047c05f827f0ba621cc2c285990aa237e438286f70cea1aac34d80b9054a06a4429469b817e227434d80ef112a104c25684908d372f4c5d18bbe8c8f1a9c35e870a85831bdc34d427f823e174c13f8311061e03846f0427f8296174c05f88730b0a16642a887050dee19d413f82f105da1f1c42980cd054909fe2e980bf10e61c7c16a827f04f20b022a8c89d0bb615444578dbf094a12a425688a1112a11f426845518b0a16342e7847f090e22540ac88a083bf0c9c44141a985da09e416a411f97ea069c05f85990b1a0ac443340bf817e077c33981a9034e191c5ef8c0f0296011462c85db0ba6048c08f80150152051c4e9855092670ec4637455198b2311c02c8095076231bc499824b186615440b784e903f61554327855716d524ce62c8c4700b224cc63c49d3834e2f7c0a5804504fa01cc12383af18f231bc02d893387de388a323c1a71266191c2cc858d056124ce2cc858d05621a3618885d30c8a2742323c3250c3f174c30f41a98ce6077c32381a917dd191e32381bb17e62fd42c2858d064a173418b8ab51cf22aea323cbf317ea174c19283170c3f191452241a983be19cc0d4832503be2fcc3398bf50ba6187c3398bf50b321634157864483bf02fc339826503bd18860dd82ae83bf18845fa81df0b32163418088f711b209d449c82af0376) (ReplayFast.packedGroup 6 0x186437786eb0c22189c1c08c7b0046042c779823d18ba0e2c615820d00d5042e0fe817d07620ce46c284b7065a12ec220800300ae054c02180850c2a1bbc1c08c7b0046185c37885f70c2205bc5b9800b17c2042c2268e53072a322a1c0c38108030e141be8c81099631fa0fec003059e054c0be80570086100425d84b7088212f452681fd190e38e45f180a101ca188c31486ef0db218f4328868d182a059c18d823d18bd1a365f18c3902de07fc6e6854f039632641208c5e83fb05f40018401149a12dc25e82cf02a6015c2e983ef07c60e741d08a4f0d1a092c34b8c9d0c4618a420186ef0db23074538863d0ca208f40b381fd04ae319a346c5d305fe16642c6868d0482392c71c82b713a11a3617f85990b1a174c7348e39056e1a341948a449cd30bfc2e98c5d18260ca4649c31b14892dde201856c949b12dc1f581708803000c0a9817d00ae010c04286170c321bc4375862d0c9e1a2c3138387080205b46438e391d5a2f8a200c38700ae054c02180850c321bac313817d0976110434b824b08022dcc6438e3917c51a5e25d84410086172e7558b76880305f425b84bd09761104001805702a6010c04286190dd6189c30b86f10c9e18543778697059e12942c2858d0ba63bcc0b781ff073e2dcc5bb81d10aaa155c2008be50996100c2e58a4d0a2629425f2c7d317c9074602181d096ef323c71c8be896e7054c02b8e6883a313a40e84171870a0e0464984cb192105b6167815300ae1234753852f074e07fc0fe83b3000a05b40b9817104121794089812505fa01943708b7316ee30de01b807c8c27132c1c28c9e8007054c0be80570ba6000c1cd8d85075e0ec41d9801706723a1c2e78243048e081c11d82091d261b7461b8c5d18f60fa40e580231856184c7734e939b0a0fcc6414e87897611041d88339065a361402185cf0486091c11d80850c321bac3438c831d0e3ba461b4e8780863a1c1b545cf87363a8472f400382a605f475785cf00060fcc72583ef1d8a38e41218ec91c5e3054749823b18bd000e0a9817d00ae010c04286190dd6189c00182431dca312c71c8ead17b53b961218ea1896e0e141c08ea08007173c0be8ee50476000c0be815300ae010c04286190dd6189c7778ef3808630dc71c8bd91d5b3ab425d4eef8086021430c86eb0c92189c30a86ef0cc20bfc2cc858d0ba612ec2208ee91c720adc77581cb1dde081c104825f04c21a34778c545035d3bbe30c86eb0c92010c00b8169035a3bb627483709dd7010c0748bdc9dd3185437786610c12174c62e81cb1dce082410381770042309a773c25f0636304a001c05702a6010c04286190dd6192430a86ef0c120d9c7738c39029e317c0e581ad0006013a773c0571dce12dc1c28381187b30f42658c3a9dcf0cc402180850c321bac3438ee69dcb015c0a98043010a18643758687189a30bc7748c4b1c723b945ed4ee980860cc4773c4f31dc70dac22084ba8b9f05f475782ff0b3216342e98c551932090c7718e4b074238e415b8be90d1a028460e89d1021a173a771c15300ae3b8c6478e3917d23b9625d80a10882385a771c3850702327c64e8edf899612da747c6150dde182462a8243188200847474eaf8496054c1208eaf1d6e38e41238c2f18863a445ed4eb79d6e0f9e1f583e69d5f3abc75b8ebf897611040a980571c72091c7348bda9d6f091c6254eaf896e0e141c082471d43313c2658c5087cf091c626417d87ce3a341f3817d011e306a742cc3f194216542c685d3191a1414716c4f314d505f60be83e71942325c1f78e2d18ee3a141248c3e9d0b0f9c1228c5300ae010c60d81491dbd38b60be83e719420fbc02b804302a6021430b86f10c5a193c716824318a614bc1678eb703fe00140894e2d82fa0f9c65083ef00ae054c02180850c2e1bc43278c3f1c5a314c29782cf02de07fa716c3e7187e05f465083ef00ae054c021823b18ca072c6f385570ab6326c20483b31c59396e29686e09c5b0fbc04286170de21a2c2a38549074e002419a4deb8a9206ba6f3c0850c321bac32485d3186b1e64104820702d206aa1f3c17d07ce379c61a8deb1c5a021c04982491d4138b66f3817d07ce30d46f583f502aa015c02180850c2a1bbc3088e2d049231647618381003a3a82716c23d186937ae0aa8057047a3abc11e85e907ea010c04286150dde18446c28c8f18ce0e046f5801d841a3aec00e4c3587ce05f47168c350122021c0498ea1047e3a1261ac17d07ce379c7168c7907620ce46c283f502aa015c75f823f1cb630d4743c4f31d0d3afe7718ec29cb730dc63e8c5c9bcf396c1f38de7048a0ec475f8ec29dc70df46344ee18a8e1524727810d106531e61558c789bcf0f9c1d883391bcd3abe04880931d0b39746f68c609cb705f41f38e2d9b0a0ec419c85e9190738b4647401d803a01aa1f3c48b02fa0fd40aa805707ce313472d8c6f049208fc7228c829cb7122c0be8eb287cf05f424583e69c8b023c60a4c839872317c63ec1cb1c1d0f9e64c82450bd231ba0bec3e71d1a0f9c72d80570086325c120824b049a091c6328c3f18ee314c048816f0396054c63e8c8d19060e840be4c8380860cd42748d6b0722320a63ec3eb09de0cd21f3c3e70916055402b8c7d1b0a0ebc1e283871d0930d602183f11c8a30d272ec091010e2ec261ac0430c92))) (q (q (ReplayFast.packedGroup 6 0x184c02b804302ba021430c86eb0c4e113c6208ef316f9113e196861300ae010c0ae80850c2a1bbc33081cf0006072c0fb84e9089e174c2a6854914be0c04131444f991e35ac642838f06e6113c64f432d8c26015c021815d010a186437586490c2e1bc4327862d039e0d9c1968a4f059e30cc63c81cb09e61802527c58d0b2a141400180570ba6297c08c811714ba001404f81250a9a07e45e88c830412083401e853180ea2ef2196c58d02ba16541b385050c26073c00180570086174c1968c33188e31e40e584f3168a0cd40b48547070b081c1048798865b0e5c0ae861300ae010c04286190dd61a1c1c28c41065a2df21c2c15d0c26015c02180850c321bac32481cf0ba6072c53683850aae30d21c2c58d0b2a0d9c2828003070a000c0108397149e0d9c02b8043010a185c378868b190635a464c83310a6129b61b38e4118a9293e2c6859506ce14142ec8c3b0ad232741c2c4f3149e2d1a0aec61300ae0e1c1c2815d18d630cc0b781d11ad63b6a0aec0570086021430b86f10c9e18b40e78003059e046408b8005024a07e4104820d041631f40ae4385870a1b761238c46870b0e143098387039e000c02b80430b32163404286150dde19841238e5f185e072c36e855704c60abc74146dd80ae010c04286170de21a2c001855503a210240048df08c27054c0a48c0e82bb2eb40ae8c1e8a630e941d98408870b0e5c1238c4e839f0e5c010800318c20e142988c67049201fc61886131c620914621852f039e2272309c2491862319c2ca858d0bb2174c1b384f30a0a2d1452e8e3703e614bc0fa8c5f123637b411a4531870a100617f8543100d0e160108057008631640a98401010a18643758627070a317462c8c6702a629c21c2c02118b2054c02b80430802021430c86eb0d0e185c378868b072e318429882430c260e141658edf18c514c6633832d0db91006125802118b2054c5bd800300ae010c2e98c31010a185c30c86f10dd618b432786270a623174718824714da310c712840118c914c60108c5902a6000c02b82471c4a04641c2809f014214c2227c441089e2dcc5f44b7d8bd230fa538cea514db12ec22884411dd5293e2a38b448dbb31647528c668d2f31942218bdc8c2731642f48c668a632f7463180f71791008611e802089e3174c6468c53194236141678ddd192d0b2e00180571942314c7468c9702fb0cc41d5415582a6055463b4021847e000c010817d04820c0c0518e9682fb00840018057008605f463b8c0f0292090425d80a30882021463586191c721bac5ef8627187905f60108b7d0006015c02185d302aa090463c80850c2e1bc434580a318d63614637823b0596311a051cc79186616542c685d306ce13cc2828b4514ba151c11d8b47188e099c0fa891a80430e5c00185990b1a054c01080a3096e090425e817d070238e415b8e8309e2153c50d44f18d2e188c60e86ef18fd0e0625b8e4b191235a42658c7b071e322a0bec4b706ce0fcc7258c9d014b35a41c040a384820fd465083f307de3a8c765402182a60e5c02b80430146090404286190dd61a1c31380a5065a3bcc051839702a6015c02180030482021430c86eb0d0e189c052832d0c2a1bbc31e8609096e12f425d84410b3216345b980211c720adc5ea8e8302cd00866098163004204940948c2716d62ed2052c4b7193a184c34b40a3848205f40a980570086090404280030ba6028c1b38d8509e202941678e8b14bd13c60a980570086021430b86f10d16193c31680031d1e1b74167816f1d4e0e9408b81f907660194092820900f62ef2051c0030b2a16342e985051d96028c2798a5d059e02962f4823b18a5028e30b86f10c9e18b40a9800300ae174c6508b811d1e0b3c0b78117023207e452e85e7014a028c17e84f10dc110060b78a5f022e04640fc85310bce02940518ea883ff1bc4345417d987e17a46204003800605f40478091181e08fc605417d82fa09240be8387000631ac6c2824b060610020bec397070e05f425b84bb094a07fc5278a6d14e2132c5f28e391c0d31fe31e8166987b028475c4be58b1a165c22c80ef1bf129c602b8c3b18c232245f281cb1b0a054464883ef1c1e09146274a6d847e293e0ff8543070e000c63584011b0a0c0a0ffc00318f207fc403c24d18f107fe0be8003097612dc1c384bd0882015c6198c6b181e361471c8247029231bc5ef8c4708020e84050816f1d72188c31486ef0db218f43288163021a07fa346c47d08b110061c3817d097611040018057008631ac71c8bdf0142054470643e588fa1352196c4b707ca0cb419883b102e10f961f984bb088212dc021836b070a13cc61e438b8aae15242e98e4f14d9000e0be85990b1a174c17f8003011e02440438093181607f41678387047a30ac60a8c131c72090415b8c1d0a5e27420fec23b180d05b611d8c4e821718b4327868b02d9000e00182cf03fa0e6c6c2810b07ca0e2c11e824b1cd2153c36e438b82fa0ec419c8d8518f612dc0f981090bb617642e98401048231741c58c2b00ba083411a8c13028604a43e64401875e36141cd81090bb616542c685d30dba14141f48c2b191201742018ed502863b8440343e5821605f40fe83e5072b0ec419c8401096d0e06265838506fa3202085c17d03fa12dc1d88339075e0ecc6c2800302a6015c02180850c2a) (ReplayFast.packedGroup 6 0x16642c682b7000a000438683a102f90b460028e9517b9008e0028387059607ec1238043004630c46178e89187e016470f80850c2a076c6fb4023800a0e1c16581a703f6174c09182470136005401181cb065a0cbc1b882d11b9a2f8a197cdcd17c10b460b78059008613a40e8860107da19345f386b70c1d008e0028c5f18ba2f74011805b1c2e0b442208374865b37345ed42d19886008c0b781d0859700045f98bfb17f22fbc04881cb059612ec2288bd302ae3732165c001048e2fc402d8bf30122000c5ff8e2918f9096661c8e9117c508860ab814d17a907ee04780911815056e5ec8dd301c9039e2e981230152310c5e38e09185d002625d868d096d0016000870d0ba609040028bf518f2048c00a80090a5e24ca004c0050476311a002c23d0002174c00280091b0a0ec45fc801502450026002824100021c3402185d30012069c0918015013608ec0ad84bb088207f4110852f1872321c5f1816f03f6039a110c1a7189a2f6c0ab81d683fb010c5f48c551882323c0ab816f010e07ee31486d90c963bb40d8415b84760004001815b0126075e2e981230136069c000870d0086016c1f7852f17b6038c31486d90c3602140478c0682b7000400185d30246026c0d3804318aa3284043805907ea18a436c861b02b60212004c23b0149001600080050762005419c8dcb05a1001600284bb088212dc1b382410b1a165c00481a70d1900261b38e4b0002010c6008bef17f60294279833104420dac5f6868902d6071435b864d03590016120800100120ec400a8dcb00090026120836700021c34725800904763af402c8e8b02db174c091809b034e00040018be91db2385c0adc08f183902960008eb4812717a419940878086038c5f4408382ae2fa45f1804d8a5e2f6a010cc5509e630ba004c001000b30042f48bfe8007055c0ad8be7034e2ffa000c003000202440498005001239746308ded1c8a0934155807f048a310c297804d1139002611f8005800202440478c0b047a029400180010122021c0498009004216542c68083176631e46f68c6f0a5e001444e826b1696152412c4119986631e42ca858d0a0a31ac2798b448107174c00180a5059e16642c68005010621b2052c0010122023c6058001011e07f2041c269055e0572010c5950b1a174c6308c71193a05b41678a5f0a5e15346488a5d1b0a08f4282400984820004048800318b205f41258ba6800b0134000c0030042000400280830556092403f800707e638bc1228ec503960022041c4010009008e62f83ed18c9001600080210006174c0028023000e020c1678a5f0a9e0ca460e831b1481020e000802307ea0e5c1818c7918ee36141f983808047092c08c80050002020c02180a503ae3a646198c7718d6072c25d845108822f7c0508eb90c4618a437786d90c12192c0278601004613a41d241d7800600840e7cba702fb0c940ae40a582fa0464002800107d60fc40e78c7718de029425b41cf80020fc41f583970042000c16781cf072a29320e7c1f30bb2174c64b8ded046a2eec10688e082fb00140008397000616642c685d318e2092c167817d1912361464883ed0fa60adc4e4417d80020e5c1f583f119220e5464d41198496008462c8001000616642c6811918ba38c41f68c651c720ca415b815d9d06277208cc001072e00841f583f118be0e54632400580020e5c01080030b32163400283f5000e00741f983ef1d8a090c199838106523a046c28e39056e31bc08ac31b13b900762cc858d18f231541218329183a0c6c15789dc800f38cc63340058002091c62380051cbe0e6c1f68eaf18a500161f883e70b9e314a000c0210006073c00080050556092403f800703ae0026021804b0b2a16342e9886d113a15340fa852f0a8e226c4108d850a09001e0108001000a092403f82ab039e000c02b8109008616542c68245185e072c44e854d113614141b38e5f0dae386c0fb4005849a00060e783970006015c02186130002090c04286170de218b4327868b02ba0cb400e800518f231ac6c28c6f0a5e0eac1d4800700120ecc08a81fb024a0824106807b1765001630980570ba60b3c52f8119022e001404f80a1024a07e4104820d041630ac1978ed30bd214bc2788e39190d0076196815d072e184c02b8043039e021430b86f10d161854377861100060b2c6388c7902fa31bc6f6801d17650b2e196815d0c26015c02181cf0002090c04286190dd61a1c30b86f10d16193c31680030ba60b3c52f8119022e001c002809f024a07e4104820d04160cbc2f4854d1dc60b2a197cbd1177a30b401d8074865b057430980570086073c01080010486021430a86ef0cc2000c62a8c47064a0c5c0eb8d831549057612580018c26073c00180570086057404286150c2e186437786f10dd61824316864f0d161924196838f000231ac6198c791b0a072c6378601075613a419783a59ad631a2000c003072e184c02b85d3059e297c08c800503f2083461580011c763102000c61300ae000c16781190002010c0e5804e871f0cb41cb861300ae010c042861b0db21ad430b86f10d16073c001844f18e231ac6198c471b0a072c6378a4f1ad631a419783a5071e0ecc1b98c73080e110422584bd096631da527c0850c2e1bc434585d309d20cd40b48009040e0e9410483b30f32155c204444f865a)) (q (ReplayFast.packedGroup 6 0x6c6378c3318f22f7c29780a1008e00045c983670ba6274450d810d1d861fcc25d8e4d088203ac31486d90c96376403fc1c100a5006e2cc858d056e174c167801b18722f8c64c804702de02844e885e90a9a325c0d884bb0c9a110402fc6b70c5603aa00dc5990b1a0adc16785d30e8a27244e883a10916013429783a301423104650816f097611045b980eb0c52189c36c86eb0bfa1944317800b03f2044c00d805f041204942984023803a09042cc858d00060adc2ca8505004631bc6198c6b18f213cc2978a328047163412085950a0a0074025859900060adc2e982cf004632640a789ce80470074120804b0b32163400182b7059e16342ca85050ba627444e7852f188213bc647401d8482012c0018001171e311c6268c2f17b6315402380a107de3ac425d844116e603ac31486d90c96301c0448baf005a014c6b881c1001330840b581aa800b0b34163848d0bca396a001c0030482012c00e8e3906ce00240118c6f181e3b0c63c852f1bfe001441181291765008e71c8367009638740118093059e38e42e983ef0a5e1d7452f848b0216306c3788617010a02240028bba80470b3c71c83670ba630747668dff000a1ffc0948bbc804332842ed8020803b16342ca85050012174c00e8c6f186631ac63c80a309e614bc011401d8b1a165428285d3059e007461c8c87193213cc2f48c97097603bc4e7401d859e16342ca85050ba6007425d844d00fe14bc53584ed0bf501fe6478383193d0076167801d0a5e17a4742401d8b1a16542828c8f1942122c00e402189a6008464e404b9ce2047a011ca6b021a37fc41940218ba60b3c2f48a5b097e307200ec5d3059e17a452e84ef1881002600085950b1a174c5c68b9317322e84167852f14be35b471c85051c5a2e5a001cc4d048231541f78c2f008e00045c78e1d180e000c0428089175e00160168dff00a60994728400398aa0fbc61780470c321bac3438ed11c7212ec6258441066200841b54001800609242e980091bca000c0008005048a2fc2002c00500022fcc5f781cb001236145fc839b00061c342ca858d00460aac03f85050bea21c44208e011bda2efa004c003048a00740d3800300460aac00480010e1a38fc2978e64803b000c1228003049a0292004c00900060924001801d047e07ea00ec01d0006000438680230a9e0aaa011c24d000500760018245003a016402d8c4c803b0004386800500060074122824d02b60aac02180850c2a1bbc30480e70a5e31f461c401d800a000c17f800117e62fec5f7801d07de201a00ec1cb00022fec02d80030086021412286191bb62fc2002c23f000700042e9800317ea048c00a89330002000c38680051866090c623852f049631e2002c0010006077c002814b181d0016002800318b200040ef8bf50ba6048c0548bcb03f6382430486ef0c46185402d809b0086021407283ed088212ec63b4003800600266c280010762005419c8dcb17ee0df45fc400380021c340118003048602940d380830046000c12180a50ba6048c054809b002a00140fd81a70012010c025801d190e2f8c6268059010e02141fa8091192d021e02186190dd6189c043401d8046000c12180a50ba6048c054809b002a00140fd81a700021c340ad80090086012c02d801d010a392c1f683ef1942024625d844b01fd0076000870d0486013402186190dd6189c00e852f1896021e76380e4803b1854377860900862f4400f81db009d000e0048023000a000c0d38221000a008c004800303f6069c00e82591c61007601180050012000c000870d012207cc043800707de0e8400e408784fa082402d85d30246026c6fd812503f6069c02180850c2a186437786eb0c221824313808702da05c47448067175a013c1128e6682e3016c02180850c321bac32486150dde198410480010e1a072c778826082db010c0718bdc8123174c091809b002a069c0eb81fc8007000460080a517e62fec5fc8bef00b60fbc0488157000638e45e9409183960244000870d0086174c04286190dd619240fb81ab0a8a05a41c2400980460014000870d0012090c05281a703f6020c05283671c9605b40be8171096d05f62e981230136069c000870d0086016c02680850c321bac3138edd097505b605285d30246026c0d383671c960004386804302da016c04286190dd6189c026817d0a5e3b64072417d8086384c629404d809a2fa20b6c043189a2f8c64b8059088638320adcc5f188614bc6334009804600140be81a704420014011817d0b1a069c1b385970012008c002817d034e07ec2e9812301360d9c72580430596021430c86eb0c4e056c011800502fa069c16585d30246026c0fd83671c9605b40e842cb8b2e16341b3845d0b2a141402d8c9917c6325c0a784430f2105b60e5804302da13cc0fb41d198be2f7434b805b1c2d05f61b38e4b000230045fd8bef02fa05345f5417d89e6016c0008bf30396024402181f68047092c1c380050596069c1108005070e0b2c0d381fb0ba6048c123809b0086008c25d844103a230bc5ec8c3900b2039431486d90c3605f404241d1800a0e1c16581a703f6174c091801503a20b440e58371065d0b461b88c5c83a3008c25d8441000a0e1c16581a703f6174c09182470136010c27482d103960cb4300805902de19340e886b70c5605f40758be282fb) (ReplayFast.packedGroup 6 0x28604a814d008e021430a86ef0cc20734713407f8006001c5f98beb012a2fd40a68bef008e2fec02d8bff1c52021430a86190dde1bac33086491cd6389c0fb85571bd613a42aa8c0080bf011c2aa824709d23a6a003c0071866000c62c804718de015c6078149012a017c63c8303010a1854377863d0cc20c7c0e482630aae156c638807f0815017e62c8c0f012a05241948c33008e015c18f81c901fe31dc075808507d631ac02f816f0db9017e023805f0aae0282075c0950c2a1bbc330826301d61b7207fc0570ba60fb42458dd514822a940fa86dc814302540a48001172612dc25d8e39097a11045ef80a101ca188c377863d0cc2058c1308125025208247288bb280bf0524023855509d212ec71c81ad08822f7c32680a100bd03ae30c86eb0c921854377863d012a052407580470aae096c2aa84e90c01021e1808086814b174c16780a48133174c6278bb9059e083418b88de8107020c51a4091891a1b82011c5d302b63894340401d8ba62904522848b0a5e3282003c003065202440a980570002001c5cc8c3918be326460a8047063602547598c97003a017425b807f0c821b6430d8665010a398c2a581c11c4d007662f8c15012a015c2ed8bb7028604a440984b70a9e12f4439400780060ca40488117000e007404c8317183a2dd42cc858d0ba603fc71c82b702ba187c246852d0046271207fcc1d16ea30142ca858d0ba6141460984f31546290c0028aba8133054c02b831b012a02646208e2f096e01fc32086d90c3602140228e351c722f6204cc0950636054c02b804701320fbc089808481d701fc25b4099808e025418d815300ae12dc25d844100fe18fc32086eb0db2189c30d808507d6172a03fc4bd02cd0076001809101d600740a880ff005a05540a98057012a011c1f780850c2a1bbc330863d01320c6c03f80530382059c71384bd0aae102a03fc3ef008e054c02b8c9b0ab601fc6f3415581323282075c3290bb6050c07581518132306a075c5d3063603ac04c8b7f1776053e094880d0fee001440940eb99422ef424581291019001e0a980010bb62e446188c0b000e319c023809918ca053c01684b70976110423e84d502aa054471c8bdd00a602840e08df501d505462c6859718ba11642798e491c8605420aac5d302d205ac10382251845054602381b0829f011c0a980571762022404286190dd61a1c25d844116e62f7471c8e46822f000c048824e821700042e98ba1171e2e2c29782cf1925024612380030b3216342e9809118be042c62640918006054c02b85d3065202446178c31180a0b3c18d80950eaa291452083a10916021461f81138c2a12dc37784bd18fd024600183290122054c02b8047022612dc25d84bd0996110408b814f059e05bc0a88155005a073c0b68c19062e174c522839f147e0f4c1c68c1082db011c2e9831b012a29141cf83a1147e100c2aa805309d2070419a4155899600042e98b8b173a2eac18d8a4514820e7c1d08a3f16e60f4c5c38b951c720de45cb4151800602440238113065212ec25b84bd022e053c16784cb1816318c0e783190ba629141cf8a3f07a60e3462d414f896e132c25e83290ba6310c6038c51063602540e7814f148a0e7c1d08a3f1d7e0f4c62583791891053e0a980570b32163408681650c821b6430d808507423adc32281199c720ada08bc441008e054c02b85db0bb2174c11a8143022e0b3c0b7814f023205445d4820d0116239c0fc83a11b9d05460a882cf0232176c0a185d30636025474f8a450fee08341d0812716e603d45d241518002174c5c58ec11705053e16785d318162ec409483190fed045e0a9805718862ebc603812901160c6c0b28813101a19041d087c68227011c001832902a6015c2e98113022e0b3c0a781cf0916306c18d8095148a0e84042861b0db219fc182414f8132319208bc05d07ee3b5c0e741138bb617642e982350286044c16781170232122c60d8ec1177504662e98a4111c20c6c1068ba8822f174c6058bb118ca04a424587fe8227310c5d78c0718a604a418d848b1019024600185990b1a174c0488c2f1862042e16782af064a0c5c4e240ff987e026624581ce8123000c07f85db0652024404c84b707ca12ea04cc04702a6015c04982cf02de026430b86f10c5a193c0fc82091ca210cc09281170226028476740998132318460b8c9b012a39f204cc3e3010a026471e40938bb6134c6218c0718a6313c18d848b097e2a7a048c0030652176c2cc858d0bb20f740a18091096e12ec26a844d056e024a048c5d9046a176c2e984d302160b3c048848b0ffe292c52d8a4111c201940af8ba88217176c2698c43175e301c6298c4f076a0c6c25f8a7a81ff054c02b8001171a2e6c5c78b91008e02641f180850c361b6433f815300022e2c18d830481cf17642b28c9d177a0ed456e40a58a5e1a02010c48b0bd20082051c4d50969024e2ed85d907ba050c0498c4f180e2ebc1da81290fdd024e16780868123174c5dd8c1b193604a41da87f8810f174c4e889c9073e271a001c23b0005020e2a685f880d7104c6b24023859a0b1c2f286e0803b00045d085e9173d006e72c806a800716542c685d300060904025815302a205546378c33188e31e45ef8e390a5e1414635811909e6043c53540039c3a16642c68003056e0904025801d0046)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc0168e048047001c60a8007000a317c7368c39064a16642c68003034e0ac45f18c6f062e174c4e2874902ae01140848551012a008c626827d0412388c2a782471931008e6ec81f51b0100862e988cd0602232a003c0030b3216340d382b1000a0c9401581c1000e303c62c831f0212077c0a5804500b615442e989dd138a0e84711820903ea09f462340078056070400180050042016c08485990b1a069c1588551064a05741d08007048607840118dcb02ae04242cc858d034e0ac42a88325013602a4025804d18062f0c18b8e18809b055c022807e8097055c6058c2301322f22011c05b034e2f545ee804d0636012a003c0030b3216340d382b1000a0c9401580210046001a03fc5d3012a0c6c6ea8085138a18640fa86eb178e189c004402382121544011807f0bb616142cc85d31bf6048c00980a9028e0a9403981a48057000c00280210106000a003c329034e16642c682b700b6070408480bf02ba0e841d181a7000e01342e98123013602a40438c0518062f0c0b5802b0356002c2ff864c810f174c09180a91bf604940ab81a7000e021c04a831b1c05021e0038c311792308c0b58df5001101360d38bd517ba2f5c0a6809506363754104820b04fa2f6a010c00100422e4a025c2430ed6092c0264021834e00045c88bab170e2e2c0ab831b17462e1404e8001034e2e1c022805b1bf604940b0863f0c821bac36c86270c360394042844107da12ec5cf4009813a038a002c23d00060014637823b0212069c2cc858d056e1544623852f048231e2002c23b0b0a000c0d385990b1a0adc00280870b9a165412084fd03ca0a8c19381c10042012c5d18101001230e460a8c9918522f3418c829d09da25c2004c1a7000e04242a885db0b0a165c026802302ae02842018dfb028e0f4c21e8489088203a431486d90c963764004405f8b92352a025c5950b1a001427e81e5038204242a881a717460404025805f1931012e5d181a7000e04242a885d3009a055c05081230816026c26580e30c521b6475e864b1bb100860018109034e16642c682b70aa2176401082371cea012c7328c1518522f8c5e68319013a3862043c003034e16642c682b7000a020e029807f805e176c2e989d280bf151c041402380460572025c00700b60134073815700fe14bc5e8805f013a012a03fc157185e301c62a8c4f1842025c27681c703ed012e003805b009a039c7084021864e000c08481a70b32163415b85510ba6008460a807f189900860ae81a7000e04242a885db0bb2016c1d0839f0096021c0ab802107ba39d40508dd90c9a1adc04940a182ae30145e28c1f1cee026618c8e1881271874315808501c602745e18097179d021e2e98bd500ff0c644e281f51199012e2c2858d0b9a001c6178c071c7e313c6108097063205ac19a89e90a122782011c39f0043021c4eb401d806235c2003c045008e2f62002c1090aa200045cc8241174214bc11d8b8e8007000c12180050496012a002c003048600042ec807f000a2e4c6378c59188e092c63c852f000e014c0178031005a393411987b9024e1f52003cc790486311c62c8001172617640f08567184a08cc2ac820b1271001603f83290006090c2ec85d3000a317c60a8c4d06360b3c522824b1932151c2b38a46800b01fc1948003048616642c685d90ba602840858005003a0b3c075800700a607842b38233081200847288dff0562008c0528c1d014630b2010c2430bb6176404983df014a06ec6b540078bb6000c03f824306520284085801d059e03ac72580990bb200840f082331ca20504003858d0b2e37fc07d84590975028e1058e9e804300840504099859e054c1218e1d0b2a163402981c103c213ec07f81130127176411a85d318ce30743dc8e9e804f05d40d0401d82a60ca41218e1d0bb2310c62a8c0707de025418d801d005a014c0e081e10ace15643b78e9c803b301c5bc85db0ba6050c0a78bae800b042c001807f065202840a982430bb2007400282cf01d6024c0f082330146039c04c802681cf0f8c1f78c9c8133176c2ec80791ca20f640a08337019e0d8a013c003048601fc194810b000a0b3c2ed85d90ba60f74013875b0eba0e7c3ab40278bb2000c121807f0652028404981e1046616142c685cd0382042c00282cf02a6387407380270376008c2ae8098814716142ec82330b1a17340e08e1d0b2a392c27d80ff01ce39442ed81410b1a165c6ff80fb08b2028a073c5d90bb60f7407381138716009a049c00300fe0ca4050824302160014010c2cf01d6014a002c5d90ad2174c6218c5516f2301c627831b0ab62afc5538005148d00760498021059e319460d831b0039042e1258002804f009c0858c0b01162ea2085c09501122ec207fc5d300921d547108c5c804f021430a86ef0c2203fc6058c23176204a4013821100cd03fe3dc879881d7176c2ec85d3005e00b47268033024e0f7c3ff8805073e1fe2050c24300022e44125810a80ff08f4001405f9bde3072003c0071836314c16783190039001e73f82cf0bd2007418c8c1c8007001c5f7804717f6016c0018bf517e6047c2e9832917d6053418d809500fe017c0258c0107de021430a86ef0cc207346ea8e270412151410381690669017e5fa8bef023e16642c6805f07d60e845fc81190229017e04a814d00b602842ab81cd00bd) (ReplayFast.packedGroup 6 0x1be230bc55b039118560778415014635ac22c461383ea0aa2307c6ab0d72130a13fc05904fd183606880988c1316d42f6460789b6076a300c0b30245097e26f85c30b41008612f80211ba117fe05780f28bfb14d42fdc2ff03e602122fcc15d0e161abc0a785470a6617de2ba85ea8beb0c1c14480848a9f12bc2a785ea8be7128c03981468b970c742e545e5890a17422ebc40f08c207322e7c4870ba11576207855c8b9b103c23084ab1b5e07322e5c4610b2f12ac2c2c1590b03130c2b1c1610e1515762308159039a1a743834551890e152e24e84d08a63033404d452d89420e3a278c59301aa026a259c593013510d624c85e087db126405143978a8e17b21bec0a902390b8e171879707da1edc1be84870f410df622f83ed0f6e015c02d84a907ce1ab4355869d03561ae4260848508fe1e143c884111b1616dc1bb844486871b4c0aa837c86670bac25942e380ae016c02a82e30f420ccc1a18785093e1de4296879686670ccc1f687b70a6213c2171c3970e520b8c17a8769077b0cac11f8326872f1ea42a583ed0f6e16ac02d8055086a178429f853d0ef21ed43d9835107790b8e2a5833307da1edc3d485a505c61e141a9855085c7015402c80a30b3e0e5c357802b0b020b8c10e454b89320d0c3c244f18f0a028c2c88d96886b0fb46e487b686671574298878509e210d419987290a7e0fb43db85ab1b921782298c79700ae016c2988066866713c405c834b0aba0ccc3c2854b0e7a0be42d3855b039e10443cb454b89e2157419987850a960bf406687148aa3156c2a8454b86960fb43db856308c6152a2b1c4f101720d962d3855b03a10cce01e834b01720d641b287a90ac61cf40648019050a0ccc2c0c05500b208740c08ae086670ccc32a456380aa01640c5821d0cb2199c0d381d70afa076a1dec3fb077915763bc834b00b601541e0868f0667049c1994559807a0d821b2c2fd05f21c5406d873c86bb0d740088364877b0ef41fa832c8a6f1b540b381c686bf00e41e5833906bd13c6278878500ae016c29b85588ab7055c08a453789e21e14298c5310d5a1a741f685510f6d0d0e1f687b70a6e1e841a1849b0d5a1de434e834f0aa114de02b805b0a6e156603387968aa3362c2a5c7910a8b16f46cb45378f2e1ab434e846d08220724298c3530f5113c602b805b00aa1e5c278849f09321de43d0852d87f20f9c3578149077d13c6071859107da365c3db44e782920f02265c4a90985125e256849689670c0416b448d8506039a227c283013511362a185ea88971bcc0938536887f03bc2e2845c887b1714158443b882a029221ccd5b043910de0898433829e14e2215c41501c510a60938654884f171407782b0884b16bc2f0440b88be133a200c5470a6d0fd6093868e87e70b0425586b909810fc62e280ef08f2115a1f6c51f0f510f9e2548492872f015c02d840d072d0f4e20883b98d5a0eae34e81cc875309d419543a7832e0ab206cc0d901410e9609386f287470fdc26043a188de073405c8146872f12543cb439581b6039a1c7c0cf01c5086e12b821a871700ac33c4385817a04d21c0c16704390df602d805507f60efa1a1c05700b612641a1436b84e60caa1a1c79700ce1e121a0c6f304f2357c16c433d8506021219dc2730ad10cd613c82d886671ecc19687a8865f016c02a8302865b016c02c82e4860b09bc192430387fa0efa174c05700aa0bdc099c15f02650b9626d853885c7062c39e406788221252022c3af07620ce46ba4009804a01140448067001238543084067825e019a170c49d028d0b46016807680870c6c0a68042859f127c6e142cd89421782165c3430682168215ac0591bf90ab61408ae08557158c2f042a98c0e0b4a153c33706dd0a9613c82d285470ee403442a1893e038a131c01706c105e60bc81a084c316ac2f0425982f20692127c171022d08be6be81da8163004c058809b034908860ad810a84170cdc1b041fd867a0cec2d041fb845e17820fcc7010bd507de0b084c083cb0ab42c982b48037015400d41e181a235ba0efc5d31b1100260a5800883b71694273406780aa019a0d6c05b074d011e02381ac835f011c0d740e9808a03a2034c05500d1075e2d482a083a3169c21541cf8b4e10a20e6c5a7084d07262d38424838f0bd46a441b18dda1b920d5c6ed0d49069e37686c282fb1bdc32b41758dee18d2025c6ef009505c6342868282db1a1433e416b8d0a19b20b3c6850cbd058e342863a82c31af435d415d8d7a1ac20adc6bd0d4d055e35e86a082ab1af434a41518d7a18e20a7c6df0da1052636f869282531b7c36241278e061b2a08fc6d90c81002e378800a82331bc432141178dfe175a08ac6fd0bad044e37d85d682171ba42c0408f8dce1602005c5f70015012e2f9800a8087023c021804a81ff12846d040eb8b7a371a073c5af054d03962e982e281c716b421c40bf8b5a10fa052c5ad0875028e2d68436814316b421e409b8b5e0a9204cc5af0551024e2e982e8810f174c17240858ba60b82041c5bb1b2d01fe2d78d7e809f0cfc1b7400180022e7a026c0011725012e306804e80571b7c32d4023812a0c6c12f40218cc6193a003c23f00050016255890c800700042cc858d0bb2174c0018109034e001419282b10aa2001c5cc8c6f18be0c5c4e28023048631340fa8021046a)) (q (ReplayFast.packedGroup 6 0xbec179881491371fac17b897685371a7414d81cc9107204c5a643b98fde104423783b890e7019c09681cc886710cc3f7487185762ada436c10901c921066c881ce904311b41e987ee8ab70d4c05e84110ab6073a409cd610fdd203e13b80e4901b16d42a485ea901726ac28589a8900f146c5ad48018b7613ea3fdc5470a9a26f23fcc2b911511fbe208865086ef0724222837709811fa620e85a08fa710443e980668fc7268c4d689c1082211bc32887d39b2207223e3c03f06c51ee60af8db28f6f0ae415d88ae8f6b0ec400a811c8f670aec54647ab902a147c40847a98fd6147c3f247a1857e213a3ccc403008910ce26d84330d5d1e5e179824f849e0c823bcc77916111e461808a688b0b12ac230830102be16123c7c0bd0bad1e161a98d8a8efb0dbc28242a9900a09e4154477985762a223b7c5a9017a0eaa3b4c2bb13c91d7615d8a968eb70aec54c472b8e562a323abc2bb16d10d062d4834114a91d562d185a713211cfe39f82fb05e6203a3a2cb5d05762ab239fc73f16ae1d0e15d8aaa8e7f16a4279473d85da0bec400473588be365a396c15f0ca51cae15d8b0c8e5326d4393c51f13811c9617682fb10091c763f482f112c10ece08b811302da053c1d94717857a220a386c2fb05e6204a37fc3530c0d1bde37b82fb05e6202a37bc7df05ee259a378c5a509e51bae3f382f712e51ba64b7851f12ed1b5613983248d63057c561468d86a6076a30ac95b13521f8c30a89ac8cc32e242f6465985da0bec3fd463593121f7c4ab898d0c2b169426d82f1086d13ce26d8436892f169c17d80bd0c690efe15d8ab4876714e42be84db05b225721d2c95d05e21f921ccc2f705d61f6a1c8c95f05e21f9a1c3c7eb05e2258a15ac3a5080102c60a982b4814f029c058438188f218521a1c38707310cbe2a38658854716b433041eb811a0a8a0e9c413092d009601286b08397128c34641c580ae016c5fd8d8517f201645f8824317de091c60085950b1a13ca0e1c57b092901ee00883ac803f0cbc37386d500b6015402c86eb003e0d0c37487aa803f1b9c19786eb0b52015402c86ff003e01ec0c0811707020efa03dc05900b6341402a8cc70b521b5437b83b3038601f401a807a8387016c02c805719e20154663813900f70a74672401f8dce16a419786eb0dee1bfc02d8055003e08ec03d8177034a00c401f8ca30722335203dc05500b63304122805b00aa33446668cbf06520c6c3868722803f090c36a83b300f601e40168037006a091411d812500b6015402c801f038607ac38e87170de21c740c587168387070c65281cb1a11070e0e181c51951007e6808d1919c2345c67d8ca703a6007a37fc6e71d761b52279c4f30a0a0b8a37bc53d0f5a0e9419646eb85f20d0c1dfc6d500b601541df86eb0e4d0efe36a805b00aa14f437587ac86871eec29e872a865f1b9c02b805b06861bfc252872506861b542ef805b00aa1abc0a4832f077e1e8c1fb86f709a91c96249879a8e2b0bcc17c87228e1b062c3b346ff8dce0d0c37f87a306861b54197868f0d52015c02d83e70f351c0e2d482ed02251bfe37385df0dee134237ec2f90df7062c10e46f786861b5424187870dee016c02a83fb069e0efc348869d1b1611f43c746f788be1b542d4805b00aa0d5c1e086910292069c34e81d10392108c14f81128dd3062c10e86e90cb91bbe02b805b081a12543c943438dde0d0c36ac6d50b521ddc29f853b0e4e1eb43d582f9074a1bbe02d805908011b5602a80590a361bbc37b853b0f761cb4196818b05f20e0436a46f78dde015402c872503160be43bd86f1843a10a419646ef8a7a14fc3be46ed85120aba373c05b00aa1b9c3a0853b0e7e1cd439d86eb865a1b4c374c15506a20f02373c73b0a0e14641718d950e851b96053800d002a0d8c34b836080871674280401f803e010a36fc28301c91b761ab86068db30bec17e88c88daf1264071406b895a01aa368c51b0a2214945b146cb8b8a114415946c58a52149445441fd8b4207f4361c4e1003102d605a81228d43127435046bd807201d235dc4a3028d1ade24f80a08d6b10440e446539b62131a266c4cd0bc109fe6e8865304fd1ac6097808900d11a9e2cf859308b91a961c1838d19590e661c883991a7518562e286148d4314f42f045038b5e359a27fc5030b1e13fa34bc49f08551a562bf857908891a4e2d985ea8d1b14fc03983e089df16dc47244ed881e0722275c4ed1a3613ac69044ed89de13b46a2468b8bde07de0fb870a844316e41108da28d13166c2cf817e8d0f0a2407243cb87960ce41d64685829a0c647014683868e1682340c5af1ae519fe05481228cfb11f4267466d8226053c2994669829e1aba331c5d30bc1198620a85c50b41197e20b83608cb712742694659895219642bd85770a66377c2f54659895217e432844238af6108c0ed465782aa1b1a1e1c11302920f0a32ac5c508a51946254848e8c9f14fc03982348c9b0fe4260464b890e365a23dc47b0a8919266aa85ec8c8b055c0e44643873e353a320c5430bd918fe1a981c88c7b04a4334463b8172051231cc49908ea10aa31ac11702c604d2317c39f091d18b620881cc8c570e7c29c4629829e19e2313c14f0a69188e38085ec8c270bbc309461f822618142af461d8952124230dc1b10e0d186620883ab8756) (ReplayFast.packedGroup 6 0x2004492882112351f8e2d38d8507361cfc1d883470df21bcc34e812714f61f8c2a185330af6073422f85450106255a3f1c801167a20845a8473f8b4e2d5c4098b428767161c1cd851f0766150c1d8801505f604942d384330e7e112a1d9c587075e147c092839b0aca100c21983b1002a0ecc39fc1f305121f8a1d9c5a705f61bcc09385c7017a049439f83b9076521ce48c83b912451fe63fc8ab88f330aec440467d8762004403a87988b0f04946c285d307362d2c1d783cd0cfa136c2c38a71078e21cc55f45878b4e0e6c33685430aca0f1c3318a6b0b06161c27d4b4b8a3e19f2439c2fd117a1b4c439815d08be2e7c24d8b4a86770cec1734ba18dc2042413b82e68cfb04941d783cd0cfa0bf4460467d875e169c1cd867c973f22f43f788be8cfb1bcc354899f08221fbc24789a9095a126c201867d132d2e760f982e494970bec5254b9b817a29043034b9983e617d25cbc2890bea0c1c2df8243055d08561ab86cf0da6069c0aa86dd042a0f025cac4ab0bd50f860c583e09727142c4df469586f61a5257dc47315f52e461838b8f84ea0c92482c47312092e3673c856c971709042b6437782c2056c0ab85b7081e12ac1bb4b8785122e162e182b28c2f169c30b4b838b4e2e0608981290dfd2dfe17f88e4885317d41838adc87c3136c303834b07c215942b6805d0a8609442998429043d2afe55f853296fb36ec5b348e191c2075a5bdc5c501de115a5bcca3114f636545154b7583161bfa5b9c35303a211b42b2840312512d6e136832a8817100c2054a6b94d62d1a5a5c403099d2d1e2a689be968b170c6dc4add84861bb232bc3c10cae076a525c06514952afe2a1856494db0d5c2d381150df213cc0aa81a70782084436e455b817a0bec2d38d870736156c5368abe9497169c1ab8a4a957f174c57289f50b560a24480c5bf0d070eb41a286828ab7169c480892d12760d5c08a815703a2073c22f840d081e156c4894a6d80ca29b255dc113029e29ea556c46508de2c72551c18b149f075c2bf8a4e94f713742a6853294e3098436c4a6d822a05541a783c08c831c143208564916b0bf417b88b494d716ac3314a65834e1b7252fc289060e039252ec30714b7170c3764a5583161b72527c4710399293646282fd0b4e23144da898106ae0194525c11502aa0f02523c03700ed291650385898b12250a521c51f131118f631e81d694831b1c364816b02ae27464e881d6947f0aec3fa487f857a21fa4e9c2bb0f6904ce0b1817102be0bdc173808502120bfc099832100ba094411a49d18afe073a4e4c5431b39271e2e180ef08b927162a6866c8e571cac4c6471785761c5a4dec1f105a208e24b0c2b9110d21de15e887692b70afc424495985762aca4abcb5108c22c924aac2710ad9227620783aa90fb0fe4329484b8ba60a2412f4833895636ca40ec2bb140d1ed615c88a2879b023c3da83cd04ce08d240cc109092520162078b129007150c33647b5811e1ed4173858b0cc51ffe2d985b516c51ff615c87c88fe712a447247ed8ba609cc1198235079a07ec1d8858b002a1f8e08e82e68cdb136c33647e1996e32f42f48cba8fb714ac28988a48f6f12b4247473d834e181a392c5b7095a239238ec43314611c363db8ac08dd71c34375467b89562c4a06cc49f06b6036232cc5a30b4a26e2047c08f094601cc1008de30246050a32ac88316b918d617982ed1491185615f884a8bcf0aec15e887c8bab0aa44b6458985762762219c2bb13c10ece17282bb15410e9628d8b4e87430bcc3794399883600621c3c1d103920a74211430588221fbc356869d08da0c1219dc10900cd0c160e680b90be50b262018564858f26e421989b0856b06ec27f42a98822128c3f786ad0d3a0e8214dc15d0e1617aa096c3530fc5023e6c281f30736080415482b5011e196417d82ed0ffe04b426d8802825b104417682fb0a721b3c369815d091e1fbc256873d0ffa162414d845f0caa1fb2047c33b0e3a0c1415a85d5048e07cc1cd8635074a104426d85390da6053c0ae8067025a1f6c16382c9011e151c19785b318f218541c3839189360982096c39b060a07cc15a83a509b614e4369815d00ce1b3c34e8411025a0d0219dc30507320ad412381f3073618d41d284db0a721b4c0ae80670722043419d87dc8723255419dc7ef0676100c30a430592b20bc43f042b58e4a0e42154c20103e60e6c1d9895705520ad418243358b82114a15ac5a909e60ad4583882f12b6299a182c5a903e60e6c27982b516810aa610083b3048e090c6c281f307360c1419a88190822201413c85a9105a0aa437987f30d52123c25685e7103a1b842e284d709b21414419433583e60e6c19a455b8b7a114a19ac3350b5229542ad8a6486830d4c0e74335821a0cd433d815d00ce0d02182c201076607cc52f882315ee02f459f82790b521be437986671abe075c152818905fe0c0444e83051549257e6c9806692b704340338d930669255e123823b0acd15ce0ab86c6876708041d941c3838615c42b985390cd212520e1c6f3086e1aa40e143b383e60e6c1d986349273170c15743b38b4e1bcc354893909e60ecc4ae899f021a1f9249cc95f13461f9c08680669267005c1d848e7882211bc3f7829b0d590ac615880af815e0472470c57f039921ce20886cf0da61a740ae88729197))) (q (q (ReplayFast.packedGroup 6 0x14ec4c685a915ee0e6c049890905f209cc2c18afd022a05741f3810914be280a139c12d011e1caa049c12d011e2c34096808f131a0ebc04987b28397072c501408f875e023c1df85d30a7609841e382730ac90efe1df83af0a76023c2d585e7025a1bdc1d88345068e072c1cd83cd0a8616a433689fe879b174c29d867d0ac90efe09683af0a76023c2d585e70fbe0f3445c82fd131216946c2839b07620d1c1df880310010efe096808f075e14ec2d585e70fbe0f3445c82fd1312262c2d2839b13890ad62a68a7b1bbe18220e5c5ab0ba60a242df85a0811f023c1d7853b039609ce1d880150612091c04280870b16179c08e41cb8a761862049c53b012608043f6409384e6161a047c12d0396023c28f8a90811f072c15a83bf01260bcc27983af093614ec2d4812d0736044c047812907c2242a279c2bb0125023e29d808e856b04b4049839b0396136c2798a8515222a1c25486c7151618542a182b48c2b14cc6ef8692856b04b46c282bd13b20ad443c44f38b5236141cd82f305762be458084a90d8e0454585815d1a9e1944579840d138e281a225c2710471072e09687790127072c0968987130a12a44c885b312ce1d541cd8989075e112c45c82f511ca13cc4a1811505fe07cc144815d1032024a225c12d0a7a112c13886148d8f29ec6ef833a8c8b191436346eb8822178e2078b1a87230d3c3e94379916a1f2c17a87dc85530bcc17d82f90f9d04b6096853b075d04b6154812d0ba60e42154c2a9025a16ac1bc839b0bc61bac2f383ae8dd7169c41388230fce1bac3ea45e3825a16ac33185e3075d196e1fc8d3e852f142c4dd412d86f20aa409683bf052e0efc32d851f10590a5e32d8838825b0aa4398839b052e04b43d0873f16b91e863d0851f16a51e862d987ef095211bc0ae86ab0e161ae41dcc5eb13921302096c12d13690a5e2d3891d13462cfc5a68b3705f2062c2d9846f07720454089815702520a5c1c3842309c7138c370473f8b4e102c49d82f911051cc61d7826708951c9e1ab86168c7f11b431f42a98552174c1d78b8d0cfb0f1c13045e78ba6359a2f1c4a30799160e1df865b0cf90aa615481cb877e0ebc24d84d2811f023c1e681cb00e60ce43e38236889b1c2c19dc54d0b6a17aa182c4110c2d0aa61bc85a71b0a0e6c182833b055211342f185830bce1fbc033810914be28a22f3c6af02ba053c08a82e505f207cc2fa88dc8b07169c490882505f229b43368ad50a8615346c684a31692198c2c184fa8bc724c417c873e889b0e6c28f85a7089a102c49182f90de61aa4033810914be2882226c5a712320be43798127057a29ec50c8899167a0ece18382c78376296a154c39b0552269c16381f30bea254a154c3af0a3e16cc1cd87e5133e26a43f784a9055205741e4870b089a159219dc30506f2169c6c2839b06760ecc2f185e711f62ac4375c2f91025179e28f85e68cab0a5c370440b8b4e102a2f3c5a708162aaa2f1c4110b4e0bcc15d873f09b619b437886f303e61aa424780670bc62e821d9c3b31552153e28f8aa0876736141cd82f30b4e0aec39f866d0ab6150c2a68b4909fe06ec50f433b8bce0cec4bb87330e6225b42d987ef095211bc0ae86ab0e161ae42a78dbf0986130404b86848677169c19d88c913620bd4409433b8822169c2d983b3135222fc26d82f5086e1bcc37081f30d5209dc19d45e78b4e267c4d3896b117a0bd433685090a42150c4d0884d056a251a2eac2f502290ece2d387ef0952057438583b302290c16182827308960eba2c3c2010c9d112e1e6808f0c9d0c161bc8305075e112c2c388291562080432782710f69161e1cd83cd011e01cc327823704e206043fc855b0fde1ab40d386fe8ab72aa415c889e8897112c1e6808f0c9e09c415d887e88970e6c1e6808f00e6193c15482710bcd102e4738812860b0e6c1d783cd0816269c18289b088170e6c1e6808f00e6193c138840b05521e842ea440b92d60afc42643b3862636fa1bcc58707660de409285a70736102c17d844b0b8e2e5c2ad867d0de61aa451287ef1435112e20582fb017a04941cd844b0cfa0eba225c5a7089619541dcc5a70772062c37c86670d3a293a225c44b16cd102e09285a70736268c4628a4d05fa19f437989ad0d521fba1dfc403075d0de609283b30dd6161c2e98727077e0ec400b80150022069406f83b10672171c05e8d8507360e4420587e30b4e062c37c8cdd19b6199c34e81d70afe0de40e647e3817a2474410892687230e441d7440b96fa28b21dfc0bd0b4e0e6c1df893b16ce2d3452584110df2220c572869d16ba073424d840a877f147c1df43b9923a0ee44934727824a1bac2d3839b134626d452686f30d521fbc4d683910e4d161e09283cd075d112e59f83b916a50ece2c38125075e0f341d9867d08960bec2d3839b0fc619b42a186188fc70e6c2d382fb0de6049c39f8b9716f1133e08480868897049433e82fb017a169c1cd84cf0df21bcc333869d024e2a8c30c8543089614cc0f9857b0bea07342378a208c3309b42b344cf817a147c43943b3876604941d783cd0b0e0bec05e85a70ba60e6c3f1849b0806133c22f83910c3219b437c8543034e1a741f08b728c33169c30c8b428fc70bec05e85a707361f8c33686f90a86153434e891b03160d4c5cd491b9b0a0e6c5b983b1068e) (ReplayFast.packedGroup 6 0x1e842d28dab053623445a58913123a057408a82f312cd24766f0861d09222bc42068bc692272d2c2d2891f16320bd42db8bbb143923e61a581da91a336ac2d288f9000a24745e189131176151c179870111a1247600285a5121a247445e85b70a8e0bcc0fc48f98b4a128c17a88f90952180c37987050d52378430e8491081a15dc5e385eb0a8e2bba47ccdab05ea169425186030e0a23e44bac975162e28242a387df15370bfc2f849758b6e05642f582ff0a8e1f7c50d48f98b4a0bd4089802b0252095c25589bb162e062c2a3821f0c0e19b430f87e380ba0d2c1cd83da8537169414d8975153623e455382f9051d0a6e43987e311da23bc14d88f68fc7169443987e315261bcc3548de1092218742068bc715052a4e17c896913160a6e2db8de10a8e0a6a3f1ca930fc625aa468c5f10ca223425e1c5b71bc2057438581590bd60bfc2a387df11b12eee5bf87de969712a42558b1895272a4c55285b70a8e17aa147cd611bc105162e984a30f4205146d5867b051e2ef45e58a2d13cb16a433d84390c061c142f584ef8a8e28ba21cc5b714190b6e33d8ab5152e2adc2db8b52851f25bc4608997136e26d417a85b70a8e17ac38286030b4e03fc4c44145979612d45e185a50946174c3d0814505fe0394043827703e60a3c1798113029e18ec46c88db0a8e2efa147c8cd05f218ea0a2c4b5178616942e984a30f422794179828f028a2eec2778a10851f001447285b711a100162548004828b2f0c25185d30f42279417985a5028a36ac0c58439051e06945dd8d0d05b6341c5e284f30c0614bc5a54bc58b4a13bc5044bbb895212ac504443983160bcc2d284a305ce07cc0a1805d087127962d28bc513ca21cc2a385f10e0a23342d28bba97872f0c5e5c28903bd2f0e6d589bb0ba6128c3d08bcb05fe021c11d8247127e253c5e188b2979736ac5e489bb0b4a24fc45982f511c92f262db89448c77062c31d4bc7819e12140714bc590e62a6c47c85b705f22392439c4a910e52f0e4a8854704ae34b25dfc4db0a692ef617982f911e50516065806f02892eee17c8602977311b41a986b4976b0d4c18243db87ee0f6a313c11309b6189a334c0670cd214ca5cec3510c0e062c4774a6586a60be418249d994ca1be23e9c6a91bc11a7e1cf83570d6a1f4c34f8109029e2e741734979933e264c4bc89d917670d5c5274a0385e6280a5d8c4b708ad2eb61fd83ba89cf139c3574bab83e60cf25d4c2830a61187e12b82f50c3d0ee635c8705077119263248698973712a4208828308de2e6c35687070c3a36fc08482ff0dbd2e6e34e8b9a974f16cc17a8db3174b0c644724b9b973607325d1c2f50a8e095c30f4aa39ac22a8a5d0c6a909212e7e23683f387e6362a5cdc0b901352df61a783f908da369c35a43b98b6e12ac1dc4b79869e185a226c15d08992dce17a897696a7151c0fc4b4b8e0a17c2596c3191b652bde14485c505ce090c6e04add88220e7c55fc46d069e0fe40e483bb02921a7a551c41109212a1e2088d568c3b104430e4a858cfa25dc17a88c8908b211415f893e94f711b45144a7188e227f2535c2bb057a216252dc1591429293e2078616949b293c236847314990816102817e949f296c2388a4e94b72bac2358b00949f118c5914a4d88ce2bca3e5c4a1019e12143e580e2949712a44d14a03916e0bd44b249d9917a0bd44b5496991760bd44b449c9837214024e3c283138b036c04d49bb895612a44c9498b918a0bd44b94819873e20624c2c39f09e520f642382f51079259e46382f512e9255e08d81de924b24846f0891492370a3c148801892132b045548d651501125637986a91bc2125453b839f153123c643582b913d1239e1d883de8e7f0bcc39f48b98de61aa46ab48b5873e0cba3d9c4a10f6517f66cf8b1a89bb13742a685fd0c11227e2dd8dc4913315dc17f85350922133e0f984ce83ef12ac23481f70d251bb652f85f50212090c6f086ed0b8a170c5964883819e051a439c4ab152518862e18620905b0c1c37648278b7e371223bc41508ee028a411ca290576277a410c36f0a01194617f87de89e71bcc3548113029e12a41f38651021215ec2bb853911ca07cc2794819882612b42fc848e9027289c50b8547080215d429981f305fe15ec043810909292006200857503e60bfc26788008f6f104c3db46f785121bda401c5470b6e17b2400ca1703a6282a3d9c4850f6515d62a385330aea17b23fcc3070bea171456e463b8b521be408986670056075c10e805d0c751fbe23f80828fdb02e40a047e785fe1a1a3f1c2f90e011f7e14485bf0ded10a62e184288fbb0c1c19347d596e2146c5b347cb8b2237123e3c5250a3e2d923dac2f305f223da3d9c0cf017d1e8629d82608ef314f433142a38ba60a8a39fc2f911e11cc617c818b078d19ee254867a811f023c1d7472b85f21f5a37bcadd010919f617982f911f518662e184e10b41185625684a91645161e45f82f512d9160e25080cf014115962bf81fc85470a241514559821213ce17f8086811f023c1f0c5ad0a76127c331438387260e341c18d38879b12b458e43c78df207f633381a703ae07f40ed43bf86a2181a1a3c5c10b4109ce19c855883fb0d2c05c80a0839711e4595412d8b8607f2049c7b31319023e096808f01260ec41a283470395024e096808f075e)) (q (ReplayFast.packedGroup 6 0x2e5c25185d30f4236ac1ed8a17058a049418884db0b4a282c37986a90b6e104c25687250dc22524248827b0c610f6e1ed83ef85f223521edc9af1b2a141c4d543bf8b6e104c256871f0bdd0c560028dab0ab20f6c1f787df05fe16940898129062a1c9448789951592062c1df4315933a245c0c583150c0d0fbe00285a51b5615641ed8a170de61aa44f88a0b073e1eda1edc0051b56128c1f783db0fbe0bfc25185d30f4215642d284390de6044c2678d550252161c392890f03161ecc3034587932a200c4d745598e7e161a267c99d122e2ce4267873f0316095c2a3817c88732a7c54a896d0b6e12b439f88e487b7174c3d083da82fb136c38287090d8205f436686050c0e087c29987e30abd0f6e4ef88d50b4a0bd451385d50de605746aa812707b620021f7c5d309461e846d585a5000a10e42ac82f507de0a2451385d50de625240ae8d55024e062c14d88128ab3001445f8917121e1cfc25688d50b6e2eea1f7c0050b4a36ac2e984a30f4210e41f787df03be0bfc08482f50b4a1754379815d1aaa133c2ac841100ce124425689951642062c14d455995d6200c57f44cf9622200c59c43ef8b4a174c3d0843913fa289c2ea815d142e077c08483ee88732a7c54a896d155e16dc256873f16a50fbe03383db8536062c4a4431586a22b4a10ec06f0d7500166cc8005172e08741ed8dab07de10e433d85a906290fbe21c867b0f960c9c4c482ff0b4e23921edc21d000a0f6c1f741fd881a07f21edc7cb07b616945cb86030e0a182c26743db8b4a2e5c2e984db0c061c141ed84950ab212a44c284f3067602446ca8acc8ab3169408981290ab224345748a55158d15664f789fb06ae118452743db8b4a180c38284db172e15641ed84f30122284a2accb970ab22c646ca850716291566255897514390fbe10e80051b5626ec5cb8bc90b4a0c5630588e485331294472421d9b3200145cb821d1b5610e433d8299064e0bfc2f7870505821aac18a82f911ad0c564cb89b51bc2353c084839f12fa128c0a080b9019e175c4c44299933e0be448c421d800a2e5c25a83ef1b5617dc10e832705fe133c38282c10d561a144cc8981062a12844c6846106ae1ad210ec21d0532087417c84a9172e156404783a9033e34441cf88ce843b0c9c17f84a9172e2f242f787050d561b343b5821d07521fb445d8643116d1fb60c3820f10920e7c172476b8952156404783a9033e36e468885bb073e25fc28688488b0316042f745f787de36ac0028b97094617dc19382ff099e1c1435583150d0b0be446c4315933237840848da1062917de2e984a30f420fbc6d5800509520c9c17f85590532087628d88c7041e365410e4559972e156417c851b11b5156619382ff09522e5c5e485ef0e0a1c2c36081610c0e174426cc45f07121302267c15914210fbe0028b971b56146c1f784cf05f2234a267cd95134214341d4884c892b128c3d043ef934a0be448f4315933226343f6855c843b05142a3854d0ff60be449a4145977e377c2f840059b32051400284b5043a0c546d5867b07de12542d489b5073e22d464a808f136d125630189850e0a2c9c468815887df2b2c4be85b70b52239417f87df13e50c56589867b0b6e36ac4cf85a911ca0bfc3ef8a18843b00145de8dab011725bc17a88c0800b05146d580051b321694045821d062a26141f78dbb14210fbe2d286f30d52180c38284a90b6e05642ac8d4f1bc217ac17f8243012204242a187df09ae13640728a330b2613f218ac4a905e60bd44c58969073e1b1c6a788c302ba1aac041870b0d72117c0ac83150985087604585a51406180c38285f709b613cc0488dbb13d9024637986a90c061c142db81591bc2133c048408b8952125404588ed11ee0e7c3638d4f11ea1aac04186b908be1932045c4a90b4a049440789850c06045c37989730eda2a643b586b90e0a059c354818b0b6e05642f58d4f0ab20fbc0f98219043a022c1da86851aed203e2d282f9131625a426d839f0b6e104c6a786ad0d5e05740d8814f0e1609dc29c85fb02b1125625485a514fe23ac53b896509b616dc20982f911ca125437084cf85fe042440740059b3236ac2d2814511de133c002890d117a16dc17988e505fe1f7c46944cf923a169417a86030e0a259c58b84cf1435259e2d281130252180c382896b0f96259a4b5c6dd0316264c230897892cf2ba426789fa8f670d2c3d9491d9b7627ba477c5a512d629e455288ef05f2044c0948b9c92270d4c30b4911873e29b244cc0b90302039a328c4a9010a0b9c17f810911ca15dc24845599bc215640ac45f7959e27d4267c65102b10b6e25485a70c060b6c38285f687b7169430186f30e0a1aa409384a909b6151c2f888990bd505166cc814485b712a430186f30e0a1aa409385f10c3a14d417f84ce85370e6c12b82f50b4a045c0b3821f00ba071c08981290c0e14bc1a583db0c3d05160a281090ba6128c3d0829b0cf60b6c5a08b290b6e37840ae870b0bde194451742db8536174c25187a1028a042433d8dab05b6244c48e8bc312212476489867b05ea247459389970a8e16a44f286030fbe1c1454d491d8b6e37840ae870b022a17ac2d485471369244e33d8919167e2c4c4cf82f50a8e16dc2d481f885b719ec4798aa112de2a4c2d482da91a30bfc3ef8a2c8537051408485d30946) (ReplayFast.packedGroup 6 0x11343fc82b7062a02442988a1913fe235c4a582bd05f2218c16d83a909dd113615b87dd0867024418a85310cf6168c50c894b11ae28341f7c2f90d990ade18a809107de11346cf844d062a0244219838f0b8a168c26e856508de241c57a898905f217542d984a901de0574472865105fe0ada2b2c5a3057623044cf84a9174d13762d188f312de2a8417c85b30952182c47244339b7a10ca226c3150b46024422685f70aca11a44cb444d938a137418a8091089a168c6de85650bef2ef415d8a97154221cc36645658b4623044b7899709562e9a26ec31501220e3c4e28091062a0e3c048843306291136556846915d910ce4ff8b9b14310fbe1448283071f10cc4a54315812200142fb8091000a24c41c789b905f216a418a85ad0ba6255c5a184a9130a180c08986cd15be1c140a78b2b09ba10545b1863b14610e3e141844c81230244144838f0aca28921c7c0910b3e191425083ef08be0e3a1f7c0910aca1a54383828907de1da2383c56501220a240028a3a8d2b19142b280910506169400289c1118a292c5d389730942033c0a082dd064d19160488289062a1594322869507df23641f78a1a8d2b19140488289062a15943b4464581220a0c2b28289129d18f60c582f90c7a181a2b2c51f01220a2400288dd000a1694048827705060a2426d83150b3e254c250873081231a546cf8565012219142d28b1f124e0be459b86ed895a1b32371c51b16bd191628f86951b3e1912361c5c10b421b0626f86c28c8b0244002869516761594494818b09422c8c51486150b6e191422f80cf01c602fc2c8834b0c0e1afc6aa860b0bdd19160028091167615945918413125228a430a85b703161b042f7833b05fe19145ac46c18e0a1c1c36081ab0e86181a366c413022a1c940ae82ff10da124234ac51f062918ee06c884b0c33186400c45658a3e15922fec359014115960488005089a26c22acc647088d11364e28314887315fc24843ef8952169417c8835022a0af4284851905fe05743768867075228e21e3c1f30d9a2efa18ecd9f133107f641a8dbf0e16058418e84c28123147c18a8d9f03fa0c5425080050a62169404883ef0bea297c1218109105a16442e184a9087211340ae89250922062c17c857b0afe0f1a226c70b022a0be449d833b126d10e625489c1133626fc2268de087df001429884390212254c1f78a148873169407282ff14b61c14301843912a502460fe83150942001429885a5012219f437c86f30d5212a432881f30ab204244928491031610342bd85648ab31694301870501ca0bfc39285ef122a15e431d40918b4a270446489771336136c2ac85d502ba02446a745738a36270a0fec315000a17f40fe8005169a2c6c26d84ab143e17d40f98243105a170c5a4854d0ae60cea0fec315000a07f42fec4410bf907f639f83150942001429889a712422d343428b1b0316136c25585b7019e1b8c382870703fa1b040d58607069602fc22f86948dc72d342f7833b05fe19145a441fd8b4a1c1438381fd0dc51d0e1bd84448e7f001450f46e18c0e0e7c35f86a909250ade12182b68d0b2aa417a89208c87064c0cd80188c170bfc37b4429849a092427f4315800a0c5421485f7851228c2279ce5b05b510a600283151612169c4988b5708522ae45a1853113720be437986a90c3a042452f8a3088532c242d389310baa05743218b42862b00142148929175226c40c582f916ba2e0c18a4429800a0c5427985f708520a2446e4429800a24ec490860b02121874357815d029e1c2c26e893708522372322c5c30ded182e52f88dc8bef13cc18a8ba9000a16942fb89c1169a0be437986a90c3a042452f8a3a8bef001426d85f70bea090c3058a5f021217d40f989a70c3a1abc0a7853514ba2d1a2fbc5f70c17062c2d282f9170117de002895289e70c545d480050b4a13cc46489210cfa1bcc354861d11ba04245e544f3800a0c545d4860b04ee0a2451d8a1f0b4a156437986a90c3a04242fb84a309e60b6c297863b12a5182e00285a5062a2ea42ac86f30d52180c382860b169a187451d810901ca2bdc17f81591661190e30e86318212077a305c005062a2ea42ac85a50de6044c09486a903be042430e8b75134d17de2ac8a1f122227da2c3c5c51b81156633e8b72868f106c26f8346862b16940028b01121615645d4899105f2281c52f83150ff22bca2b9cddf0a6915660028b0d09b6242c58085a515220bd457c84f30baa1564048815d140e2bcc14485c50ca203bc12182df056d15665e58a068a0f1d0c4d444cf8576262223bc9dd0576251a13fc35707b622640e8416f82de09fa1f7c5a507de10e617c88dc87df04540ae8de1143d0f6e2d289d8862b04241478af8854714ec2f3429b8ae6181a107c6450db900166dd820f000a2882107c005041e249c6d589ad03160be42d2829b15ae044c0948a25062a2bf425083db08ee0a8c1a584d703b50f6e002820f124e36ac4d682f90b4a2cdc5128b1f0fbe0bfc392431585f22cdc51285bf08220d5c39a86168537001410785d309461e84403427b85fe0efa107cd99041d08562d2829b0cd9083e0028315172e09ec6d58a17041e282c2d28413095a35944f8420f841e243c17c8994841f2e5c20984ad07de1f2c45f897b130e0e7c1ab848f042a1ab417281a7041e181a13dc005062a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1682136c5b309e508564e9887f1561083e4d8884f057e25b20bec17d11e2254a0beca6b1089024e04987dd0a3e001424e805d08be1354201817d042a083c3184215800a127402e845f012613440be84d5080612941e88ba9041e08542c58a070bce0e941eb841102860b8408480b906a62104248421583be102c08483a5082212441a986ad034e146c2a8860682fb001424e845f0975024e02e845f000a1274194805d042a024c13f817d051e09b418e82bb08d62a62147c05d08be08540be8db50c6105f628f821502fa09fe2e2830d0ded09b614489c48127017410a80930b8a09b413f88f709a636f414744d388be365c49d427f80ba085413684d308e22a346de827e89a7017422f821504da024c2e284d31b2e2dc2269c05d042a024c2e2826d1b7a17dc26982890b4a13bc4e0818b022600ac0e381f3061a0212277c73500b9134e22f8d97158109b610a805d09a611c46de826c89a70854049805d09a617ac2e2873489a7134c02e82151b7a136c04985c508be169439a8a85022604a429b84ef1386062c34644ef8b4a001424e84d507ee2e8a269c05d042a024c2e2845f1b2e134a049c05d042a0a242d28dbd0baa17dc2c484ef012611943ad86408bab01742e4817c84db175428c826c8bab1464547417d842a16246de8289150a17540be458980ba117c6da821580ba117c002849d042a0ca620184d4842b01741948214863b11ac18e4329800a117c19442159752085402e84710b11182e238846b15dd11362358a82842b2ea4226821511b917562d286ed0ba9085651d8a85000a12744a9818b13d2085451e444d800a11ec226454b8b8213f21e8c5d3000a12742d685e109aa0f4405184150a950ca624e8d9f019e182c2ff814080bb01746cf83290c7919064d186ed133118f62a58004897712ec268463b893a1782318c51b16e1152e25d854a8c17033c08045f78f6a262a2a0c937031626fa277cb4d0dda2cc2212c70d138106260c5818910850fbe2c98d9686530014241805c856f136c29942a38a162dba14dc5b30c81017628f805c851f0aec462427f85762632136c2bb131d07263218ae080bb017413b858b05060a240e4826d054609fc4a98a3b143e0d4c14d818b11b909fe002849d12162c3456289910316136c57c839f06a218f432b80b91ce509b602e81c905120a0c50385730bee24ec5328b4c839300142c9864a80bb1694002849d0ba6072402e820f051e09fc49d8ae5169a0d5c20886b50d3a0adc136893b0a82109437c82f9138109fe14781c900ba083c13f869f12060d4c14d818103162b844c1427f851e01740e4820f000a09fc24e85d307de09b6136830906510fbe2a0842512422b544d382f903160f6a13fc27f0d3e240c1f78a8087cb15042f0427f8b4a1a144908ad50df20f6c34e818b04fe269a147c1c900ba083c002890b161a2b1457c839f07ca0fdc1a883bb0d22069c277860680bb07241078ba900ba2c3449d8b4d14ca270202ecba900ba0014205828f080617de1d283530a360a6c2a8c93d0316270a1f2c49d07c9102e002840b078e14ec1368569049a0ca202ec4d300ba24ec56083ef169901762698551000a100c29d85d30a06137402e8a8517690a6e14d86b480bb01745428921134e062c1a986070d92059c10f82510ad9154626985510bd7146c49e45518a6e0bd45da83a48a6f146c56144d3800a0a3c205c403078f146c587428f800a127426a847d0009083e23d800483930f1c226828f0816083c5988ae5169a103c1ab84ad03921a6435486310921083e29884d30d3e0d5c4908b1b041e269a269c7dd13ed102e1e3844d051e2c3456281df02122be4048839f1aae1abc0a7855105c90a3e269828f01221694205869f056e24ea205c90315a2102c540428f8d0a0a3a269c5a515e6242c54882f50dda2be2107c40f0316083a1e3c005093a11341e384030976134a1e3c5a5078e24ec5988b4d0dda0be429b43c7874a0f1c2eac51b166515965d086f2878f16dc2d285310dda0f1c2a3893d05f2270a2a8cb99140d14de29889c082fb001424e8aa90d0a248458d8b4f04ae16dc2a38551134e062c0be85ed05fe02140f98537177d15466de8a1e89e716dc50a44ef8302062c570899089bb14ec201846f808a35ea226c00509761542219c48709a9102e17a86ec87df0bd45da43c7895a0c542f581090e0a0f1c17343158b6e12b4209871f0bd50b6e2078912842b151c10a42b7961a2b0457282f50e4d0a3e58d8bb315a90246208841315e50016048828f000a0a24510400581220a3c0028b57056e2c7429889a9057628843fc8aaa856f02441478b35000a2d5c49185a3095a1b3417c853113510a3e048828f056e0a2451642b781220a3c15b82db1b3e2c9a16dc091051e24b416d89b505f22cfc0028b670b46129c36642db938e0ade0028091051e2d9c58282b7145a171459f8b9b136a0aec37b830715690ade0028091051e2d9c58285a3125a2c9c25582b705122cfc5cd83ef13690ade0488a2d051f0a3c6cf82b705120a0c13b8315012216cc2d18a1913fe104416d428f856e0a2414183150122102c25085a3143228340678141089a0424147440b81220adc18a8289050616cc50c82770b4627fc506840f05b7252c22684f308150ade15b87dd05b6367c219444d91ae0be44a542db856e) (ReplayFast.packedGroup 6 0x4b6076812c82630bec098437788c60dda2e0c5b7172913ee2e084fa8bfb127c2fe499582f6231a475c47911d5236602a88d88c5f105431745958b1a16542aa85011b0a18c23cbc5a90f2d200e29e8802870b0bec1c240a7801a029a3b4c2eb0ed11f6e28f87da88ef11dc50f4993807636b2449c49b09a9123e260848f07370fdc1cd88928d1712ac34542cd8a7a0b324c7c0050e5314fc2f34297852e26d230ec10d0c390a5e14b8728931b0d4c2f642979b2a0a5a4c5c4ab0bd9261e0de817e930b169c1d54981890614b24b9c10d0ac9228618087248cc714fc331485385ee1be238bc8a1057e2d72098c0bd02611096212871710a60afc4b9495192a225fe4f382bb147915262a48b6f0a9a2dc22a4c5470a922db2469c8d31189243e17e8065121d25f624f80a28fef09e417681d687df0fbc57040d1805a03f2013c6f5055a0344013438788da0d4c1c347cf86a60d92355c89909f919d618081588873119c2538db685ab36fc38286750d5610e416a47cd8fee1f3c17587cc8fef0bd417787f687330bf417888e8818f035c06386c0815b02b41cc497b836e0c2c29b462989320354071859f082e106432180e68a6b14d431482d28fbf091c12680848c330a043ef861892f317040dd8dc10a6e03bc2cf85990b16167422c836d0d6a08fc028810303cd183e254860f09210a8e36882a30a3e144c5b042a38da22da436882a292eb004c00681a092db14ec6ac496181ae2582225c53d0332112a4b5c415082e21224b4c35b0d6d234e46982ac92cf0a0406880e689f7137c1b684fa820700ec018810292cb0a042c34961833a1232403c289100d1bee29e853f081117e61cf85f909250b6613c82fb03160b640fa86fb0256075a215c4790855255e137832a929f00646a983590add251e2d38aa2913316742c782ae815302a444c407b879201ec03c437181c203f218dc3710022014a08fc2cb06dd008e011831b029a047a489c53d04e2244a3c8c791157125064f08301139924d64f18301139d24b65488815017a25da449c4a307b121465fe8100829700441b8409d813a38aa074c14b01d11e663cc88508a432cbc290889286c70ce41b1472d85ee1cb246ac94911aa062c51049278712350a492c48708fe12d22fbc15f0bed093e175824e8cdb169433649238a7e359a48fc5930b3a13ea48ec1bb03dd010e2c980429233174407d84b3896636e247cc40d0af623e42b74917832e13ca130c53d04c1244e0cb82329223147c54b490f9ab6087a42ac52310a9243628f88508d0b147c4cb46618d0a0aec33048ff8792102247ecb0908da2d5a47bc47115f523ce13581b703dd23c62a9856685b309e40fa82d891df092c1d8c23d0acd0b362d682cc868b0d141d840ab815600623dac2ef0f6923b610182e684c7003c131412d8c7a04b2475c41511b7171407784588ab316dc2ac85ee9157103c2db8159095611842ac47098bbe08d2016c02d00f11c0601b807887e310541f8462f8c72126423a803d807a028a2f6c4ed081e363a2bac4130c5d15c62a38534806b0f2401a80788adf128405044ef8b2213ba299c56f029e14cc2ba85710e0115be38481130ade17b2332c1bb03d1149e24f80be8a33169c3014515830a061c4dc45098a2a1424453850f1149142628485191155145628a85210a4e2d820b2c1651152146c45841658a52148c5b4411f82ca047c33244358b5a10d246cc05900ae32d2469c2810076026a468c1e300a5233e4eb82bb1281232e0778104917f22fc31e8586918f00fc0d248bd917a240c47e8db90b76142c47f48c58c8a0064061809a917f137c1b685008e0f0a0438348bd8a3e23f230dc61b0bdd1f7e2d787de9177035404c48b783760792192c2ff0649226e12181e88c4f1694313489982720472447c10d1bc121fe207844490f719d416941d1817a074243bc59d0b1e0aca192c25106491966465889a86f312845e342a985520de2325c5a90cb116fe2df864a90cf16943014857832e2b82427c4830dad1bde1a186f7195d2136078837108b1212e07682b29093170c0dd8820908b208c4a448418602239241ac411039d20b607d81ee8e63170c280440b8e62102a409c4190245203e121855309f9201e14681228bab18542ea8b3a9007099c11c480187f21fee2558db68fdb184c59847e992c2260a3f1c87712c91f7e140825e8f6b07d410c444d88e211323d9c39f05691e862e9863a8ed717043f4476986020b520f5c5e11782050a014c02903d505de0bb82068eb707d46ae47558d520f9a152c2ed05491cfe1d88002875b0d141d647358b3e026a398c47314e11c7e2d487548e1b100c03c470781de161c124843c8def0dec65845e38122178c57c46ed880e15b2366c64501351ad62e1863d0b410a3e14789e88d3f0cdc322469590ae2162348c2790c251a1644b82b91539198615e887a8caf2a441808a568ca3031c00c4645850a0a1c00c463d851618f2320c92908da242a31ec28d003118c612680028bef0fe426345d589562c6a16bc30105d617bc5c482d6842b29cc2a68a6e841f0854107458981de2dec22a841b06e10c7618e8a908a6f03bc0f244f3819a0262277c59f055d134e18082eb0cc20b5a205ca7b140d0f461808d50874b12ac254888e863b223415c8990851f0c044ea427f893a0982055c0ab015a)) (q (ReplayFast.packedGroup 6 0x6f4469436792ca03860708367057e0aec486402f811a154c23e802e859314ec164402f805e06fc1f1426f8c5e09ba1f1c4ff11021b2a01ec03d01c50d9e2958458805f03bc27d89b508aa00bc46540e183fa038218ac5df0acd09be1b083e283fb06ec2e180ef117e01440f6803b01f90386226808d062a07f4137868501c2117c232836714850386226826f0d0a06ec070851f133d1136046831503fa0aec2a7845f06ce11322a7c08d062a0aec48881bb01c2153a1b3c1bb0b8614241b3431586160c521b7c4fd09fe137c1b741fd8d26023418a826f05fe1a1423481fd0c8d11a628f89a883fb12ac23481fc8d570bdc3dc46938576191e28f85c700be06ec54b80e11541036606780d889c701440f643158376170c1578553110109be0dd85c30a1209ba046c51f011909be2d7828112ce09bc15740e18826170c07084ad0b3a0c52222c413095a15aa1b3c96b109e0fb406986c110920cdc39843158b66170c39884fd06ce150c22286470d25029e20784e2811b171c151808d014e171c0b2810b88fa25e2046c5c7011a0a8a064c0c900310236292808d0fba299c2e18b29021620bc2e38165037611ac5a0810d01c2186418a408d8a4a2adc2e18b29021620bc2e38165037611ac5a084ad01c202341448a668d370c2c0df85c1064518662a188808ab3170c0dd85090b5e259c30c408d85ee0232070c4ad08260abc15982ff01c215622e0c5c3047e09043554509851a212a26bcab3071736f4061410b821609ee1858326821714946de8871136d029e50180a71b7a14944db810b057a229a085c5c7054614944db80a70b4614242d989b70766299c13c81bb0b860e2c594810b160e1284067814102122d046eb827b116d042e20783770e16042c2e084d70d3514262928870871706ec2e180ef117e032c02880fc85631ed41c582a483ef1d744cb40a78a4a07dc0538509114e0afc1588ab6814f14940fb85c7125e26dc05382a2925f171c15d8ab70eb70c1c16382a28563170c14483070562297a25cc2f705f625ba053c07f03360e9c2d782890ba6170c0dd82b3014e072436082cb0e6107de29285c702ca0a8c2e181bb03ee2adc15d89b70b5e0a044b38965055e0acc076826f8d8219cc39882cb109107de2e38165054620bc53382f10b4609bc2e38165054606ec2e185c900a222fc0fb859d10961b020fbc9c50b8e059415181bb0b8613f439888490a860cdc0fb84b9049a0e246a080f9116d09be0dd8b65123a07b4128826f03021d6c49749678336259a501c52516a9078614086f503c22b82361cab301870aec4d940ad889e0a0c5708193033616bc2e980ad01861b0a4fac41b0d8518a62418628853714ec201829a93e314ec5bb49ef88ea0f8a078c2f101e127b620188928e030b84350896d0e011b5e29e827104651a0629d85028cf31b5c039894e8cef12740a08dd7020114e624d8680806f00dc0d143b789b619dc33c81a70056053c0ed86fd076e14e24f3c2cd000913e606a86f488b7028427c8419082e067422d494f8942051a36bc4a101c602fc20b89e6872b033c2508483028e135472b80aa807f128406d839501561b5c01f865e81b303644a749e786c2279601c814692d7166c4b5411f8b36167c08f40b58942260406780b502810176350805c92ff16bc4b6497383762592468c0b9089d22b606181c8913b0bdc2b246c58a7635d2328c35912f917fe06b865089f313e4073439581b60e542cf80e28ad70bc44b944f98b3e0282271c4e30c2d13d606d87350add131e2d3889c88a30bbc17887d687631f6c1d885170a462d8a1d8c8a90a1622b2068cd9f0282051c2ff80d08157128405f402f89ea13e427b84c7076200bc02988d1036a1b1405585dd0acd0ec6263836f0ad613dc1d880f908a208f42b385df0a76134420343b1898e0dbc2b584f7020211f4203853b076115ae27b823d0ad51fbe07781008e7f146c53a44c78e7e06ec26387d58a3e1b362928a2e898f0dbc3f7873f00a206d400c86cd098e26e40dd87ef03c60cac38e44c786de1fbc39f805103c606ec0da80190d9a131c28d832b12fd1f1e3e387d48d9b030c366473f86de1fbc0b246c584921cfa0b2c1650a3e1b1429588a6806300c4702492786f6249a4ecc05500b632e20fbcb5503ee2ca249ec10d077d14ce2a3853284b7094c12d893c93af16942d38b0893a7016402a805b198d273e42f8a15057e276a4e3ca3110c60afc4f047e98fd22a02458c8b11086095c44249c596aa12ac59449c1832e02624ddc243048a0aba4dacd790a9502ae01780aa935f375c09f49ad80b2015466249ab9bc6372a440c5930b3a13f235ec3dd0d7a0f623fec7fd1029047e08f85048443119c20984a7044117be2da84a90bdd0b5620a842b08f223ac4cc83370145023618082d48037023400d40f189520b5205bc0f1016d116628f888085ab043416a43ad9b0e0eb422c47d9947e1f624d2c1910332006200dc3b500350f8e20a83ec80370f8c00d44c78a3e15ca097c5190d72169c1a783f908da0d94263812f0785256e4548ab9057226e23f1c7e30576256a4d1cb5906762d72467c8cf13ed1ac65af86b1107507466d281d08eaf2adc3ab89b683530c040d441218b3a164c121824709f902ce0598120933b104c4ce49a185da180a4cec4ad0889266606280d30031) (ReplayFast.packedGroup 6 0x1f1c39f861308a115262438082850f02b4518423d8a920a3c3798d550c121eea0bbc6070f8d02ce1de80e1061e02cc14385d11b72366422f85930b76026c57080b9030205dc11e89410af61be434e89ff130a18b4402423d81c2169437586f90de6069c6aa823c8af7169c62286cb160907c607d81f0847b15ec34685ee83e307c411e81ec8f7702b451b47b9961a2b945d98b30850f0a1c0c083bd0166038405685a314761be451881a70dfe281a205c50b0c0e2db2143cae104ee026405c83bd016603842d180ad051e064c51d828708161f3a3aec34f06a62b7a366c35106a62b1234fca590fda2452143ca690c2624c20c9c75d121504ae51e851b1461032628f894081670ef4070830f01aa22ec04d81930336167c2c98287015a371414780c90b8e30dc059869f0baa12d463a8cf919ce334c095881f0e4a209234fc4790d9a1a7c25b84528af716942bd8603130a1c142f747ad85fa0bd440a476f96b212ac597476b86fe0dec699475d961a184c52b46f78b4a184a375c9350a162502352c9e10a3e27a208ec11d03bd17ae375898488bb164c2cf84b708b911d61b5816484df11d44f7833704dd11462f58930873311441cc880886871bdc1a186a48e871dac4fa80188e6b0d4c5cf47018942128c1ae46cd8e6a02920f1c49f07bd010e0f180428c17182c5988463161909a6134832a8d97294c0fa89068d8b07d448546a387f22b9a349c0b91b51191606786448c83097c36086b480ef01dc40145a18c82168449f4691862e1ed2342c479082a25f233dc7790cbf0c3c001428581aa171c14285308c8f0df417340dd802e09c44d2853d01b9191624e814700da17cc4c084830cbe02aa321c64515c117be4fe8a010bde27ea320c2f305ea22ca142c59f050911ae141846a8b8308f42e046298ba6279a2ffc5b7133910ce24e84328bfb100c36245c980ae27622d1c5a313ad171e20b85fc8b67176411c823b046d02562e288be8047025401142bb857628da238c4710c81168617c88cc88e311c448244358a7a10d20dcc1b904ca079a2bfc1b90a5709940f4451980de0102289c4db0a69135e06a8735109d0326064864301310a1614280c912d219120e4c64503910f3641e82f905e620fa045cbbd011506d60da83cc8393231400981c888e71eec19687ac88d722b42274465833618321e6c20302fd04fe33d83cc807700ec09f444b80da112a15dc9e3057625321d5c0ab1caa253a06bc0d70336064c1d540d795c2026406b8644889b11944ae82ef11810eae32285ff01350e3e15d89da83b715ec0ed410382060692184c913032e09c444d42cf802a2312046c08d046502b605685130a3e00bc51540e38a7e0b3a056c51f015a14940178a2e815b038c056429b88f2105424f8651133210aa056c29b015a13fc14d852b015a0c2428f8d9f000a00bc4a088d7145a27845108a0d139a14c417a815903ea09dc43d8704861300bc28f838e853702b4226829b0a3e18a4184429b889a14ac01780ad0a3e03542d189e10fe2288426b847302be20cc43e8a0d13e611e434b40ad805e1f542e480ac824311ac2388aec815b02b4071c51f06d600bc18489e1057604844a540ad8a3e14ac22680ad005e16cc2d18a0d11ae27fc4f0840f05ea038c510829b075623444a044f38b5e14c406684f30b321c0214dc5190c2e0a6c1a789f28a57147c1d48308889b147c0178b5b071d02b628f802f0a4a28bc056844d0a3e00bc2e3836b138e04860cb891302422b82226c0ad0a3e13f4017836b0d990c26017852b10c502b62e4802f07c60c24056844d061e149428f802f075228ba226c02f0a4a147c2d08941145e1684017851f13c2235c4ff8a2d139a1134510847d13da0d744f9834f1a69113617a851f005e168c309857f04ee1134298815f0fe1168601785250a3e2e3c517446585da0be4471430988ca147c18484fd805e0e3a184c51f005e252c28f82ff061200bc2d188d7145a1a444e6446587c6149428f802f145e2e3c1c7441b8d8213f21f1c02f0a56147c43140c3883a030a078c999109d030e2e2884c811b291c11a402f8a3e023407883e3083600bc31484650a26030a02ec5d300b913fe24c85ad019e120c05a80ab09aa1de472b814689af0bd417b87d08717174c4bf408d8a26135c017841b0a3e119404680f1164a0e2c581840f08e220ac17b845916f22b6a26bc51309fe00bc20d851f09ad13fe28984fe8a9f0e7c55d44ff805e106c28f846501e202344158b0305ee11c427b8adb069e0c1459e44f788fa27b2232c51315651166164853b08062e2a22ac2fb0edd113632983890c2d0dc62ae88ab01720dc2078c513089a147c01780f114c6106c6cd86c2889b147c01780f114c62d4420d8b0312b226cc5cd8b3c81e3147c017841b15662d441808959136636f441580f1167910fe18c84c281c31f3407082f105fa237a0d0c0170022068220dcb5b01190f361e68b3487c71f6c017c08d16b600ba1b7cd530b4106fe0af87c281c712ac2d186f3022a1a8c0ab840f0e8613b206ec2030465032606e80c8805f02342a9802f0b8606fc1b740bf893e02fc07180a306b2266205fc49f082e354c4cc835b017d0d9e270859b09be26640714037846600dc11a40e185ee1f32017c02f096e03841b38965037a13dc21f841b11a50d9e27d80e106ce))) (q (q (ReplayFast.packedGroup 6 0x188228cc0cf00a20d6c28c4539890a0de405f853783661a2412284ee85672b041598a7281f303e40f2452b91f62a144908929122a1c9437982ff06021aa44748de1051221b2281c59f16fe188227dc1bb1709138625080cf02820bc473080fd000a375a091c0cf0942050400281228837170c0dd841a87bb2594013c045004d0ed614583b48653127c241832881b3033c2e385c3037625ac424850909c20362155c2ab07b902de20e80b6837b06f40d144f581de214446541bd837a0252264c259093e170c26444f38c5e126404a81bd05a9135e24d85c309060964264c367104206f405f43ad875a1624318824d0992162c21344b383320102251c64f036e091429b44958b32162c4914481836e14aa235c49f07010106028804081ff06ec067867901f22e1440380fe88cb1664339862088bb16642c5863a81e3120c12c849f0376170c1b380f1087709343be40f183761884277828b01e1010603880d306b60102211c11b05cd0fbe25186bb02860304091421d819608721eac5a5031635721e7c263118d0ede25c82f30fc90ed60d98586839f0d5c0e7426f84de23aa1c7c38f12890e9e209856a81bf014406f40d784ea1992061c19101ad005600a80c2850f13841434259882e1942053c5a7014d05e60bc82588707062c1db437d8fc61fa21b9c5b70d150d8e18386d4867f032c4f2433989320e02178c4a111050a1e145898684cb105423c85c501de2ec212dcd6b11b509562fa8a5f048602bc0f241b9837222c20bcc0450b5e05e211ac479087508362078abe8373096c561825b0371082e5408ac1073e2aa20f8ca6114ae118452c41df8f8a0bc443741b984aa23ea0dac53d04ce0914046823507aa15a20cdc91500ca2b4208fcb571062057c55c40d196020d5c56c404581a201144b980d10b5e011414085c3037624e43398559049a047a0c9c20d102a0bc452440e1890236d2068c28701a20a0c298819301a30ce4022820b04ca0a8c1de8045074e03840dc81b503e202e40ef819b0b46034452686f90de61a74354833f06e60d8a068c53b01a10dce2f5834886c7206c40f85d710510d265798af9111e2c0219fca5714b2175c53041b5836a0ce66de8044861316fc15141b5836a064e227828303250a1e6dd8044836b01146dd83bd0372077c02283a70302038414381b506a2142c57142b38cea2cc2143c1b5047b169411e41b58f2206d2117c5a5045d099606a81f083870e7c0e1407780ee2d9a125c50b16b108f66be840a841b0bdc175880881a3126c03a80d0841706dc4b240f5856603d40f641f18dea01120efc2ad008906e60178044836b2d9c56f8b630f662d0a08ec7ad023a23ea0c9c37d03bd04763d6811c807b12641f6803d0415035e27081b481a3100c6ba83630d79007600e86ec81930d8c6bd407794d207d44984045808a01dc27980d080ef01145d4804501ae0344184804503e201dc0568193066e03240dc8a308327005c10383bd015a0c3c27a81f1051e28c40c984fb0373142c51b4193949a122469a8d2506a604aa068c04501a207c4151412b961a1b1452b40d1815a365409540c9923e14c203bc3bd061e011403b80d10006064c06b833709ea1a041de80ad061e15541b68d95051e03220c9c04501ae011403b80d1066e092c27a8193041a17446dc85930372026a106c24712260ef4056828f048e0cdc008830f016634c4691840700f209046998ccf1a520ed41068902832701dc0c98d951b320dca0c9c04500ee0cdc27a83bd061e02b42aa828f06da0322068c33f01ad01de1de830f008a01dc06880030d02064a108c11306ca185c0948422832701142aa85310b2616744e440d180ee01140688193092a16346dc4193808a035c123807701a2244c1de80ad067213d4251830f051e14c406682770b46051c0c9828700f60d4c3b58d2e81a3011412580d10b2a140a068c4a3079e37ca03bc04500ee14c42ce89170b3e0334068834901ad03461ae870101a101de022807703e303342594077808a035c19c81f1080e01da0f8c04501ae0ce427a8489008a14c4066891701ae004403c89af08b9072647b88fc83730904416419788c62c2203ec50b15150116022846b002a01f208ec2f70fad01f6141811c80ef0e0c4938d3d06fe34ea022c045032e01dc1f78045032e07c44e04077808a01dc42b85990a7201140cb807d04e214f44de407d80ee011415189c1032e09944de85df03721bec07d84d480ef01144e081971176215c2c9859f077a0c3c03b8271122601f405682430192079c07d80f5176101f61de804c80ef011403b83bd08ca07240cb88bb061e013405680c9032e01f427d82a28193122452684b50baa34da03ec53f048e09941194077808a065c45d83bd061e11940568077051e0d74202807d01671b343ae8b0880fb34cc6a386b119f90136064828e808b02cc2e7823d01660ef418785af00fa25b4201853b000602b4022828f1ca2013203ec0b309ae168c143835d077a02b4147846500fa02cc26b80e1061e1b3466781c9002e081c691821103021be40d3860712762b94032883888a31be439e87b8842302b4147830f1a16084446e423d8166135c22885cf077a02b407085a3047911460598549077a02b40598a3109ae168c07086f9034e02b41478451030228ec37f851b140911462d18ae104ee) (ReplayFast.packedGroup 6 0x127c21585c703ce08ec143801912d213bc28182ff0af216dc34f406f802e209c202802f00860a8c0e08311058619bc705804189d206ec13285d5096a06bc68f4017802e36ec020806f08d6127c00085ad008a00bc33185d50cb2169406c407181a6266431e81b301e901be020800104ca00bc6dd80450141010e6a386a316bd010603780170376027c021804104e220b42644041913e00bc000806f018a010c00b80d30d8202ac0228659013e16943798d5503760104058825901ee023c0f2854705fe2d7c0ac8b328087005c03780d3018a1b0404f81bb0b860004021827101da21244078501105a07bc19b82d10e12028a021c89f000200bc00b806f01a6031436080ab008a196404f85a5022604a402180708157170c2d685d30512030c1b74071913e00bc2d28405096a175403883510cb61b8a047c5d501ee2a6c0f2407195a22b6440b8a5115aa129c1d3406f802e01bc29e80ab093e171c04786b711ce106403889a50a6e0062047c06f002e023c09640d981b202c43798d55067502c614b874510722cc45608b4d016229ca096c34b002e36ec0008045005e12040c086590479036641b8b59157a2cbc5378b490163057c2338413021a183a055c01700de023c0a08dbb0002011401780a18cb202aa047c2710a7a170c0dd850903d226942e386ec80df005c037849f0b8e10ac02082a3090a0a8405f8075832214da020c5ad0b8606ec28489a5008203b436084650d6901be09180170002011401785a50b8606ec06c889f0a1219640898129008601d4076802f0cb216b42d280a10bb6190430c806e80eb06ec0cc84e28087227c00085c30376142400b85ad0696098c0bb818103da014416883610d82354c2d9833704be14140218247046101be2ea80a508be07e42db881f16461aac54e401d81a616b41ac84310c7a04b427d4017803a000402282a9005e169400b846b016236ec29d84b5043202e40698113025201bc047807506b20dd429d80d300ea0d644cc81b3051205e42c780f480eb01d40f1417985120d644cc81b3040901be15485a50de6355437c86670baa05e403781d70fee15e410a81f8843300bc0588dbb003a000400b846b0baa12d429d849f008a0aa42d286f3022a35540b089a30442023c10c822d0a4e0f6422f83a2845b174c2d28dbb022604a429d849f0b5a0d2c1ad840b1aa606040d981ed03d2394415542198baa16943798d55134604540b0811302521adc150834b08be102c26184e504320cfc4d342218552169408a81610de6355408981290baa0acc0bc86070696136429342198b4a062c4948915124224dc14a822082f30aa42d286f30aaa35540c5806e816302c400e4123904e0a8a058c8270546005e02280d912d6005c05885c70d6e2654424409f876a23ac1b68998803b209c000802f008a027c00e801702460e0420385df1719005e06280d3008a03643608849002e0694058401d813e00bc0008045003a048c0a0c41508f2096c11a4123855202ae2d2850b01562d6200ec04501620f3c07f85df003a23ca058c1bb0b8207a204fc001005e02c415180c501a6011406c86c1013e069407cc0171091027e02285ad013e174c1448641085e0f92058c04501620f3c07c82a281ff25ac05040f98376170c11a85ad01da02842ed8179002201440f78849047e2262076c4170a9102c6151802f000216b402285c30376142405885db01b2027c144896b03da014432040d988f225e2058c0450b5a10ac04f85d307c9027e15485a50de61aa46aa85d5096a10142aa806f0316344c6a3883b16be2ccc53a888f169d01be4d88977133619d44b1400180de000406785f2800301bc00081910332354c1bc809f054614f413886ec813f033c25085ad08ca07ec0a340018f9601bc0178001054614f41388233019e19e412181e7048a03e2000cd9f0baa12d406784a10b5a06ec07f800103ce1784116814680df033c05885c7013e0bc4037863d07521f2c09180ed09f60a8a058c09f0942033c0a082f107521f2c72a85830eb6204a055cb4915c62cbc1fc8438813f00bc04f821901b2209c0228a851b3e175405580b081b3209c6cf80d9049502ae0c080cf0b8e209c6cf85a50226219c37981290d721aa447c83750b0602ac4b5845f054614ec2474375830201141a589951092102a10cc09f104e00bc0228a851b3e146429c84b50baa02c410c824b06ea14dc6a94375819e171c6cf83750a5a117c2d28db31b6e0cfc0c5837f1a1d0cfe4bb899b06321c9210ccd9f01b102c64138d9f0a1603645a4409f904e00bc0228a85019e367c2d280b1013e06042ea81130de604a435488f90432167c19f8ab116462cec392849105fe0c0408480e514c10cfe022802f104e2a1443386b9008a086420b8827019e367c2a483cf0859086606783cf0add02c66cf852a813f209c0178045150a033c6cf81250b4a12d419f85d50756103408986f315b226c455887a716462cec01586a90e4a062c6a68491062e337c10c821f073a027c03180b087570114542833f0a6e354c02881ed0376219c35c8d9f019e0eac216c0ab08be142c2ac43ab819e10b41d5433f819e12842b78147067e01e22accae30ede19322aac8fb122a248445088e88a73367c022802f0b4a14e447d8a851252245423384ab12422cb439245498b3e166c2c881bb0876)) (q (ReplayFast.packedGroup 6 0x2864f6845f08fa131c330406b800236ec007802f076219642d284f3014219841be842500d6156a055c4131ac5028624184f30991023e6dd800116b6059201bcdbb00020592007cdbb000200bc42a800f051202ac29180011b7600dc1078661001e03946dd8001005e221417985a50de5003e0008dbb006e083c007802f0b4a18d40478d9f0a46223443a87030df204a434e8386811f148c01b8dbb000219840008dbb006e083c25585b7005e18d42d28103110900de3ee808e801f36ec000802f0b4a046410786590ffa003c144803701de059421e82ff0a462214050815f0a7a109408b86f90f2e04cc0d3869d04a207cc10186270a860c541c382d5111902860008dbb0b4a00bc37c81a70312109430386ff06960d44446868506f900de6dd8119005e196429180011b76083c330802f0b4a0284442400f8a4600046dd812302ca00bc08c84250ffa083c32c85a5022e059c0b5816d01da14f4442887502be09e418083d1049e07cc128803704660ec400781bc81db1ff407c811105b203b2091c02f000236ec08c8659041e198443387050a4603fa08cc08f060e0952047cdbb000205941b5808e822304443e4408f805e00046dd85231086023c43a4111908621d416c88ae821f219c38240e5851236ec000802f1aaa1aa40ac82ff01ca04246f0855a8207210443a40ff910a19d443a40f990860ae447d40f786d61382076c2b91491035e05e84c6814f1b64395408f915e07d413c82f90b4a184c19283d480df157418c85cc808f1184023406385e60282023c09f0626172a021c5a506a60842020c2eb05da25da01ec2a106c20292000c045005e01042df8001007a255c3ee8050807b010c00080410b7e0114017803c8087000402085bf008a00bc021895707660142021c001008216fc022802f150a01bc0178045008216fc047800180020ea402080010d360c22000c0430002029c138853d05121f7c2b3400180c6010c14480410b7e0004022802f008e02ae1868426808f03b41a985a50a162cbc2a08046814f029c031c043061a0b1a021c043015609c429e804100c616fc000802f01ae15b44f885670a8603dc2e280ef08fa0eb207bc50b157a2cbc53783010b6e19243c240ab80c6029e184804080c7010c031806f8a7a09c447840638082042c2df8001008a00bc031873f0b7e146c4e180a71665018e2df83c6808701bc02085bf0002011401780ab172600bc000804100de02ac06b85bf008a03dc22080ef076a11f408184f706ba02cc02185a5022605243798d5f0a160e4c1718abd14de24dc2a08b4915c60eec1e181a919d20444087839d00c6385a07bc50b165e29bc053c5b708c609e405340d78b7e03b2055c5bf008a042c07a80b3015626444cd8463149d02ae06b85a501562a7452c827906021a7a055c40f08c61c9c45e8ae514a202ac54040f584d627c2055c3010155035e548890b14ae04ac586830104f2136c29a82a50a860e0c1648ac480df01042df82a3005e0004020810b0a3601ba055c2790ded01be2df83c7008a16940558b330aa2011e23182108083011c0208dbb01ae00bc07a806f06c60a8a037c04500dd03d606b8045005e01445c882a281af011401783b31b2a01be028836b008a1cfc176857280a3014446482ef12c5014617c82ed11d101060178047000201140378dbb00820ed402880d706d603d206bc3b500a236ec076405184ea01141b580d7123a01440d24041805e00040378dbb008e0104076836b008a03d628580f4808309d402285c306d606ec02080d680df011c4bd806e81b3103c22a406f80de034e6dd82a280df000401780450b4a365452683c70df21a743c283530086266a023c02f008a01bc0238dbb150a09c406c803d8a1600f2037c50b00dd030e13884a280df034c1a9802f018636ec0fe804516b201bc4df40f58b4a2d642a0835308da0842069c02f0002011c6dd80c301de034c076809584e206ec04a819903d1034e6dd80d301db142c58540d39b7606ec5c384fb10ee152c5868a570cae04ac13b85430a25030e0698353018503662e181bb123a142402885530835034e00080c31b7601140178a4d0b4a010c08a89b106ee266a061c0011b7600bc548802f16022bcc52685a5013d02c62078655098d011e6dd8047000200bc28d80ab86a62c3a051c6990582355435c84ab087e0562027c04f054e0f7a050c467013d011e6dd8046813f16dc2558ba51065011e022802f008e023e28d801c808f146c023406f88da010a023c02f16be0004587846d008a270c021c5a506ca0a74108403d957a0bcc4df401d95860bcc4e140179b6a0a8a000c001002e0ca4000826f0906126425d40178002005c00083090932120c1b381bb021603b401e8730802f0c2424180bf076a135a000c0170086000400b806f02460c2c0dd8621116e13bc2cc80f7003a25f2000c0170002010e13a830b0645010628481ef00a2069436080f88003005c413802f03820c44161866f1c1619c408c800100820a8c24f842b0966171c10481c109d2170c0dd8509134a006425a85d502d2011c671818f1a05010641381c1080a010c02082a2800300bc00b8827000201bc1518827093e10ac2d283b3073217540898129011e06040bb834b01fd023e2e181bb0a12171c04780510c7a00644dd8286811f16942e181bb0a12) (ReplayFast.packedGroup 6 0x1c2004c04b002e00bc004406383a217da004c04b00c6019403a800113722ae417980ef0eae2d5c56f83fd0c96002c1048405016200c4210846d0eba0d7467583650786002432940b1800226e455c82f315be192c0af808f025e00da047c3f1094a1312032c06300ea0004025808f001603bc3ab849509f60192047c00100c601d402583b50536192c3ab8b5703920ffc05b408b81de232c06f810081033694316407789720edc4084063809611040e080010622018c03a8b6916ae2b7c1fe807701de0b0c20280b306ba19bc6758cff1c2a03a203bc265009501d66cc804a80c70004005804b1b322d5c4dc80630ff20724038807307dd01c65348b09106202045a14063876a0a6a025c02f009636ec00089b901162ae4179800b00c62cac038803700ea103c03b8b7915bd01de13889f080e336ec00085ad093213fc3bc88310f2229a449e8b4280c7012c6dd80011372002c595864b1b7600045ab836b00c62ae2027c4ab08ce1602020c0410c6a258a025c00b011e255c2df804b009e00040588037081e01d40178adf13722ae41798b788097023c00585bf12ae191400080b1054600bc000864b009619643928b42806f00dc584404f80e2002c04785f3018214fc24d8073009e08742df82a30b8606ec360850080e30004005808f12ae16fc058807100ea00bc4dc88310cb2035c58440758242065a038c08f01e2002c0478483017e06440d9828b04b200044ab85bf0eae192c03a884f00e2163c0bf820300ee143c361408f8002022c6dd808f01621d5c15183ff08ce0dcc292804a816f20c43968ab8816307dc595408f8a0e2d5a045c957001501de595883114d211145a140658a222d8a013c4ab07fe009a005c02f0015009614680b6801700940058065000202c44dc8931115206143ee8a6916ce01dc195832704a20bfc1584065800216fc4ad400b84f60094000808b001611ec325847b00022d0c0858b63002e13dc56f854f16cd005e085847d002d002e000827b01160094032800f016226e40008b2b1612103c231800b01ea02cc30b400b80022cac4988b6900022ae43d787b10015012e000804a80cb00941ca8001011e36ec4dc8b2b10620194584846301b101960008dbb04f626e44188b2b1262192c55c802501161264241832915be16dc032811702c602ec09b829d121e2d0c18b872481770c6414c84d0811f000413d808b011e003c0588ab913721ec43d7893116562da40058b08816316fc012408f800209ec045802501c22ae43258931165620c45b4808f09ae2b7c03283fb10a60f0c0d5838d06f617fc5a1408f804a0384151404b85fe0b1c3c840298f320afc15e896e804b00bc6dd800116ae00a40008dbb004a07040cf864b137224c45a1851505720be42548ab9011e2c240e48b7d15be14ec05887f914d202040258830810302f404040b1896a122468a408f80022d0c07b8831011e2cac0e584f4811f12a449882f9082601a456f83e10ad629a2040c3d30c3900a60148dbb00022da2034c467100100966dd8001004a26e2025c411060a36dc6b1834b073500966dd8001115216a40258dbb00022d0c01284670392099459540259b762a140008ab90c06027c35c8b2b004a07f43ff404b805236ec00083a916d100a6294802f005236ec0008b56805300bc0148dbb000222a201bc4cf151100c64188d9f161100a601780291b7600041ff864b157224c430f854716cd00a66dd8001005200bc4dc4029805236ec32580010da20ecc2268265000207241ff85251b6e12a45a140299b76000432583ff0062119c01483b3089a1fea014c03108ce0ffc01482f90ff500c62928b2a805324ac25580278982158c40640258fe60c64265400b88c6103c22a85b704ae2de430b81150226045c05884c706aa0d340ad802b02e202ec14e81c7043e05cc005804b0c4a1844034802500520204190861f1bd217a41bd8448801f169c2d489888003003c383800f1b7a00c41408dbb005e000437a80d5055a0ef401b8027011e0804323408f8302064c2d2808e804f13745b589f0800304442e1800f0502000406481a1004e234c157817b0b8610ea047c0b3045e114426d860a80d703944578b83111900c60078707001e023c15686f5017236ec1de82810b5e000401780f90b8636f40f080d509be03b425a85d503ba076403585d30c8e0b2c11d8731006232aa035c5e30b4a064c37986f90d521a740358a4d039903e600786f501720ef46dd8001005e0354076850d0a422af45ac806f1615039644282f70f91023e00783dd001e36f41de85af000204442e180c9030225d40d08119011e174c227841f1325023e6dd802f023a00042d280e501f2219c08b808f0e0a059c3da81d901fe228a08cc4f9001d03fe07f889682230004081cdbb076103966dd802f023a0004433870501c903e647d87d712522454485858511d103b64518885111a01bc44b40e585661c5c56040c9855a003a047ca6103e2292404f8a5880d7206c1a48a56801f36ec017800f00022152007c06b000236ec04781650762003c29e826711e1003e01780011b76003c0b284ff063a2a140c480c906fa0f6c21240c9800236ec007845902c9028629e84ff00e6100c10e80c90bf901ae01780011b76023c3fe8659001e16940b2806b063a02f4050837d0df21a740e784110ab5)))) (q (q (q (ReplayFast.packedGroup 6 0x15c02c874705ae16c46dc403f9bca000c01f8933040d00fe02b805919ea020c02c805719ee00fc3d185e90a9a33bc1718b45061d00fe02b805911b2000c03d803f19e5020e02b805919ea150c46c805700b233b404184bf19e60f24203408380ae01643b280f109a616d46ca82e2807f12fc676400380b600fc02a800300b2331c041824719b1020e001805b00aa00fc02c8cc7048a334425b80ec807f12dc09280030272049c02a8059049a330c061805900aa23646eb8cb319922ebc6c3803f135a110c04141278006236402a8059175e04942d58127047e0c3c00b864f1201049e00184b7024d04e60928247048a379425b800300ae01543f0412581920ebc092412780aa01646658cc90bd2330a092c00300aa016c2e48059198e0b7c668805500b601646638247096e3364076c5e919ad007e00f85e081071d8418087588007000c0e2807300ae016c04182cd04c204f407687770eea1dcc1f386af029e0cb43bd40ed81da015c02d8055024a1e4c069806706ae139a092c05b00aa04943c0835707821a3c093832d0f35049602b805b00aa0f9c3578149029e0f0419683570f0d03b602b879f0ece1e543c1875109521bd44a382f30e75026602b805b00b21d943c980f101a6257c1994083824a01cc02b805b00b203b43c987a30132100425680830da503b602d80ed0ee60cbc3bd412580ae016c3d2879d07ce1abc0a7847281db015c02d8055060603b434787550f35026602b87750f461e942fc8792810705743c6806701d6034a01fcdd71b0e16ac2de86a70d05000e09c813b0b56000c2f081fb0132007a011c5ab00ae016c02c849d007e000c13f802303f608a40928cf10272000c04141258006127413088ff0865008e2d580031246008c1d789d28047015402d814b000609fc1138cc10446333410484bd024a091466881d5004632fa0a5c0030b56248c1d74083813205ca001c05b00aa071400189ab176d000e0398083048a0ebc0014083838a016c02c8082807f016c02c803f038a09f4041c9ab189900fe13f8177007e121c17083d7112500fe2438173007e0d740bd802d093a05e4041834309aa052c386417b82ee0b820bcc49d081213520bbc0cd02e7007c13f417182aa1ab434e87390e6e104c31f873a82ab015c02d80671a9e1dfa08fc793023e36643c6411f8ba2015c02d81d30d5a1a7424280d30f0a1e7a088c0010ea503b602d805500b20c0c1fa840081c7000438840d585d21c3a04dc0330a7e27bc04d83cb078a11ba04dc0010066038c038c5d30cbd00ce01980d500e2040c08884a90002367c08180e907f2192c03b80ad01da045408f815506a20eea038c03301aa03a432580011b3e01dc4f78499069609cc03880db022a05540768bac80e300042d6867b086900f640b8a8102be2b62019c639082a11e411a8107006600f419b84b708a60cd42c9809b00e2142c090c4fd024226e208fcb57023e131203bc6590a3e01da0b5c271011505a600c891b11d9059e2dc886482531074372845681e7118c2634013808a04a2006c0f30026003416741418a7a255209fc001146104de0008a188267119c3fd412f800221a2096c0010fb104ae17a821a825300044e741238002208a090c0010e39037600980dc8233084c44a81a28223000423b410b849a06d2081c001108903fe40584691b2a26c207cc0f90002218207cc00113be0ae44a440f7800228f207ac0db052600da078c001139503be0cd881e806300c446e40ed815a11dc467839f147502ce059895281d300044674031806228c2070c5ab0b5e022a01bc001146200044a98001006d02764a2804510bd025e2db84ab081e11842d38833098e1fec08a81f911ca053404b815b07d2027422340df82121f9a06dc00112a103662d28d6281af1a54291894081a700044fe40c98b56263a061c241048e193a032c30100c9030625080db08b502fe0008a3681770d4c41a40b780022912059c7f5017a281a058c001071e2852007c5a5001d029e51e851f145d025605386d90fd5011e2d38046811f11fc3f7408b800205f2040c885060221d203ac5d50a3e04fa038c001057501962d482eb0a8e14cc4d086f30e0a357c2f8848b0351018e2d482fb0225012e26d822e806f0114291886a8063062c0c38953008a21aa017c2f907a900a60c5827905da07d430386bf0d92357c0b3869105a5005e16e8600801708fc19e40098b4a169c444400180021c1c00440018012002c00083bd005e2d1400b80d51b7a00a2017c009008a05945a2800b801236f40048001077a36ec069800b0dea00a605c8029005e168c4188b2b1572178c5a182f7095a00c41c58adf1aca2d9a018c791127a29a2014c001005e2cac55c8b0900de2d5a00bc6f50011002e27c8009802e0024000800b005236544ad400b8012002c6dd8474802b229400a89b2802f0024081401585722aca004c00b0096002429e8017002a11740db8586802b005c025847d0216005419c808a802f00bc00b8125001236ec025800b00022d5c01880c315be2d9c56e8b42802f36ec0008b571062005c55c815f1372192c32c804b00ca2b7c0388037039202cc03140719b76000456f83f9011d019600080091b76002c025809516ae2ae40af89b908d600dc0e480bd168602042654017801236ec025800117222d5c4dc82650392) (ReplayFast.packedGroup 6 0x4e18881030c96001c038831100ee00cc03a801308ce037a056c013007201e408a815d082615d40c480ad02a9037e08a81611b66193401e40078c52001c6cf864b00820004136804d02061fcc01c40ad88260bcc09c8d651aaa1aa40a3815901be378202ec0ad00b900b6056802c806b02b401a413f815a04fa02dc0ad00b500960568024816702b4059407b815a01ea07bc0ad01ed06260568908807b02b401e4031815a00c2077c0ad01dd03d605680f4817f02b405f4081815a0202020c0ad0081061e056863480a302b4028406b815a01aa00ec0ad00390256056809481cb02b40724185815a082a068c0ad01a105fe0568192823b02b408e417d815a06e20bdc0ad12590246056809082f302b430a4177815a1dc20bac0ad15e505ce0568b3282e302b450a4169815a2c8a0aac0ad13ed05460568982829702b45684149815a2b9a0a3c0ad15b104f605687c8827702b44a9412f815a281a092c0ad114504660568928820f02b45af40f1815a28a2067c0ad13a9032e0568808816b02b443a40ab815a221a051c0ad112d02860568884812702b43fa4083815a1e2203cc0ad000228ea039c47106a6062c4e84007800e0b32038c49f0249017651e8a3b116a27da003c32b00ba16cc039800680bb176c2cc89570a620cac11581190285001e1d78006805b00b402e836b12ae059202ec293005a000409f80ab025202841d78070806b000446e402d806a0a4c09f802d08be120c02e80830cfa01e2041c13f006e09a428d812e80f302dc1a98305007100b614983bd0cfa01e41708107012600b203cc039077a033c05b80b90b4a1be434e80ba806b0a4c00083bd016a02dc028849d027e0a3c187803506a601e42ec80a308fa020a051c293023e02aa041c0b1081e117c39380e880f3020c078807106be31a201ac001077a127426a8079010603c433b803500e101e624e80a30cee0f5c0658078827316a41d041378026365454b81358a16025a009c013016102960528742825702941a3405d814a0172094c0a50d41049e052898e824b02943314121814a1ca208fc0a512d904460528922820302943d040f1814a07aa076c0a50ef1031e05285e6818702942664083814a178201cc3bd007200044ee403f83fe020a01cc0390b9e000406189fb007204dc50b8d99007e2822061c5e5007300e400080c280471b04063802281c702942e9896c81c30d5c0ed81ce8187147c50c405b808a016a054c53d05060b9c24680a9046d02be1ab86e0814b030c05285dd0ace16ac2d7832b015d035601b80c987c621aa061c5ab0b5e029419581210a3e000412680c318ae302418c89e8818716ac00089e9062e0c7c606406787c6019a052c3bd01c209ac05240af824202ae28d80da814b16bc2d580db0b5616bc28d81208147050c33f81468133119c1b940978002283a03ec07d1511023e30183b880fb01f40478045006e21e2047cd95016d000e00180968107000c73d407b9452119c50a4067806e016e000886a80af015c32181951189015e0ce860c807f119c0518784806f015c0e0803f07c600da01fc2bd007d01662788dc480af365400085230a2e28aa02aca270a36288201fc0010a4628c201cc001143d009600089f68047046c012401f85e610da001c0010006147c3a84003803e0ef43a483bd003e044402c80030072011438d8d9505c614343b34003822200fc1de8023003e1c8c17e805700aa16fc3b28059026a02e40478003090a040408384b510e602bc7288cba80b318cc35483bd003e04442df876500ae016c1f38762803f008c00f80010e41007e01f811100ae015402c8067008a007c03d812b0cba054417480ff070a034c413874e80f7007c03380450222000c03d86e701fe1d0406a85d102ea366422f83b90e7101ee088801f023e000401f82e90c6e00ac02c80550dfa1d42033c06700021c62033c00100ce061c3a84067807e094c17b805500b2085c32e815105d2000408885cf0e9d00e600183bd00ae01543898733070a1d7a011c0230222015c02d803f003e1e4c03380d3007218cc35481d300f500e6011801f007e019c0698793077a1d940888057007203c418083bf00f703ac3c640398046007c01f806701a604441de876500ae015417b8793090a04d405c800300b601ec0e984930dde1e3425282a1014a16f4229812908ae361c19b80af0072172203dc1110046007c01f83bd0eca015c02a82f7026a02e46d480ff0b523582033c793077a1d9417b811100ae016c02a842100ce02643598163070a04d434980fe807f000400187108047000c07183bd00ae016c01182f70ec60f9c357814f0eda0ef41968766807300e40b440238046015c02d803f05d218cc35483e700021d3201fc3bd00ae016c39987630b5235841f34023877a015c02d805500461d8c1f386b302c604d405c86f50e91008e02b805b00b20ba431986a907ce1e54378879a803f173c088400382220ef401180010e9a007c2a2800100f6000c02d874f0b421cbc3a584a90b5202aa00fc07b007e174c2d580830942007a041c45f00f600fc001805b08fe032404180c30f021e2c1068772818705540b8815d0b521c5408a408380ae016c3c980d307221dd203dcdab007f00043a3803f0e920c3c02d830118da015c02c833302da0bac08b403f80021d2401f84a50002)) (q (ReplayFast.packedGroup 6 0x180c36d8031022a055c0be855f071214a41c984ed0145009605180450161008e00080050d4a006c067801f004a00e40328078803f015c09d401b8202014c011801b0076007c01a8029027d006e01d801b004604040098031016e048c02380b08077001c009810100460bcc00f871f0de6357c13c82f307a207cc04586d7027e0604025401b820202dc080801b00a500a601480788037008c179801f02021c7c016811502ae006c41a80388047000435240218002013200fc091003b040405b401b817a0042009c001019d001e01c80010036042403c800b0026007c00e8007067a07cc022813f0386148c055401d803a008200fc01d003e008604982f70d49007e00585d3023e04fc2d2801b0212004c00f80450042148c09240218952159200fc413082205c400c812e8027006c084813f00f2002c00e85d300a601dc009801f023e208c2548947016d007e2d2801f082202da00fc8b902a9004e029813f00f2002c2d285d3003210d40388023002604da00dc0790016001c09f801d0dbe1a1c043807703e6006c038801e8037002c00e813f000e1b7c34380770b4a1be434e80b3017602da005c00100f203d400d8019027e136c2d2801d0042011402980770016018c37986f9029e355401d805d0071008609f851d0191006e07a801b027e007403b80450a3a039200dc00101ea04fc03c84db0b4a007410482c502261bcc37c8117029e18146aa86670d3a058c2a385710cda07cc02b805300161474028803b017a075c0c6818300b60bfc04381090262125c0a68319011205dc010801b0abd016e2d286230aee0d0202bc04501a9014640e807c80630014019805701c604fc00080510526025400c8155016604bc018835700b601ae2be822e80b70d5c0eb8a410cd6055c0704057803201441498095000202cc09785a9027e00c408a86f902ae199c03988e0806700cc07b403b8afa09dc2bc803a80a3014c03f8053027e00641de8181008a148c035401988f203ac09f851b082a015c022801906960d444be8149075203a200cc0eb000204fc00c8057008a00c4028804a80af03ac033401981d6016c0b2801906d6096402b808a80b703ac02d80750d2e096406289a50afd01d6075813f0a36000400c80a680a301440028094804b0a4c06d4005804a0074002402580022ea4016813a8047104c0aa839f0d4a0bcc6b184a701e1007e01186f0803b01e4012801d077a007c12282ff0072042409f8001047e0934124864f075e01d4041809b04da05541cf8547072e377c15b408389b6082416281550a8e0e7c2fc86691a56349c68e84b1095e01f4041825d02dd01d600e80010ba604a4053401f803e0804042401f803e007202ec26d00ea06c2012c01d093a050c00e8025003f0a0c00f4025803a0b9c1128ae1003f00b4029401d8072049c012813f00f200741b580070d0e007c011c39f02a9007e34384db0b4a007c352401d827e01e426d812700ba00942d285d3020e0524254839f0d8e02fc0538a5f05120b9c0f9820305ca10dc369801d02ba25840468023014901760938025027e01e42a3805d028e0e7c40c82b70cda05a43678d9f034e1a7406880d30dba20d40c080b9053e1234029405d80f2151c09f84a9116a01740f981450fce055202ec55705ce0a2402e4025827e042401280a9020e049c0a3807909b617e42a3839f02f219a404c40a9804a0004093805c804b0424090802506d6001c09f80ad00f2136c05486af029e18ac0f9808505121a92056c079027e001c26d80a90d5e1aa40a781390c562eac02940a9873e0f9c3db8a8702d202666cf80d2803f021c36f81f3003e014a048c353027d02360838d4f02e501d620981708097012c03c406d812e142c506405b817e142c09f4053800204ea01dc5710bf60e5a019c51b027d005e02280370279004609687aa8013004400083f7077a366401b8db90ba2164c07d8485090e39bc00480e7079a03e4099885e802b2174001886080230dac6cc85d11b2a0c6c29e88ef1cde004473082390ac20fdc2e980c301f636a42428039124a00dc07c83a5002a13ac04b4015894e13ac01b80150e6a222a008c00107ee014c6cc80110ba2121c02b803701f21a5404c885e801728fc3d54007802e01c400b813f0b4a037c1b580330016004c03a800700ee02b4374400b8066005c09f8079048a037c29e828300fe002c06082e703020d2c01c80750212181c37086bf028e1f4c0a54033802e00661b58032802f09141b5853d0032005c0b58232802f0dac00c80ed05fe005c05f80790072153415a8609073e06146aa813902a1005e122836b01da00640c08079012202a401d801700b6112c045403b86d603b400c818100f2024412282e7011a01b401d40a98522108a048c13f01d201dc1ed80b6811b01e400c813f09b6037c38f82ff04ee0a2448d808d06da10a2046c03900ea0244136861a80b700e403c813f01da037c0c0824505fe0b9c084805b077e02ba02dc5d300321b04052836b01ba022a00cc0ed01be09142e982ff0506016c05482e7030206740ca8109027e023408d8039003201e41df850d017e04ac057c03900ea052c0578174811b0914076853d0017002c04640ed8202174c08880df01d90406022806681db00e41b5807100ee192c37c869d020604fc5dc80b681bf14f4080810b01d9) (ReplayFast.packedGroup 5 0x6600583bd0002011406b401792320012009cd990009002e0028d990022001402c844f0172002a008c5cf0009002e01b83bd000201141498859013a2184037885c800f1744002c01f0026004400b800b003200140118007029600f42db804e800f001c0114005827e148c00b8013004204fc2918011000a02ac022801c800f001c002c101000a04fc00b85a50016006402080690161001e09f85230b4a005c00580190046006c003817f00d20092011c13f0a46005c0098021824a0114081401f827e148c009802300420014014801b003e049408c818b008a03fa014c023002e0084002811d0026004409f85a5001600640a58147007a00c200fc023002e0084002811d003e04fa011c017000e008200dc13f06a2005c08e80110b4a0fe400d401d8022005c0744013802600140118053002e001c002811d002204fc00e818b01d2007e1a8804a803b005c003803480270404029802d00250046008813f0b4a005c0058019003e00a401c802b00ee007409b805f005d0076015801d002e007c015807700160064014813f0b4a0004081807b013d00c623388328057007c0114029803e005c0158007002700a4009402b803e008c09f80350016007c00c800104da014c0c5800b002e04742d2802b00f2002c00c80170162047424f8039095a2d4c06d853b08060d1435e401f803e002c1428052803f00140168017030e0a4c0058019000202c4081804d003d00be37c81ab0bfd007e017813e8023000400f800b0022005c0028001009a006409f8293030e00b40588103005f043c0ac40118046014c00880388057169437c86670906213c1f680b9069601ac0eb40118016006400b8023016212b420980290026001c01a8077000209b409f80110d4a062c02485a5113a239408980d903f2054c18b802b06620fac017890f043e14bc0d68061007d00a60058019002e008c0588001058a013401c893d0021008e0058017006e01146cd80b50102008c01c4021802e0082011c00b0032028c49e813c803b005c00580190161006e0058019026603bc1e14017802e00ca005c13f0a36002a00bc3a900cd002e03380f70752006c07a80790046007400b87ab0a8e00a4374807700a20084011801b00ee05ec005803101e604da014c017008a14a40504017803a008c014803b00ae005c3d44057803a00a403c85a70a8e008c0bf8013022e05b418086230af21da40868038807701e40bf803b0a8e0084028c0bd0b4e04540ab805b027d00ee03c80cb00ca00e2014c023005201140088029008a007402980230036002c08e8031017a03cc0008170805301e42a3801b004600742d3800b023a))) (q (q (ReplayFast.packedGroup 4 0x62021c03710c900ce01b885a806300dc431402b806200ac17b87bc80630bcc17d8030801300d41a9834f00650016004800480830ef407c403f877a1a5201ec3bd128100ee23f800480730ef409b4035877a01f2019c3bd14f900c61de87be805f0ef4408402d877a25c2015c3bd108d00a61de896e80470ef45594021877a23d200ec3bd13bd00562428004802700140098017002a365401140158002004c00b850b13fd004e00280010016004c6ca894b0a162532009c0051b2a001400a84630026008417985a70002173c288809f1445005600e8013800a000400a8d95002601b200ac00508c6008417985a7084200042e780150052027c5134029800a173c231802105e6000400581410052288446a80428053011c0104015800a173c01b80010029009601b800110b9008e0008a00804300146ca83bd0002278428583bd0002278a00fc0051b7627aa00ec0051b3200342888096803716d42db80968033000401b885e802f1794002400b800200146cc800a801b3654002400b801a006c005845f002e0412005c0050022011401b8059077a0064005801701fa02e4066801d1122034c0ef84c6803b011400e855d037e04da00ec07d02be1f0200dc011008a00dc00c801b000a011401b80590022217c430846110b9006e430859710bd) (ReplayFast.packedGroup 3 0x3fc09a800708be002c25583f3149e17b41fb82f506d20504461401385e6001c007800306a600ec006845f149e04d2001c00f000e00ec008800b141a28844a582f30005003e003803b0022005c0698013006a002c007800708be27e44a182f3011e01a429d801e8027005c00880d3001a001c01d845f13f228040138a04800b0034002802b0022001c01b8043007600641b481670026002c003803b003200540128041006e049c01f83708027002c003803b00320054012804108be00cc1a7898a800b00ac008800701f600c400280128063398435d8405002500ae0038015000e117c0058037004a00c4015803b05b6)) (q (ReplayFast.packedGroup 2 0x28d2001c00f001a001c01d801b0022005c002845f000600e4005801d0956004c1a98009004614ec1b483b910fe0b040ad878f0e1600bc0ac80c70079004e25583f3149e17b41fb82f906d20504010400b800e117c00580ff005a00a425583691319000e002800f001a001c01d801b0022002c00183530026) (ReplayFast.packedGroup 1 0x2001c006803b00da0044001800f001a001c01d801b00aa001c22f84ab000a009c1b485ed06a628ba002ca2b000e117c1a983f307fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28209 : (runProg 6 (evenMask 217) (s28209,get4 s28209 0) p28209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h87 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4972,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1051 87),(R Z5468 u27 27),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2054,Z6292,Z2054,Z2054⟩,Z3326⟩,⟨⟨(R u7 Z304 7),(R Z5121 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),Z5606,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z6616,Z2280,Z2280⟩,Z3611⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5264 u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u63 Z1557 63),Z5772,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2663 u116 116),Z7495,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨Z864,(R Z5369 u117 117),Z864,Z864⟩,⟨(R u36 Z1825 36),Z5950,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R u57 Z2948 57) u61 61),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5031 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5488 u27 27) u114 114),Z1103,Z1103⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z5174 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R (R Z5626 u109 109) u114 114),Z1313,Z1313⟩,⟨(R u126 Z2393 126),Z6708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5290 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1630 u64 64),Z5799,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u52 Z2681 52),Z7631,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4195 u27 27)⟩,⟨⟨(R Z913 u114 114),(R Z5392 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1885,Z6028,Z1885,Z1885⟩,(R u121 Z2964 121),Z4655⟩⟩,⟨⟨⟨Z87,Z5068,Z87,Z87⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5513 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,Z3472⟩,⟨⟨(R u76 Z467 76),(R Z5202 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5648 u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6953,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5316 u27 27),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5825 u109 109) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7812,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4303⟩,⟨⟨Z970,(R Z5413 u117 117),Z970,Z970⟩,⟨(R (R Z1949 u46 46) u54 54),Z6108,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3058 121),Z4911⟩⟩,⟨⟨⟨Z261,(R Z5095 u27 27),Z261,Z261⟩,⟨(R Z1205 u23 23),Z5570,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2243,Z6516,Z2243,Z2243⟩,Z3545⟩,⟨⟨Z493,(R Z5227 u109 109),Z493,Z493⟩,⟨(R Z1495 u94 94),Z5744,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2548 121),Z7101,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨(R Z779 u12 12),Z5337,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5854 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2914,Z4435⟩,⟨⟨Z999,(R (R Z5437 u27 27) u114 114),Z999,Z999⟩,⟨Z1976,Z6208,Z1976,Z1976⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4944 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4977,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R (R Z5473 u27 27) u109 109),Z1076,Z1076⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6306 u80 80),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3351⟩,⟨⟨(R u7 Z336 7),(R Z5151 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5611 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2289 u100 100),Z6636,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3649⟩,⟨⟨Z599,(R Z5273 u117 117),Z599,Z599⟩,⟨(R u87 Z1581 87),(R Z5777 u114 114),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u52 Z2668 52),Z7516,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3884⟩,⟨⟨Z879,(R Z5376 u114 114),Z879,Z879⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5968,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u121 Z2952 121),Z4581⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5492 u27 27),Z1112,Z1112⟩,⟨(R Z2161 u46 46),Z6380,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R Z5181 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5630 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2404 63),Z6833,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3733⟩,⟨⟨Z654,Z5296,Z654,Z654⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5804 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7697,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z4235⟩,⟨⟨Z917,(R Z5397 u114 114),Z917,Z917⟩,⟨Z1895,(R Z6044 u80 80),Z1895,Z1895⟩,(R u62 (R u57 Z2972 57) 62),(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5077,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5519,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2214,Z6464,Z2214,Z2214⟩,Z3501⟩,⟨⟨Z476,Z5206,Z476,Z476⟩,⟨Z1453,Z5718,Z1453,Z1453⟩,⟨Z2482,Z6979,Z2482,Z2482⟩,Z3783⟩,⟨⟨(R u7 Z707 7),(R Z5320 u27 27),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5830 u109 109),Z1706,Z1706⟩,(R u63 Z2830 63),(R Z4319 u27 27)⟩,⟨⟨(R u28 Z975 28),(R (R Z5423 u27 27) u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1954,Z6128,Z1954,Z1954⟩,(R u52 (R u28 Z3091 28) 52),Z4919⟩⟩,⟨⟨⟨Z269,(R Z5099 u27 27),Z269,Z269⟩,⟨(R u87 Z1213 87),(R Z5575 u114 114),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2248,Z6572,Z2248,Z2248⟩,Z3568⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5233,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1499,(R Z5753 u109 109),Z1499,Z1499⟩,⟨Z2613,Z7207,Z2613,Z2613⟩,Z3840⟩,⟨⟨Z811,Z5343,Z811,Z811⟩,⟨(R u36 Z1773 36),(R Z5860 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2928 u128 128),Z4451⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5441 u27 27),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3231 63),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4985 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z5477 u27 27) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6320 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u7 Z340 7),Z5158,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5615,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6656,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3674⟩,⟨⟨Z618,(R Z5279 u114 114),Z618,Z618⟩,⟨Z1606,(R Z5789 u109 109),Z1606,Z1606⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7554,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,(R Z4063 u27 27)⟩,⟨⟨Z891,Z5380,Z891,Z891⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5988,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u121 Z2956 121),Z4603⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5045 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R (R Z5497 u27 27) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,Z3447⟩,⟨⟨(R u65 Z427 65),Z5190,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),Z5636,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2417 63),Z6865,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3739⟩,⟨⟨(R Z675 u46 46),(R Z5301 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5812 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,Z7770,Z2738,Z2738⟩,Z4261⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z5401,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6060,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,Z3018,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5082 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1182,Z5540,Z1182,Z1182⟩,⟨Z2233,Z6480,Z2233,Z2233⟩,Z3522⟩,⟨⟨(R u76 Z480 76),(R Z5213 u27 27),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,Z5723,Z1464,Z1464⟩,⟨(R (R Z2503 u80 80) u128 128),Z7003,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3806⟩,⟨⟨(R u7 Z716 7),(R Z5324 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1724 36),(R Z5838 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2848 u23 23),(R (R Z4347 u27 27) u114 114)⟩,⟨⟨(R u52 Z980 52),(R (R Z5427 u27 27) u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1962,Z6168,Z1962,Z1962⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z4931 u114 114)⟩⟩,⟨⟨⟨Z292,Z5110,Z292,Z292⟩,⟨Z1221,(R Z5581 u117 117),Z1221,Z1221⟩,⟨(R u36 Z2256 36),Z6584,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3582⟩,⟨⟨Z535,Z5240,Z535,Z535⟩,⟨(R u62 Z1510 62),Z5758,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2629,Z7337,Z2629,Z2629⟩,Z3868⟩,⟨⟨(R u1 Z828 1),Z5347,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5869 u117 117),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u57 Z2935 57),Z4461⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5457 u27 27),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6248,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4960 u27 27) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5017 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1098 u54 54),(R (R (R Z5482 u27 27) u109 109) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2119 121),(R Z6336 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R (R Z5166 u109 109) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1299 28),(R Z5621 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2386 126),Z6672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨Z625,(R (R Z5286 u109 109) u114 114),Z625,Z625⟩,⟨(R u28 Z1612 28),(R Z5793 u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u52 Z2677 52),Z7599,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4131 u27 27)⟩,⟨⟨Z902,(R Z5386 u117 117),Z902,Z902⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6008,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u121 Z2960 121),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5052 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R (R Z5503 u27 27) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,Z3456⟩,⟨⟨Z440,Z5198,Z440,Z440⟩,⟨(R u28 Z1405 28),(R Z5641 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6926,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3759⟩,⟨⟨Z683,(R Z5307 u117 117),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5820 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7798,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4279⟩,⟨⟨(R u87 Z950 87),(R Z5406 u114 114),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,(R u57 Z3032 57),(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5089 u27 27),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1198,Z5557,Z1198,Z1198⟩,⟨Z2239,Z6500,Z2239,Z2239⟩,Z3530⟩,⟨⟨Z484,(R (R Z5218 u27 27) u117 117),Z484,Z484⟩,⟨(R Z1472 u61 61),Z5736,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R Z5332 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5845,Z1743,Z1743⟩,(R u52 Z2885 52),Z4387⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R Z5433 u27 27),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1971,Z6184,Z1971,Z1971⟩,(R u126 Z3197 126),(R Z4937 u27 27)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5117,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R Z5600 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2272 76),Z6600,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3594⟩,⟨⟨(R u76 Z581 76),Z5244,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1518 62),(R Z5766 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2659,Z7367,Z2659,Z2659⟩,Z3876⟩,⟨⟨(R u65 Z845 65),(R Z5365 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1820 36),Z5906,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z2941 57),Z4535⟩,⟨⟨(R Z1044 u23 23),(R Z5464 u27 27),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u36 Z2041 36),Z6268,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3320,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4973 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R (R Z5469 u27 27) u117 117),Z1054,Z1054⟩,⟨Z2070,(R Z6296 u80 80),Z2070,Z2070⟩,Z3331⟩,⟨⟨(R u7 Z315 7),(R Z5123 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),Z5608,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2281 76),Z6620,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3619⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5266,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u63 Z1569 63),(R Z5774 u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2664 u116 116),Z7498,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨Z873,Z5371,Z873,Z873⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5956,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u121 Z2949 121),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5032 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R Z5489 u27 27),Z1106,Z1106⟩,⟨Z2145,Z6360,Z2145,Z2145⟩,Z3422⟩,⟨⟨(R u1 Z404 1),Z5176,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5627 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6725,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3716⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5292 u114 114),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5800,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7652,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,Z4203⟩,⟨⟨(R Z914 u114 114),(R (R Z5393 u109 109) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1888,Z6032,Z1888,Z1888⟩,(R u62 (R u57 Z2966 57) 62),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5516,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2207,Z6452,Z2207,Z2207⟩,Z3489⟩,⟨⟨(R u76 Z469 76),Z5203,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5650,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6973,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3778⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5317 u27 27),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5826 u109 109) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z7823,Z2825,Z2825⟩,Z4307⟩,⟨⟨Z971,Z5415,Z971,Z971⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6112 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3059 121),Z4912⟩⟩,⟨⟨⟨Z263,(R (R Z5096 u27 27) u114 114),Z263,Z263⟩,⟨(R Z1207 u23 23),(R Z5572 u114 114),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u36 Z2244 36),Z6520,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3546⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5229 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1496 u94 94),Z5745,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 Z2563 52),Z7104,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3835⟩,⟨⟨(R Z780 u12 12),Z5338,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5855 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2920,(R Z4439 u109 109)⟩,⟨⟨Z1002,(R Z5438 u27 27),Z1002,Z1002⟩,⟨(R u7 Z1981 7),Z6212,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z3228 63),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4981,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z5474 u27 27),Z1077,Z1077⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6308 u80 80),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3352⟩,⟨⟨(R u7 Z337 7),Z5152,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6640,Z2310,Z2310⟩,Z3663⟩,⟨⟨Z606,Z5275,Z606,Z606⟩,⟨(R u87 Z1584 87),Z5781,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7531,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3885⟩,⟨⟨Z882,Z5377,Z882,Z882⟩,⟨(R u36 Z1831 36),(R Z5972 u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2953 121),(R Z4591 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5042 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z5494 u27 27) u114 114),Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z6392,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3428⟩,⟨⟨(R u65 Z421 65),Z5184,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z5632 u114 114),Z1384,Z1384⟩,⟨(R u63 Z2407 63),Z6836,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3735⟩,⟨⟨Z657,(R Z5298 u114 114),Z657,Z657⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5805 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7722,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,(R Z4239 u117 117)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5398,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1897,Z6048,Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨Z141,Z5078,Z141,Z141⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5534 u109 109),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2220,Z6468,Z2220,Z2220⟩,Z3503⟩,⟨⟨(R u76 Z477 76),(R Z5208 u27 27),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1455,(R Z5719 u114 114),Z1455,Z1455⟩,⟨Z2485,Z6981,Z2485,Z2485⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R (R Z5321 u27 27) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5832 u109 109) u117 117),Z1712,Z1712⟩,(R u63 Z2833 63),(R Z4335 u27 27)⟩,⟨⟨Z976,(R Z5424 u27 27),Z976,Z976⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,(R (R Z3118 u116 116) u128 128),Z4921⟩⟩,⟨⟨⟨Z270,(R Z5100 u27 27),Z270,Z270⟩,⟨(R u87 Z1215 87),(R Z5577 u117 117),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u36 Z2250 36),Z6576,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3569⟩,⟨⟨(R Z519 u27 27),Z5236,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 Z1504 62),Z5754,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u52 Z2619 52),Z7267,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R Z5344 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5863 u117 117),Z1791,Z1791⟩,(R (R Z2929 u116 116) u128 128),(R Z4453 u117 117)⟩,⟨⟨(R Z1019 u116 116),(R Z5454 u27 27),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u7 Z1990 7),(R Z6236 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4987 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5478 u27 27),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z6324 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u7 Z341 7),Z5160,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5617 u109 109),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6660,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3675⟩,⟨⟨Z620,(R Z5281 u117 117),Z620,Z620⟩,⟨(R u28 Z1607 28),(R (R Z5790 u109 109) u114 114),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7558,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4071⟩,⟨⟨Z892,(R Z5382 u109 109),Z892,Z892⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5996,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u121 Z2957 121),(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5047 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R (R Z5499 u27 27) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,Z3451⟩,⟨⟨(R u65 Z430 65),(R Z5193 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),(R Z5638 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2423,Z6905,Z2423,Z2423⟩,Z3741⟩,⟨⟨(R Z676 u46 46),(R Z5303 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1677 1),Z5814,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7771,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4263⟩,⟨⟨Z945,(R Z5403 u114 114),Z945,Z945⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,(R u63 (R u57 Z3019 57) 63),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5084 u117 117),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1193,(R Z5545 u114 114),Z1193,Z1193⟩,⟨Z2236,Z6484,Z2236,Z2236⟩,Z3524⟩,⟨⟨(R u76 Z481 76),(R (R Z5214 u27 27) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1469 u61 61),(R Z5725 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7006,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3808⟩,⟨⟨(R u7 Z719 7),(R Z5325 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1726 36),(R (R Z5839 u114 114) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u87 Z2858 87),(R Z4363 u27 27)⟩,⟨⟨Z982,(R Z5428 u27 27),Z982,Z982⟩,⟨Z1963,Z6172,Z1963,Z1963⟩,(R u126 (R u121 Z3157 121) 126),Z4932⟩⟩,⟨⟨⟨Z293,(R Z5111 u117 117),Z293,Z293⟩,⟨Z1223,(R Z5582 u117 117),Z1223,Z1223⟩,⟨(R u36 Z2259 36),Z6588,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3589⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5241 u114 114),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1513 62),Z5759,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2632,Z7338,Z2632,Z2632⟩,Z3873⟩,⟨⟨(R u1 Z830 1),(R Z5348 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5878,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u57 Z2936 57),(R Z4523 u109 109)⟩,⟨⟨Z1023,(R (R Z5458 u27 27) u114 114),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6252,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317,(R (R Z4962 u27 27) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5019,Z35,Z35⟩,⟨(R Z1100 u54 54),(R (R (R Z5484 u27 27) u109 109) u117 117),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2123 121),(R Z6340 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨Z387,(R Z5167 u109 109),Z387,Z387⟩,⟨(R u28 Z1300 28),Z5622,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2388 126),Z6680,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3708⟩,⟨⟨Z631,(R Z5287 u109 109),Z631,Z631⟩,⟨Z1614,(R Z5794 u109 109),Z1614,Z1614⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7615,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4139⟩,⟨⟨Z904,Z5388,Z904,Z904⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,(R u121 Z2961 121),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5054,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5504 u27 27) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2186,Z6432,Z2186,Z2186⟩,Z3458⟩,⟨⟨Z450,Z5199,Z450,Z450⟩,⟨(R u28 Z1407 28),(R Z5643 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6929,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3762⟩,⟨⟨Z687,(R Z5308 u117 117),Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5821 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),Z7799,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4291 u114 114)⟩,⟨⟨Z952,(R Z5408 u117 117),Z952,Z952⟩,⟨(R (R Z1945 u46 46) u54 54),Z6092,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3046 121),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5091 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1200,(R Z5559 u109 109),Z1200,Z1200⟩,⟨Z2240,Z6504,Z2240,Z2240⟩,Z3531⟩,⟨⟨Z485,(R Z5219 u27 27),Z485,Z485⟩,⟨Z1484,(R Z5738 u114 114),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z7087,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827⟩,⟨⟨(R u7 Z725 7),Z5333,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5847 u117 117),Z1756,Z1756⟩,Z2888,(R Z4389 u109 109)⟩,⟨⟨(R u52 Z989 52),(R Z5434 u27 27),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1972,Z6188,Z1972,Z1972⟩,(R u126 Z3198 126),Z4938⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5118,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1245 57),Z5601,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2274,Z6604,Z2274,Z2274⟩,Z3595⟩,⟨⟨(R u76 Z587 76),Z5245,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1519 62),(R Z5768 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2660 u116 116),(R Z7417 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3877⟩,⟨⟨(R u65 Z847 65),Z5366,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5910,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u57 Z2945 57),(R Z4539 u117 117)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5465 u27 27) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u36 Z2042 36),Z6272,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3322,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4975 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1060 87),(R Z5470 u27 27),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6300 u80 80),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3335⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5125,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1270 121),(R Z5609 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2284 76),Z6628,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3620⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5270,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1574 u23 23) u27 27),(R (R Z5775 u114 114) u117 117),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2665,Z7506,Z2665,Z2665⟩,Z3882⟩,⟨⟨Z875,(R Z5374 u109 109),Z875,Z875⟩,⟨(R u36 Z1827 36),Z5960,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2950 121),Z4571⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5034 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5490 u27 27) u117 117),Z1108,Z1108⟩,⟨(R Z2157 u46 46),Z6368,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3424⟩,⟨⟨(R u1 Z405 1),(R Z5178 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5628 u109 109) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,Z3719⟩,⟨⟨Z652,Z5293,Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5802 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7656,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4211⟩,⟨⟨(R Z915 u114 114),(R Z5394 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,Z6036,Z1893,Z1893⟩,(R u62 (R u57 Z2970 57) 62),Z4663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5073 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5517 u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2210,Z6457,Z2210,Z2210⟩,Z3498⟩,⟨⟨(R u76 Z470 76),(R Z5204 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,Z5715,Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z6975,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R Z703 u94 94),(R Z5318 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z7831,Z2826,Z2826⟩,(R Z4313 u27 27)⟩,⟨⟨Z973,(R Z5418 u27 27),Z973,Z973⟩,⟨Z1951,Z6120,Z1951,Z1951⟩,(R u121 Z3060 121),Z4914⟩⟩,⟨⟨⟨Z267,(R Z5097 u27 27),Z267,Z267⟩,⟨(R u87 Z1209 87),(R (R Z5573 u114 114) u117 117),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,Z3548⟩,⟨⟨(R Z515 u12 12),Z5230,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1497 u94 94),(R Z5748 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u52 Z2564 52),Z7112,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3837⟩,⟨⟨Z782,Z5341,Z782,Z782⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5857 u114 114) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2925 u116 116) u128 128),Z4443⟩,⟨⟨Z1008,(R (R Z5439 u27 27) u117 117),Z1008,Z1008⟩,⟨(R u7 Z1984 7),Z6216,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z3229 63),(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4983 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5475 u27 27) u114 114),Z1079,Z1079⟩,⟨Z2083,(R Z6314 u80 80),Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u7 Z338 7),Z5155,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5613 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6644,Z2313,Z2313⟩,Z3668⟩,⟨⟨Z609,(R Z5277 u109 109),Z609,Z609⟩,⟨(R u87 Z1590 87),(R Z5784 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u52 Z2670 52),Z7536,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3886⟩,⟨⟨Z884,(R Z5378 u117 117),Z884,Z884⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5980,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u121 Z2954 121),Z4595⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5043 u114 114) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R (R Z5495 u27 27) u114 114) u117 117),Z1118,Z1118⟩,⟨Z2164,Z6400,Z2164,Z2164⟩,Z3443⟩,⟨⟨(R u65 Z422 65),Z5185,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),(R Z5634 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2413 63),Z6856,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3737⟩,⟨⟨Z658,(R (R Z5299 u114 114) u117 117),Z658,Z658⟩,⟨Z1659,(R Z5807 u117 117),Z1659,Z1659⟩,⟨Z2731,Z7731,Z2731,Z2731⟩,Z4243⟩,⟨⟨(R Z940 u23 23),(R Z5399 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6052,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5080 u109 109),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5537,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2222,Z6472,Z2222,Z2222⟩,Z3505⟩,⟨⟨(R u76 Z478 76),(R Z5209 u27 27),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1459,Z5720,Z1459,Z1459⟩,⟨Z2491,Z6986,Z2491,Z2491⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5322 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1714 36),(R (R Z5833 u109 109) u117 117),(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u63 Z2836 63),(R (R Z4339 u27 27) u109 109)⟩,⟨⟨(R u52 Z977 52),(R (R Z5425 u27 27) u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1959,Z6148,Z1959,Z1959⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z4923⟩⟩,⟨⟨⟨Z290,(R Z5107 u109 109),Z290,Z290⟩,⟨(R u87 Z1217 87),Z5578,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u36 Z2253 36),Z6577,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3570⟩,⟨⟨(R u76 Z522 76),Z5238,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1507 62),(R Z5755 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u52 Z2620 52),(R Z7295 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),Z5345,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z5864 u117 117),Z1805,Z1805⟩,(R (R Z2930 u116 116) u128 128),(R Z4455 u117 117)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5455 u27 27),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6240,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4952 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4989,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5479 u27 27),Z1093,Z1093⟩,⟨(R u121 Z2112 121),(R Z6328 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z5161 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1290 28),Z5618,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6661,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3677⟩,⟨⟨Z621,Z5283,Z621,Z621⟩,⟨Z1609,(R Z5791 u109 109),Z1609,Z1609⟩,⟨(R u52 Z2675 52),Z7561,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z4103⟩,⟨⟨Z895,Z5383,Z895,Z895⟩,⟨(R u36 Z1836 36),Z6000,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2958 121),(R (R Z4627 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5500 u27 27),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z6420,Z2180,Z2180⟩,Z3452⟩,⟨⟨(R u65 Z431 65),Z5195,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),(R (R Z5639 u114 114) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6920,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3754⟩,⟨⟨(R Z677 u46 46),Z5304,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1678 1),(R (R Z5817 u109 109) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4271⟩,⟨⟨Z947,(R (R Z5404 u114 114) u117 117),Z947,Z947⟩,⟨Z1928,Z6076,Z1928,Z1928⟩,(R u63 (R u57 Z3029 57) 63),Z4699⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5086,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R Z5547 u117 117),Z1195,Z1195⟩,⟨Z2237,Z6492,Z2237,Z2237⟩,Z3527⟩,⟨⟨(R u76 Z482 76),(R Z5215 u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1470 u61 61),(R Z5730 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7010,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3809⟩,⟨⟨(R u7 Z720 7),Z5327,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1727 36),(R Z5840 u114 114),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4369⟩,⟨⟨(R u52 Z983 52),(R Z5429 u27 27),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1965,(R Z6176 u80 80),Z1965,Z1965⟩,(R u62 Z3190 62),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5113,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1226,Z5584,Z1226,Z1226⟩,⟨Z2269,Z6589,Z2269,Z2269⟩,Z3591⟩,⟨⟨(R u76 Z574 76),Z5242,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1515 62),(R (R Z5762 u109 109) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2655,Z7340,Z2655,Z2655⟩,Z3874⟩,⟨⟨(R u65 Z840 65),Z5349,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5894 u80 80),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u57 Z2939 57),Z4527⟩,⟨⟨Z1032,(R (R Z5460 u27 27) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6260,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318,(R Z4964 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5025 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1101 u54 54),(R (R Z5485 u27 27) u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2125 121),(R Z6348 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R (R Z5168 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),Z5623,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2390 126),Z6688,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3710⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z5288 u109 109) u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1618 28),(R Z5796 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u52 Z2679 52),Z7622,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R Z4167 u114 114)⟩,⟨⟨Z907,(R Z5390 u109 109),Z907,Z907⟩,⟨Z1873,Z6016,Z1873,Z1873⟩,(R u121 Z2962 121),(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5057,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5506 u27 27),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2187,Z6436,Z2187,Z2187⟩,Z3469⟩,⟨⟨Z459,(R Z5200 u109 109),Z459,Z459⟩,⟨(R u28 Z1409 28),Z5645,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2454,Z6931,Z2454,Z2454⟩,Z3763⟩,⟨⟨Z696,Z5310,Z696,Z696⟩,⟨(R u65 Z1695 65),(R (R Z5823 u109 109) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z7808,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4295⟩,⟨⟨Z958,Z5409,Z958,Z958⟩,⟨(R Z1946 u46 46),Z6100,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z3047 121),Z4905⟩⟩,⟨⟨⟨Z247,(R Z5092 u27 27),Z247,Z247⟩,⟨Z1202,(R Z5561 u109 109),Z1202,Z1202⟩,⟨Z2241,Z6508,Z2241,Z2241⟩,Z3533⟩,⟨⟨Z486,(R Z5220 u27 27),Z486,Z486⟩,⟨Z1485,(R Z5740 u114 114),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z7088,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829⟩,⟨⟨Z762,(R Z5334 u114 114),Z762,Z762⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5848 u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u52 Z2897 52),(R Z4405 u117 117)⟩,⟨⟨(R u52 (R u28 Z990 28) 52),(R (R Z5435 u27 27) u109 109),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1974,Z6192,Z1974,Z1974⟩,(R u126 Z3204 126),Z4939⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5119 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1253 57),(R Z5602 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2275 76),Z6608,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3596⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5262 u114 114),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u62 Z1520 62),(R Z5770 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2661 u116 116),(R Z7453 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3878⟩,⟨⟨(R u65 Z849 65),(R Z5367 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1822 36),Z5918,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2946 57),Z4543⟩,⟨⟨(R Z1047 u23 23),(R Z5466 u27 27),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2044,Z6276,Z2044,Z2044⟩,Z3323,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4976,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5471 u27 27),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6304 u80 80),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3341⟩,⟨⟨(R u7 Z335 7),Z5146,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5610,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2287 76),Z6632,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3645⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5271 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1580,(R Z5776 u114 114),Z1580,Z1580⟩,⟨(R u52 Z2667 52),Z7509,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3883⟩,⟨⟨Z877,Z5375,Z877,Z877⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5964,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u121 Z2951 121),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5038 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R Z5491 u27 27),Z1109,Z1109⟩,⟨(R Z2159 u46 46),Z6376,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3425⟩,⟨⟨(R u65 Z415 65),(R Z5180 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R Z5629 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2402,Z6812,Z2402,Z2402⟩,Z3722⟩,⟨⟨Z653,(R Z5294 u117 117),Z653,Z653⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5803 u114 114) u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2684 52),Z7677,(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z4231 u114 114)⟩,⟨⟨(R Z916 u114 114),(R Z5395 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1894,Z6040,Z1894,Z1894⟩,(R u62 (R u57 Z2971 57) 62),Z4665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5518,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,Z3500⟩,⟨⟨Z472,Z5205,Z472,Z472⟩,⟨Z1450,(R Z5717 u109 109),Z1450,Z1450⟩,⟨(R (R Z2480 u46 46) u64 64),Z6976,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5319 u27 27) u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5829 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2827 63),(R Z4315 u27 27)⟩,⟨⟨(R u52 Z974 52),(R Z5420 u27 27),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1952,Z6124,Z1952,Z1952⟩,Z3071,(R Z4917 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5098 u27 27) u117 117),Z268,Z268⟩,⟨(R u87 Z1212 87),(R Z5574 u114 114),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u36 Z2247 36),Z6532,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3566⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5231 u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1498 u94 94),Z5750,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2585 u54 54),Z7142,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3839⟩,⟨⟨(R Z783 u12 12),Z5342,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,(R (R Z5858 u114 114) u117 117),Z1765,Z1765⟩,(R (R Z2926 u116 116) u128 128),(R Z4447 u114 114)⟩,⟨⟨(R Z1017 u92 92),(R Z5440 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z3230 63),(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4984,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1081,(R Z5476 u27 27),Z1081,Z1081⟩,⟨(R u57 Z2086 57),(R Z6316 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5157 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5614,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6652,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3671⟩,⟨⟨Z615,Z5278,Z615,Z615⟩,⟨(R (R Z1602 u79 79) u127 127),Z5786,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u52 Z2671 52),Z7549,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4059⟩,⟨⟨Z885,Z5379,Z885,Z885⟩,⟨(R u36 Z1833 36),Z5984,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z2955 121),(R Z4599 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5044 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5496 u27 27) u114 114),Z1121,Z1121⟩,⟨Z2169,Z6404,Z2169,Z2169⟩,Z3445⟩,⟨⟨(R u65 Z424 65),(R Z5188 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z5635,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2415 63),Z6859,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3738⟩,⟨⟨Z663,(R Z5300 u114 114),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z7769,Z2735,Z2735⟩,(R Z4255 u27 27)⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5400,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6056,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5081,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1177 87),(R Z5538 u117 117),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2224,Z6476,Z2224,Z2224⟩,Z3519⟩,⟨⟨(R u76 Z479 76),(R Z5211 u27 27),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R Z5721 u117 117),Z1461,Z1461⟩,⟨(R Z2501 u128 128),Z7001,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3805⟩,⟨⟨(R u7 Z714 7),(R (R Z5323 u27 27) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1723 36),(R Z5835 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z2839 63),(R Z4343 u27 27)⟩,⟨⟨(R u28 Z978 28),(R Z5426 u27 27),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1960,Z6152,Z1960,Z1960⟩,(R (R Z3120 u92 92) u128 128),Z4924⟩⟩,⟨⟨⟨Z291,Z5108,Z291,Z291⟩,⟨Z1219,Z5579,Z1219,Z1219⟩,⟨Z2254,Z6580,Z2254,Z2254⟩,Z3581⟩,⟨⟨(R u76 Z529 76),(R Z5239 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1509 62),(R Z5757 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u52 Z2623 52),Z7334,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5346 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5866,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u57 Z2933 57),Z4457⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R (R Z5456 u27 27) u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),Z6244,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4955 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R (R Z5481 u27 27) u109 109),Z1097,Z1097⟩,⟨(R u121 Z2117 121),(R Z6332 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u7 Z343 7),Z5163,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1291 28),(R Z5619 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2321 u61 61),Z6664,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3689⟩,⟨⟨Z623,(R Z5285 u109 109),Z623,Z623⟩,⟨(R u28 Z1611 28),(R (R Z5792 u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7582,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z4123⟩,⟨⟨Z901,(R Z5384 u114 114),Z901,Z901⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6004,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u121 Z2959 121),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5049,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5501 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,Z3455⟩,⟨⟨Z436,Z5197,Z436,Z436⟩,⟨Z1393,(R Z5640 u114 114),Z1393,Z1393⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6923,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R Z678 u46 46),Z5305,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7791,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4275⟩,⟨⟨(R u87 Z948 87),(R Z5405 u114 114),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,(R u63 (R u57 Z3030 57) 63),Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5088 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,Z5549,Z1197,Z1197⟩,⟨Z2238,Z6498,Z2238,Z2238⟩,Z3528⟩,⟨⟨Z483,(R (R Z5216 u27 27) u114 114),Z483,Z483⟩,⟨(R Z1471 u61 61),(R Z5734 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2507,Z7024,Z2507,Z2507⟩,Z3821⟩,⟨⟨(R u7 Z722 7),Z5330,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5841 u114 114),Z1729,Z1729⟩,Z2878,Z4377⟩,⟨⟨(R u28 Z987 28),(R Z5432 u27 27),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1966,Z6180,Z1966,Z1966⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z4935⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5116,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1235,Z5599,Z1235,Z1235⟩,⟨Z2271,Z6592,Z2271,Z2271⟩,Z3593⟩,⟨⟨(R u76 Z576 76),(R Z5243 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1516 62),(R (R Z5764 u109 109) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2658,Z7342,Z2658,Z2658⟩,Z3875⟩,⟨⟨(R u65 Z843 65),Z5350,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),Z5898,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2940 57),(R Z4531 u114 114)⟩,⟨⟨Z1041,(R Z5462 u27 27),Z1041,Z1041⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,Z3319,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5027,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1102 u54 54),(R (R Z5486 u27 27) u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2131 u109 109),Z6352,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3412⟩,⟨⟨(R u1 Z392 1),(R Z5170 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5625 u109 109),Z1305,Z1305⟩,⟨(R u126 Z2391 126),Z6700,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3712⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5289 u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1623 28),(R Z5798 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7624,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,(R Z4173 u117 117)⟩,⟨⟨(R Z912 u114 114),(R (R Z5391 u109 109) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,(R u121 Z2963 121),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5060,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5510,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,Z3471⟩,⟨⟨(R Z461 u12 12),Z5201,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1412 28),(R Z5647 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2463,(R Z6940 u80 80),Z2463,Z2463⟩,Z3775⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5314 u27 27),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),Z7809,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u87 Z961 87),Z5410,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6104,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3048 121),Z4908⟩⟩,⟨⟨⟨Z259,(R Z5093 u27 27),Z259,Z259⟩,⟨(R Z1203 u23 23),(R (R Z5562 u109 109) u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,Z3534⟩,⟨⟨Z491,Z5222,Z491,Z491⟩,⟨Z1487,(R Z5741 u114 114),Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z7092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨Z774,(R Z5336 u117 117),Z774,Z774⟩,⟨(R Z1760 u100 100),Z5850,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2902 u54 54) u64 64),Z4431⟩,⟨⟨Z997,(R Z5436 u27 27),Z997,Z997⟩,⟨Z1975,Z6200,Z1975,Z1975⟩,(R u126 Z3207 126),Z4942⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5120,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1254 57),(R Z5604 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2278 76),Z6612,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3610⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5263,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1553,Z5771,Z1553,Z1553⟩,⟨(R Z2662 u116 116),(R Z7463 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3879⟩,⟨⟨Z859,Z5368,Z859,Z859⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5942,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u57 Z2947 57),Z4555⟩,⟨⟨(R Z1049 u23 23),(R (R Z5467 u27 27) u114 114),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u36 Z2047 36),Z6284,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3325,(R Z4971 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28209 ok28209)
