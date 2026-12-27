import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s22331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769021128732) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 1103489669972656136) (lf 11611234467) (lf 11611234467)) (node (lf 66526426882121) (lf 909809595080851478) (lf 66526426882121) (lf 66526426882121)) (lf 3522861)) (node (node (lf 1155211) (lf 119852807929896) (lf 1155211) (lf 1155211)) (node (lf 12416508055) (lf 1103500668712976446) (lf 12416508055) (lf 12416508055)) (node (lf 13134568226422340206660) (lf 7969903258232626429990) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457387)) (node (node (lf 5704491029) (lf 116561118134336) (lf 5704491029) (lf 5704491029)) (node (lf 55530505150531) (lf 7305676339897124077576) (lf 55530505150531) (lf 55530505150531)) (lf 13503584176538449985582) (lf 13422878792)) (node (node (lf 6375596055) (lf 14227783764) (lf 6375596055) (lf 6375596055)) (node (lf 12249124504285601153092) (lf 792710507210866700) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2089087) (lf 12885426200))) (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 1103486372243030036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357961290) (lf 7305676353091263610912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522881)) (node (node (lf 647185) (lf 139646433312808) (lf 647185) (lf 647185)) (node (lf 104466222497946) (lf 5460866824533992112136) (lf 104466222497946) (lf 104466222497946)) (node (lf 108203214782563847118798918) (lf 8781623050071129653290) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075)) (node (node (lf 48930482233367) (lf 109958276939848) (lf 48930482233367) (lf 48930482233367)) (node (lf 954873085387358340) (lf 891787499989942280) (lf 954873085387358340) (lf 954873085387358340)) (lf 1007699) (lf 116557561544788)) (node (node (lf 2885984291) (lf 9371981933915436531796) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 7231817312605183361044) (lf 16040714443) (lf 16040714443)) (lf 3318163) (lf 1026937269984591896))) (node (node (node (lf 11074084997) (lf 954857684640038952) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 1103473179177041956) (lf 7449600047) (lf 7449600047)) (node (lf 6241869901) (lf 6494001601647080685604) (lf 6241869901) (lf 6241869901)) (lf 3457357)) (node (node (lf 1140957193) (lf 1116987273641558060) (lf 1140957193) (lf 1140957193)) (node (lf 12953575599) (lf 7231799291609604079624) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498665) (lf 972885284000301124) (lf 57731273498665) (lf 57731273498665)) (lf 109960223064088)) (node (node (lf 981870491076804746) (lf 8486529204579442917448) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1646665) (lf 828743704692031500) (lf 1646665) (lf 1646665)) (lf 8523817079) (lf 15301640203)) (node (node (lf 125905692565637) (lf 139646433312854) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 8781370836397368541204) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 17046683672))) (node (node (node (lf 1122313) (lf 109958276907048) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 1103489672254357546) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 139652943790286) (lf 891802893152731172) (lf 139652943790286) (lf 139652943790286)) (lf 3318163)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 869299194305118384) (lf 6493992579054663139336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 109412288167125515646877738) (lf 999906876395864132) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1105960)) (node (node (lf 103914654638221) (lf 14630469708) (lf 103914654638221) (lf 103914654638221)) (node (lf 119310502125705) (lf 7453178237092054122508) (lf 119310502125705) (lf 119310502125705)) (lf 206716307046488) (lf 85767007469592)) (node (node (lf 26940786663461) (lf 16643981418) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 8781397859094644441110) (lf 119311307415701) (lf 119311307415701)) (lf 3244321) (lf 94568469331996)))) (node (node (node (node (lf 155659) (lf 8412670146501176623132) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1103469879031496716) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972287513) (lf 1071939182069088278) (lf 48933972287513) (lf 48933972287513)) (lf 3309873)) (node (node (lf 1155085) (lf 136347495612456) (lf 1155085) (lf 1155085)) (node (lf 16577454231) (lf 1103500669115629636) (lf 16577454231) (lf 16577454231)) (node (lf 13134568226422339960868) (lf 1071947978162110502) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3285391)) (node (node (lf 116558702747794) (lf 119859653066816) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042054213) (lf 7305703361494888349704) (lf 55531042054213) (lf 55531042054213)) (lf 16040911023) (lf 622603)) (node (node (lf 35736342732825) (lf 8412697198885266473044) (lf 35736342732825) (lf 35736342732825)) (node (lf 5302214727) (lf 7969885229540465754124) (lf 5302214727) (lf 5302214727)) (lf 14093884496544902398014) (lf 954873077803057176))) (node (node (node (lf 1597579) (lf 139648446742556) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 1103478675795738646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610379350171) (lf 101165808025632) (lf 122610379350171) (lf 122610379350171)) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 9150449846254446313516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1548461) (lf 6493884492663606050824) (lf 1548461) (lf 1548461)) (node (lf 127008828350631) (lf 101166881767472) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 48929945329673) (lf 8486457146985404858440) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687899719) (lf 909801898499457032) (lf 56630687899719) (lf 56630687899719)) (lf 679987) (lf 704523)) (node (node (lf 15235063971) (lf 1035947767908483158) (lf 15235063971) (lf 15235063971)) (node (lf 1695945) (lf 693635713455046676) (lf 1695945) (lf 1695945)) (lf 3211529) (lf 1144030862041055256))) (node (node (node (lf 13221601413) (lf 1026915279751708712) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 1103490771363348516) (lf 16040468655) (lf 16040468655)) (node (lf 6241755165) (lf 7969759141945038684196) (lf 6241755165) (lf 6241755165)) (lf 3391829)) (node (node (lf 3288473609) (lf 8486457131592242069548) (lf 3288473609) (lf 3288473609)) (node (lf 2089151) (lf 675614717875765256) (lf 2089151) (lf 2089151)) (node (lf 66527500738633) (lf 972888582535184458) (lf 66527500738633) (lf 66527500738633)) (lf 196619)) (node (node (lf 15944730714125) (lf 9150620998433449492552) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745223) (lf 7453151215494289850380) (lf 57730333745223) (lf 57730333745223)) (lf 8523800663) (lf 868363)) (node (node (lf 125355399856260) (lf 136354072559706) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133264076821) (lf 8781541973183208931348) (lf 51133264076821) (lf 51133264076821)) (lf 3293463) (lf 1144040757645852696))) (node (node (node (lf 79791760605864921497911300) (lf 622632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686289) (lf 1103489672657010736) (lf 11879686289) (lf 11879686289)) (node (lf 6913040483) (lf 8781623046772594769956) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 10134659219) (lf 9150611975841031946284) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 738665112659066888) (lf 5033746499) (lf 5033746499)) (node (lf 7315742797) (lf 909835983359918150) (lf 7315742797) (lf 7315742797)) (lf 126452897726504)) (node (node (lf 8117414157133615939732) (lf 15301640268) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564270217) (lf 7231844329804901122060) (lf 14564270217) (lf 14564270217)) (lf 1007723) (lf 85769020735512)) (node (node (lf 57727649128487) (lf 1144039658134257764) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002017000365523092) (lf 7305703369191469744150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943) (lf 9150359765465805717532)))) (node (node (node (node (lf 548899) (lf 9371900838335818137628) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 1103490769752735756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354006204616) (lf 7305631313796454940698) (lf 136354006204616) (lf 136354006204616)) (lf 3473717)) (node (node (lf 95117487743109) (lf 15301640232) (lf 95117487743109) (lf 95117487743109)) (node (lf 135252682408086) (lf 1103500669249847366) (lf 135252682408086) (lf 135252682408086)) (node (lf 1099004218327990436) (lf 882798992432857130) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 10256524826167014998022) (lf 126456722931776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111478853827) (lf 909828288926007304) (lf 117111478853827) (lf 117111478853827)) (lf 1958065) (lf 136348770959436)) (node (node (lf 10625612834976808763408) (lf 125358553464916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7449731143) (lf 8781623033578455236620) (lf 7449731143) (lf 7449731143)) (lf 140204243271870) (lf 116553870311448))) (node (node (node (lf 7158066364012550996100) (lf 9371972895929856196636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 1103478676466827296) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 7453376406470775062560) (lf 120410684874907) (lf 120410684874907)) (lf 3342663)) (node (node (lf 1695889) (lf 900814490588217388) (lf 1695889) (lf 1695889)) (node (lf 12684992669) (lf 5903624711100845686792) (lf 12684992669) (lf 12684992669)) (node (lf 135805189808295) (lf 8781541988576371720240) (lf 135805189808295) (lf 135805189808295)) (lf 3539325)) (node (node (lf 10404098780955983101962) (lf 1026930672914841672) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217821735768226848774) (lf 1071931485487693832) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007251) (lf 136348770959446)) (node (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 6272613642368306118676) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 136347495612440))) (node (node (node (lf 73735) (lf 12885426216) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 1103512761596231716) (lf 12819226791) (lf 12819226791)) (node (lf 121510666338460) (lf 7969786163542802956324) (lf 121510666338460) (lf 121510666338460)) (lf 3539285)) (node (node (lf 11879456909) (lf 11543429164) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 6493974564656153624584) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282128667113555558440) (lf 118759604682840) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 954848892238331932)) (node (node (lf 10478164982626875817996) (lf 1035944469373550668) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259970569) (lf 8781316788803793485836) (lf 57729259970569) (lf 57729259970569)) (lf 2040055) (lf 16644137080)) (node (node (lf 56627600613411) (lf 1144034160576118874) (lf 56627600613411) (lf 56627600613411)) (node (lf 12544200349672429731860) (lf 7969714098252183502870) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3195163) (lf 10469310492))) (node (node (node (lf 900799099506311300) (lf 139646433067048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 417811) (lf 1103503966308384816) (lf 417811) (lf 417811)) (node (lf 15369789635) (lf 7305703377987562766374) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 14161207443) (lf 1144008871808679980) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 828753600028393480) (lf 15235326147) (lf 15235326147)) (node (lf 7315497005) (lf 8781650087062056714310) (lf 7315497005) (lf 7315497005)) (lf 11543085067)) (node (node (lf 2214846491) (lf 1035953265466703948) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 6493992581253686394892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 208915397443676) (lf 5771690008)) (node (node (lf 57727112224777) (lf 1103463281693196296) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106488855) (lf 972878684648833046) (lf 48934106488855) (lf 48934106488855)) (lf 3408169) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 1144000075715493916) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1103472078591655956) (lf 97318390292621) (lf 97318390292621)) (node (lf 16644776136) (lf 972878684917268506) (lf 16644776136) (lf 16644776136)) (lf 3309887)) (node (node (lf 774698310208405636) (lf 17046683688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16644571321) (lf 1103503968992739416) (lf 16644571321) (lf 16644571321)) (node (lf 61029942616135) (lf 8781541985277836836906) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 18143619768341) (lf 109956934762568) (lf 18143619768341) (lf 18143619768341)) (node (lf 117111478853765) (lf 7453367386077380771848) (lf 117111478853765) (lf 117111478853765)) (lf 974947) (lf 14227767307)) (node (node (lf 105563922071696) (lf 139652204838996) (lf 105563922071696) (lf 105563922071696)) (node (lf 1827023) (lf 8191029990041315360788) (lf 1827023) (lf 1827023)) (lf 3195139) (lf 126450682920984))) (node (node (node (lf 2483101701) (lf 9372062967922403770396) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 1103489671583268896) (lf 4228243499) (lf 4228243499)) (node (lf 990912328639266970) (lf 909815092638990368) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244363)) (node (node (lf 1695879) (lf 11543347244) (lf 1695879) (lf 1695879)) (node (lf 11732696719620923834398) (lf 8191020976244990836744) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1108012517094375590) (lf 972874283515314224) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441023)) (node (node (lf 10537361555) (lf 126457259802696) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 6051198665889813790732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135256306630866) (lf 14630871130)) (node (node (lf 6778331173) (lf 125351439925334) (lf 6778331173) (lf 6778331173)) (node (lf 6107619411) (lf 7453205263087864905748) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 15301640216))) (node (node (node (lf 1122439) (lf 954873077803057192) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 1103500667102363686) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 101166076461092) (lf 69825364418591) (lf 69825364418591)) (lf 3391835)) (node (node (lf 1187977) (lf 981879283881033772) (lf 1187977) (lf 1187977)) (node (lf 106115691389105) (lf 7969714090555602108424) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930564976683) (lf 7453376426261984362564) (lf 59930564976683) (lf 59930564976683)) (lf 1026906486276390940)) (node (node (lf 103914386186389) (lf 704588) (lf 103914386186389) (lf 103914386186389)) (node (lf 119310502125765) (lf 6051225687487578062860) (lf 119310502125765) (lf 119310502125765)) (lf 2039929) (lf 125351439925259)) (node (node (lf 10847144907794593103878) (lf 139653278580836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530437) (lf 7453223278585886048278) (lf 119311307530437) (lf 119311307530437)) (lf 3375389) (lf 7379472334386467536924))) (node (node (node (lf 106507) (lf 1035944469373550632) (lf 106507) (lf 106507)) (node (lf 20669825044) (lf 134704671424600) (lf 20669825044) (lf 20669825044)) (node (lf 1035953273856082082) (lf 101166210678822) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342697)) (node (node (lf 1946329107) (lf 954868679756578880) (lf 1946329107) (lf 1946329107)) (node (lf 14161633475) (lf 747672311913824264) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 1071975465952804952) (lf 1957999) (lf 1957999)) (lf 94567328989228)) (node (node (lf 2080595991) (lf 126450951569484) (lf 2080595991) (lf 2080595991)) (node (lf 119860593516682) (lf 7969759128750899150860) (lf 119860593516682) (lf 119860593516682)) (lf 1941725) (lf 11543085080)) (node (node (lf 10994466657705893576714) (lf 1103475376321282056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3260715) (lf 8412616103305648078876))))) (node (node (node (node (node (lf 155653) (lf 1116978477548535836) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 1103500665089097736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106505241) (lf 8781559988681230073878) (lf 48934106505241) (lf 48934106505241)) (lf 3178801)) (node (node (lf 1269899) (lf 704552) (lf 1269899) (lf 1269899)) (node (lf 16577405095) (lf 1103503967247908926) (lf 16577405095) (lf 16577405095)) (node (lf 13134568226422340206628) (lf 8191327237512327004198) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539307)) (node (node (lf 117108525670547) (lf 9150539929242110165056) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042021443) (lf 765686710423339016) (lf 55531042021443) (lf 55531042021443)) (lf 13503584176538181550126) (lf 116557561364556)) (node (node (lf 6375858207) (lf 1026937269984608340) (lf 6375858207) (lf 6375858207)) (node (lf 12249124504285601153036) (lf 891813890684928012) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 69826438225983) (lf 1026926274868150296))) (node (node (node (lf 1597575) (lf 126454307012636) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 1103500665894404116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357961242) (lf 7305703374689027883040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 253963) (lf 864785691555921964) (lf 253963) (lf 253963)) (node (lf 12617859226) (lf 5534653800828964536328) (lf 12617859226) (lf 12617859226)) (node (lf 108203214782563847118798886) (lf 891813893100847152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 48929945346057) (lf 1117002666804346952) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026930679425286276) (lf 8781541966586139164680) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1007667) (lf 119855827861590)) (node (node (lf 2886000675) (lf 1144030862041235540) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 7305604288900155785236) (lf 14966972615) (lf 14966972615)) (lf 3514795) (lf 1035944469373550616))) (node (node (node (lf 13221568645) (lf 94563771711528) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 1103478676735262756) (lf 11879702699) (lf 11879702699)) (node (lf 6241869853) (lf 828753601907441700) (lf 6241869853) (lf 6241869853)) (lf 3490125)) (node (node (lf 2214731789) (lf 1144008871808434220) (lf 2214731789) (lf 2214731789)) (node (lf 17114341567) (lf 7453160220494521352200) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755017) (lf 909835988728627270) (lf 66527500755017) (lf 66527500755017)) (lf 116557561364504)) (node (node (lf 1286173) (lf 1026930673317609544) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 7010429357724455305228) (lf 48933166964805) (lf 48933166964805)) (lf 8121147495) (lf 15436144742)) (node (node (lf 94569074278532) (lf 125358956118106) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 972878684514615316) (lf 14698569875) (lf 14698569875)) (lf 3162391) (lf 1035953265466703896))) (node (node (node (lf 40134926082057) (lf 1144024264971190312) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 1103490771766001706) (lf 11879702701) (lf 11879702701)) (node (lf 17047478478) (lf 8781541981979301953572) (lf 17047478478) (lf 17047478478)) (lf 3514795)) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 869299194305118368) (lf 828752500516749320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 109412288176132714901618730) (lf 1071964470836527172) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 327691)) (node (node (lf 121506840682637) (lf 1026940568519524428) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270277) (lf 693631315408535564) (lf 14564270277) (lf 14564270277)) (lf 136905708437720) (lf 10469212184)) (node (node (lf 22542605918217) (lf 17046683754) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406084) (lf 7305676347593705472022) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089) (lf 8412490002516081475612)))) (node (node (node (node (lf 286731) (lf 8486457122796149047324) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 738667312957390860) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 6051252716781923729434) (lf 66526426865689) (lf 66526426865689)) (lf 3375413)) (node (node (lf 42333143932933) (lf 14630469672) (lf 42333143932933) (lf 42333143932933)) (node (lf 16577257623) (lf 1103503967650562116) (lf 16577257623) (lf 16577257623)) (node (lf 125909316706469) (lf 7969786166841337839658) (lf 125909316706469) (lf 125909316706469)) (lf 3342703)) (node (node (lf 116558232961156) (lf 8412697187890150195264) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042086981) (lf 8191147077034557440008) (lf 55531042086981) (lf 55531042086981)) (lf 17114718415) (lf 1138764)) (node (node (lf 35736342732817) (lf 8486484175180238897236) (lf 35736342732817) (lf 35736342732817)) (node (lf 6375989323) (lf 8781541968785162420236) (lf 6375989323) (lf 6375989323)) (lf 140204310257855) (lf 13422362648))) (node (node (node (lf 1335443) (lf 8486529180390187106332) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 134702523662358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510733373595) (lf 7305766425083811184672) (lf 121510733373595) (lf 121510733373595)) (lf 3227975)) (node (node (lf 1187979) (lf 900814488574951468) (lf 1187979) (lf 1187979)) (node (lf 1548445) (lf 7305541231908302716936) (lf 1548445) (lf 1548445)) (node (lf 135805726941383) (lf 7453376415266868084784) (lf 135805726941383) (lf 135805726941383)) (lf 3441021)) (node (node (lf 48930482233353) (lf 9150539933640156676168) (lf 48930482233353) (lf 48930482233353)) (node (lf 98530627489893313900199942) (lf 8191327221019652587528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13651140118577370775602) (lf 1138774)) (node (node (lf 11476983971) (lf 119853881704534) (lf 11476983971) (lf 11476983971)) (node (lf 1646737) (lf 8781343814799604269076) (lf 1646737) (lf 1646737)) (lf 3227913) (lf 704536))) (node (node (node (lf 11074183301) (lf 1116987273641295912) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 1103492970386636836) (lf 11745452199) (lf 11745452199)) (node (lf 14832853205) (lf 765702103586127908) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 3288604689) (lf 954857686116761644) (lf 3288604689) (lf 3288604689)) (node (lf 17114325167) (lf 5903651732698609958920) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 111063023288394) (lf 66527500738601) (lf 66527500738601)) (lf 125353654517784)) (node (node (lf 18143888187405) (lf 1144024264971468872) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 7969660049559096819724) (lf 48933166964745) (lf 48933166964745)) (lf 7986798679) (lf 1138794)) (node (node (lf 1026915284114751620) (lf 139652607492186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 7969903248337021779988) (lf 48933972254741) (lf 48933972254741)) (lf 3326231) (lf 774704900767809564))) (node (node (node (lf 79791760605869320014209030) (lf 125351037075496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12953460881) (lf 1103490772168654896) (lf 12953460881) (lf 12953460881)) (node (lf 7181475939) (lf 1071946878650482724) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 10403094675) (lf 9371972904725949218860) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 8781388844198808289288) (lf 13356277955) (lf 13356277955)) (node (lf 7315742765) (lf 8781560015069509140550) (lf 7315742765) (lf 7315742765)) (lf 126453166161960)) (node (node (lf 8117414157133615939724) (lf 868428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972888033719779464) (lf 7305631306099873546252) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007707) (lf 1144000075715018776)) (node (node (lf 57727112241161) (lf 1144040757645885542) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834291348) (lf 7453277321781414592534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260711) (lf 9371720694350722990108)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469687324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1103464382010146836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564360392) (lf 7453205266386399789082) (lf 14564360392) (lf 14564360392)) (lf 3506485)) (node (node (lf 95118293082253) (lf 15435874344) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252279607446) (lf 134703462809670) (lf 135252279607446) (lf 135252279607446)) (node (lf 9003074083391570215076) (lf 7453376411968333201450) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 12885770304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907571876035) (lf 972878683709308936) (lf 125907571876035) (lf 125907571876035)) (lf 1941681) (lf 139646433067019)) (node (node (lf 106113677893777) (lf 126458065109076) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449862223) (lf 6124994653782087483412) (lf 7449862223) (lf 7449862223)) (lf 140204243140798) (lf 5771984920))) (node (node (node (lf 1089541) (lf 1035913683316555804) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 134702523744288) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867210) (lf 891800694129475616) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424585)) (node (node (lf 1433739) (lf 954857684640301100) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 828743704423596040) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 7969903263730184568880) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359103)) (node (node (lf 85232590831888008332066826) (lf 109958277021768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 5534689831825006821388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 139646433148935)) (node (node (lf 6778298403) (lf 868438) (lf 6778298403) (lf 6778298403)) (node (lf 6107603027) (lf 828750302298767380) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 139646433148952))) (node (node (node (lf 188423) (lf 1026926274868150312) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 1103478676869480486) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 792723701350400036) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 1187981) (lf 94565114232876) (lf 1187981) (lf 1187981)) (node (lf 175926223028272) (lf 828750301493461000) (lf 175926223028272) (lf 175926223028272)) (node (lf 108807751456828358694338600) (lf 7453376422963449479230) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 85771235803164)) (node (node (lf 10478164980977407000588) (lf 116555346772044) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745161) (lf 7305586270103599759372) (lf 57730333745161) (lf 57730333745161)) (lf 17114783975) (lf 17046757502)) (node (node (lf 10846892702916925472774) (lf 126459138850916) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12544200348022960848916) (lf 8191075027137100775446) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3244315) (lf 1026906483658653724))) (node (node (node (lf 109960357789828) (lf 116554004594728) (lf 109960357789828) (lf 109960357789828)) (node (lf 20669939748) (lf 134701986414640) (lf 20669939748) (lf 20669939748)) (node (lf 15369789603) (lf 7969786164642314584102) (lf 15369789603) (lf 15369789603)) (lf 3424615)) (node (node (lf 14161240211) (lf 9372062976718496792620) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 7231871349203642138632) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 1071965570348154950) (lf 1941733) (lf 1941733)) (lf 1026915282369413164)) (node (node (lf 2214846487) (lf 125351439925324) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 7969732107153134878732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007277) (lf 327704)) (node (node (lf 57727649128457) (lf 1103466580228128776) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232641372183) (lf 7453367393773962166294) (lf 52232641372183) (lf 52232641372183)) (lf 3162411) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335429) (lf 119857237147676) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 738671711003901972) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354006204616) (lf 7453376403172240179226) (lf 136354006204616) (lf 136354006204616)) (lf 3350935)) (node (node (lf 774704907479523466) (lf 1035953265466703912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819194011) (lf 134704670769240) (lf 12819194011) (lf 12819194011)) (node (lf 61029942616103) (lf 7969903260431649685546) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 13745439023113) (lf 981894675969966152) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571875973) (lf 7969876220142187741192) (lf 125907571875973) (lf 125907571875973)) (lf 974931) (lf 14228217940)) (node (node (lf 12886220944) (lf 8486529211176512684116) (lf 12886220944) (lf 12886220944)) (node (lf 1958095) (lf 675621314945531924) (lf 1958095) (lf 1958095)) (lf 3227907) (lf 7114162200))) (node (node (node (lf 4630585349) (lf 864785690750451752) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1103492970118201376) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 972865487422292000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260747)) (node (node (lf 1695919) (lf 1026915279751970860) (lf 1695919) (lf 1695919)) (node (lf 1432213954964602910) (lf 666607518621007880) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1108016365720617126) (lf 8781623053369664536624) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539327)) (node (node (lf 120407060603027) (lf 13422641224) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035937878814244998) (lf 6124985642184786214924) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2040053) (lf 1026940568519524363)) (node (node (lf 6778363941) (lf 1117018059967332438) (lf 6778363941) (lf 6778363941)) (node (lf 14698586323) (lf 7969714097152671875092) (lf 14698586323) (lf 14698586323)) (lf 3244303) (lf 15435874328))) (node (node (node (lf 1237127) (lf 13422362664) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 134701315325990) (lf 35737416605737) (lf 35737416605737)) (node (lf 140202699612367) (lf 8191237164420267802660) (lf 140202699612367) (lf 140202699612367)) (lf 3440987)) (node (node (lf 11879587985) (lf 9150566939844758159404) (lf 11879587985) (lf 11879587985)) (node (lf 106115691389089) (lf 8191075019440519381000) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 8781541999571487998020) (lf 61030076604459) (lf 61030076604459)) (lf 1035913685531148316)) (node (node (lf 121506572230805) (lf 7114244172) (lf 121506572230805) (lf 121506572230805)) (node (lf 110514274869385) (lf 6272586616372495335436) (lf 110514274869385) (lf 110514274869385)) (lf 1693419988264484952) (lf 1144039658134208523)) (node (node (lf 15503515811) (lf 15435907174) (lf 15503515811) (lf 15503515811)) (node (lf 119311307530389) (lf 7969732112650693017622) (lf 119311307530389) (lf 119311307530389)) (lf 3440925) (lf 774704902915325980))) (node (node (node (lf 221195) (lf 116555346772008) (lf 221195) (lf 221195)) (node (lf 12819308711) (lf 16443179112) (lf 12819308711) (lf 12819308711)) (node (lf 1876069) (lf 7305793449980110340134) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 1946361877) (lf 12885524544) (lf 1946361877) (lf 1946361877)) (node (lf 15235375299) (lf 8781397851398063046664) (lf 15235375299) (lf 15235375299)) (lf 69826438324327) (lf 105562445103168)) (node (node (lf 4228112411) (lf 136347495776332) (lf 4228112411) (lf 4228112411)) (node (lf 119860392116362) (lf 765688909446594572) (lf 119860392116362) (lf 119860392116362)) (lf 1941693) (lf 1026915279751708696)) (node (node (lf 90068884478223274941366282) (lf 1103478674856214536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106603593) (lf 8781541974282720559126) (lf 48934106603593) (lf 48934106603593)) (lf 3309867) (lf 10469605404))))) (node (node (node (node (node (lf 286725) (lf 1144000075715411996) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 134699302060040) (lf 1417261) (lf 1417261)) (node (lf 66526426882073) (lf 972859989864153110) (lf 66526426882073) (lf 66526426882073)) (lf 3211569)) (node (node (lf 1400971) (lf 125351037157416) (lf 1400971) (lf 1400971)) (node (lf 16577405079) (lf 134702925938750) (lf 16577405079) (lf 16577405079)) (node (lf 13134550210374361710628) (lf 972868785957175334) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162479)) (node (node (lf 117108525670533) (lf 9371900858127027437632) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412161093) (lf 828759097586614280) (lf 46734412161093) (lf 46734412161093)) (lf 17114718439) (lf 119856096297036)) (node (node (lf 1318945) (lf 1117009263874195540) (lf 1318945) (lf 1318945)) (node (lf 100344827939107644646129676) (lf 7453340366678639755276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14093884496544902529118) (lf 105560230330392))) (node (node (node (lf 1204363) (lf 10469851164) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 972858891627593748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584816600607743361050) (lf 972878685319921696) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195205)) (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (node (lf 12752076954) (lf 5682227753418909384712) (lf 12752076954) (lf 12752076954)) (node (lf 131407143526599) (lf 909828291610361904) (lf 131407143526599) (lf 131407143526599)) (lf 3375485)) (node (node (lf 18143619751945) (lf 116561655005256) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276495052932) (lf 7969903241739952013320) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 811091) (lf 119856096297046)) (node (node (lf 11208532131) (lf 14630469718) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 7453178241490100633620) (lf 16040714439) (lf 16040714439)) (lf 3383707) (lf 116555346771992))) (node (node (node (lf 10000375941) (lf 981879282806915112) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 134702523777060) (lf 11879702695) (lf 11879702695)) (node (lf 6241820749) (lf 747687705076613156) (lf 6241820749) (lf 6241820749)) (lf 3539277)) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117039) (lf 7969669054559328321544) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500754985) (lf 972886383511928902) (lf 66527500754985) (lf 66527500754985)) (lf 9328836632)) (node (node (lf 18143888236565) (lf 9150611991234194735176) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259987013) (lf 7231790286609372577804) (lf 57729259987013) (lf 57729259987013)) (lf 8121147479) (lf 15435874315)) (node (node (lf 125355869642914) (lf 126458467762266) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 7969876226739257507860) (lf 1744981) (lf 1744981)) (lf 3227927) (lf 125351439925272))) (node (node (node (lf 79790579942186610048679940) (lf 116553870311464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953460911) (lf 134701583761450) (lf 12953460911) (lf 12953460911)) (node (lf 139652943790286) (lf 7969903257133114802212) (lf 139652943790286) (lf 139652943790286)) (lf 3375461)) (node (node (lf 1812111379) (lf 8486529189186280128556) (lf 1812111379) (lf 1812111379)) (node (lf 869299194305052832) (lf 7305649318299359805448) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941613) (lf 7969903275824812474438) (lf 1941613) (lf 1941613)) (lf 1138728)) (node (node (lf 6936696433977169445004) (lf 1035947767908483148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 6051252709085342334988) (lf 13490495625) (lf 13490495625)) (lf 136905708437688) (lf 1026906483658555416)) (node (node (lf 57727112241189) (lf 139654620758136) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002018649834406036) (lf 7453250300183650320406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162407) (lf 8486276978811053899804)))) (node (node (node (node (lf 548875) (lf 954848890023739420) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 1103478675124649996) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426767385) (lf 6272613645666841002010) (lf 66526426767385) (lf 66526426767385)) (lf 3391797)) (node (node (lf 42334217805837) (lf 1117012562409111592) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465954029718) (lf 134703328591940) (lf 104465954029718) (lf 104465954029718)) (node (lf 1099008066820260036) (lf 792726999885283370) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3482023)) (node (node (lf 116558702747780) (lf 981890278997311552) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042021381) (lf 792708308187611144) (lf 55531042021381) (lf 55531042021381)) (lf 17114718383) (lf 125351037075467)) (node (node (lf 87045020344130017658339344) (lf 981901274113589332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7449731147) (lf 7969903243938975268876) (lf 7449731147) (lf 7449731147)) (lf 140203773386943) (lf 1026930672914726936))) (node (node (node (lf 1597587) (lf 1026906484061798428) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 134700241584150) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 7305793446681575456800) (lf 122610245066907) (lf 122610245066907)) (lf 3260743)) (node (node (lf 1187975) (lf 900814489246040108) (lf 1187975) (lf 1187975)) (node (lf 12953559213) (lf 5534689829625983565832) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941351) (lf 7969885249331675054128) (lf 135805726941351) (lf 135805726941351)) (lf 3473789)) (node (node (lf 10330573015638421438472) (lf 981894675970048072) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98531217785703672605851654) (lf 972852293282758664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023669) (lf 125353654517846)) (node (node (lf 15235080355) (lf 1144034160575987798) (lf 15235080355) (lf 15235080355)) (node (lf 13826064528) (lf 6051252713483388846100) (lf 13826064528) (lf 13826064528)) (lf 3260681) (lf 125351037157400))) (node (node (node (lf 13221666949) (lf 1144008871808172072) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1103500666968145956) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 7305703376888051138596) (lf 14832853149) (lf 14832853149)) (lf 3473749)) (node (node (lf 9731940489) (lf 9150539918246993887276) (lf 9731940489) (lf 9731940489)) (node (lf 17114325167) (lf 7305604282303086018568) (lf 17114325167) (lf 17114325167)) (node (lf 57731139051561) (lf 1071967774337515594) (lf 57731139051561) (lf 57731139051561)) (lf 85771235426332)) (node (node (lf 51129505521677) (lf 14227767372) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259986953) (lf 8191020978444014092300) (lf 57729259986953) (lf 57729259986953)) (lf 17114800375) (lf 16644104312)) (node (node (lf 125355869642884) (lf 9150612001129799385178) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132995510293) (lf 8781623037976501747732) (lf 51132995510293) (lf 51132995510293)) (lf 3408153) (lf 85767007567900))) (node (node (node (lf 79174032212100) (lf 126450682921000) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 1103492971191943216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7181492323) (lf 765703203097755686) (lf 7181492323) (lf 7181492323)) (lf 3506533)) (node (node (lf 14161191059) (lf 1035922479409578028) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 6272640657369000624136) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 8781623065464292442182) (lf 7315693645) (lf 7315693645)) (lf 94567328743468)) (node (node (lf 8117414155484147122316) (lf 16643981388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 7453205258689818394636) (lf 1663051) (lf 1663051)) (lf 1007725) (lf 94560953106456)) (node (node (lf 26940786647049) (lf 1144050653250650218) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232775721031) (lf 7969786155846221561878) (lf 52232775721031) (lf 52232775721031)) (lf 3309863) (lf 7379562406379015110684)))) (node (node (node (node (lf 1106053) (lf 85769021210652) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786243596) (lf 1103466581033435156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16644776148) (lf 720660609754202138) (lf 16644776148) (lf 16644776148)) (lf 3522869)) (node (node (lf 95118293049477) (lf 868392) (lf 95118293049477) (lf 95118293049477)) (node (lf 135252682260630) (lf 1103512763877933126) (lf 135252682260630) (lf 135252682260630)) (node (lf 1099008066820014244) (lf 7969885246033140170794) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408249)) (node (node (lf 10256777031044682629126) (lf 136352327729216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182403) (lf 101164197412872) (lf 125908377182403) (lf 125908377182403)) (lf 15973843120) (lf 14227767303)) (node (node (lf 10805805200) (lf 14227947604) (lf 10805805200) (lf 10805805200)) (node (lf 1695947) (lf 828744804740546580) (lf 1695947) (lf 1695947)) (lf 140203706269886) (lf 622616))) (node (node (node (lf 872488965) (lf 1116978477548781596) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 101165808181280) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253867162) (lf 8781541979780278698016) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162443)) (node (node (lf 1695883) (lf 94563771973676) (lf 1695883) (lf 1695883)) (node (lf 69823350956063) (lf 7305577260705321746440) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846502) (lf 8781560002974881234992) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 10404368998033204142090) (lf 119860189937736) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 127007486189767) (lf 5682263784414951669772) (lf 127007486189767) (lf 127007486189767)) (lf 2023635) (lf 139646433148939)) (node (node (lf 3020234789) (lf 16643981398) (lf 3020234789) (lf 3020234789)) (node (lf 5704933443) (lf 7231844334202947633172) (lf 5704933443) (lf 5704933443)) (lf 3293453) (lf 14630469656))) (node (node (node (lf 319495) (lf 105560230330408) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 1103489671985922086) (lf 16040583343) (lf 16040583343)) (node (lf 69825364451415) (lf 8781442902787499622436) (lf 69825364451415) (lf 69825364451415)) (lf 3424599)) (node (node (lf 10805715081) (lf 1116987273641639980) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028256) (lf 7231844327605877866504) (lf 175926223028256) (lf 175926223028256)) (node (lf 13282196222757367775272) (lf 8781541996272953114686) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 981870490002604060)) (node (node (lf 88521223397517) (lf 1117009263874179148) (lf 88521223397517) (lf 88521223397517)) (node (lf 12101532535098123534344) (lf 7453160222693544607756) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 2089207) (lf 17046683659)) (node (node (lf 88859811084653856798556166) (lf 15301689444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544200349672429617172) (lf 720658410730946582) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3277083) (lf 1035913683047612444))) (node (node (node (lf 109960827576454) (lf 14227767336) (lf 109960827576454) (lf 109960827576454)) (node (lf 20669939732) (lf 134703329247300) (lf 20669939732) (lf 20669939732)) (node (lf 15504007363) (lf 792724800862027814) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 945840594210685075) (lf 900825483691229248) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 14161600707) (lf 7305658325498614562824) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 8191327257303536304202) (lf 1941677) (lf 1941677)) (lf 1035922479140667399)) (node (node (lf 4228128799) (lf 1117018059967332428) (lf 4228128799) (lf 4228128799)) (node (lf 981897982089117834) (lf 738667311682322444) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007261) (lf 125351036780568)) (node (node (lf 10920940892388331913224) (lf 1103469878763061256) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 103367511432038939215151174) (lf 7453376400973216923670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195179) (lf 900805692481929244)))) (node (node (node (node (lf 1597573) (lf 8412697168098940895260) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 1103478675661520916) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 7305658338692754096160) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 774704907278172292) (lf 1117018059967332392) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12752224426) (lf 134705073422430) (lf 12752224426) (lf 12752224426)) (node (lf 57731273252903) (lf 909820590197129258) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 48929945346069) (lf 13422395464) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377182341) (lf 8781532959386884407304) (lf 125908377182341) (lf 125908377182341)) (lf 974899) (lf 1026937269984591883)) (node (node (lf 1335331) (lf 1026937270387376212) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 6051225691885624573972) (lf 13893198023) (lf 13893198023)) (lf 3252619) (lf 139646433067032))) (node (node (node (lf 9463472261) (lf 900814488306286632) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1103503965234642976) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 8781623044573571514400) (lf 1810525) (lf 1810525)) (lf 3342667)) (node (node (lf 927837190414745734) (lf 1035922479140929580) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1581247) (lf 5682272789415183171592) (lf 1581247) (lf 1581247)) (node (lf 66527500755045) (lf 1071953475720249392) (lf 66527500755045) (lf 66527500755045)) (lf 85771235328024)) (node (node (lf 14698127515) (lf 136352864600136) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177416278150) (lf 6272559594774731063308) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2007269) (lf 1117012563684425818)) (node (node (lf 6778298373) (lf 1144039658134208598) (lf 6778298373) (lf 6778298373)) (node (lf 14295916739) (lf 8191075026037589147668) (lf 14295916739) (lf 14295916739)) (lf 3260687) (lf 868376))) (node (node (node (lf 1368199) (lf 1026930672914726952) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 1103512761730449446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062734) (lf 7969885242734605287460) (lf 14967062734) (lf 14967062734)) (lf 3473755)) (node (node (lf 1319057) (lf 125355869110316) (lf 1319057) (lf 1319057)) (node (lf 106115557171361) (lf 720650714149552136) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261609034) (lf 909834883848290372) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771235967004)) (node (node (lf 121506572230797) (lf 136347495612492) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270279) (lf 7231817308207136849932) (lf 14564270279) (lf 14564270279)) (lf 206716307161192) (lf 136348770959466)) (node (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (node (lf 121510599237829) (lf 6494001593950499291158) (lf 121510599237829) (lf 121510599237829)) (lf 3490077) (lf 7822194192156302082076))) (node (node (node (lf 352267) (lf 1117009263874179112) (lf 352267) (lf 352267)) (node (lf 12819308695) (lf 1103489673596534846) (lf 12819308695) (lf 12819308695)) (node (lf 57731139018789) (lf 891803992664358950) (lf 57731139018789) (lf 57731139018789)) (lf 3391851)) (node (node (lf 1677893637) (lf 105560230428736) (lf 1677893637) (lf 1677893637)) (node (lf 8338874188302428700867) (lf 828755799051681800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438324271) (lf 12885426187)) (node (node (lf 6375596059) (lf 139646433312844) (lf 6375596059) (lf 6375596059)) (node (lf 981897982089117834) (lf 7453277316283856453644) (lf 981897982089117834) (lf 981897982089117834)) (lf 1810621) (lf 94565113888792)) (node (node (lf 10994736874783047434250) (lf 134702523547656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882133) (lf 7969903249436533407766) (lf 66526426882133) (lf 66526426882133)) (lf 3391789) (lf 1026906483658948636))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1103463281961631756) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865737) (lf 8781623039076013375510) (lf 66526426865737) (lf 66526426865737)) (lf 3244337)) (node (node (lf 1663115) (lf 7114244136) (lf 1663115) (lf 1663115)) (node (lf 12819161239) (lf 1103490773510832196) (lf 12819161239) (lf 12819161239)) (node (lf 13134568224772871192612) (lf 8781623047872106397734) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244399)) (node (node (lf 85771907383428) (lf 12885606464) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505183301) (lf 7231916385199915925512) (lf 55530505183301) (lf 55530505183301)) (lf 16040911055) (lf 1105996)) (node (node (lf 35736342749213) (lf 119860995244116) (lf 35736342749213) (lf 35736342749213)) (node (lf 1695823) (lf 7453376395475658784780) (lf 1695823) (lf 1695823)) (lf 14093884496544902529086) (lf 109956263641112))) (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 134700107366420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610379350219) (lf 999900283084193824) (lf 122610379350219) (lf 122610379350219)) (lf 3162439)) (node (node (lf 647215) (lf 8412580083304722071596) (lf 647215) (lf 647215)) (node (lf 1581245) (lf 5903588682303826657288) (lf 1581245) (lf 1581245)) (node (lf 131407143526567) (lf 972878686393663536) (lf 131407143526567) (lf 131407143526567)) (lf 3391869)) (node (node (lf 48930482233365) (lf 8412670170690432434248) (lf 48930482233365) (lf 48930482233365)) (node (lf 1026937276696404100) (lf 8191264170624869285896) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 811059) (lf 1106006)) (node (node (lf 11476967587) (lf 1026940568519524438) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 7969687075554907602964) (lf 16040845519) (lf 16040845519)) (lf 3178761) (lf 1117009263874179096))) (node (node (node (lf 11074117765) (lf 11543085096) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1103489671851704356) (lf 12819243183) (lf 12819243183)) (node (lf 6241820701) (lf 8781397866791225835556) (lf 6241820701) (lf 6241820701)) (lf 3375445)) (node (node (lf 2214731785) (lf 8412670155297269645356) (lf 2214731785) (lf 2214731785)) (node (lf 1564847) (lf 8191029983444245594120) (lf 1564847) (lf 1564847)) (node (lf 57731273269289) (lf 1071965575314260038) (lf 57731273269289) (lf 57731273269289)) (lf 1105944)) (node (node (lf 18143888236557) (lf 9371972920119112007752) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 7305577262904345001996) (lf 40136939708425) (lf 40136939708425)) (lf 8523800679) (lf 1106026)) (node (node (lf 1026915284114751620) (lf 14630600794) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51133264076869) (lf 882786897804951572) (lf 51133264076869) (lf 51133264076869)) (lf 3277079) (lf 1144039658134208536))) (node (node (node (lf 79791760533807327459983364) (lf 5771984936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953460909) (lf 1103486374122078256) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 972867686445547556) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 1812127763) (lf 1026915280154820652) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 8191093033839028895752) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 8191264204709729747014) (lf 7315742821) (lf 7315742821)) (lf 125353654517800)) (node (node (lf 8117288054694580748428) (lf 119853881704524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502109321) (lf 6272613637970259607564) (lf 119310502109321) (lf 119310502109321)) (lf 1040507) (lf 1035913683047514136)) (node (node (lf 26940786663433) (lf 1117018059967381604) (lf 26940786663433) (lf 26940786663433)) (node (lf 9002984002601856041108) (lf 7969759134248457289750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211559) (lf 774704904928591900)))) (node (node (node (node (lf 286739) (lf 9150539909450900865052) (lf 286739) (lf 286739)) (node (lf 11068262641749675245580) (lf 134702523580428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136903762026697) (lf 7231844337501482516506) (lf 136903762026697) (lf 136903762026697)) (lf 3424565)) (node (node (lf 80999653353768227677749252) (lf 1144034160575987752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135252682408102) (lf 1103492972668338246) (lf 135252682408102) (lf 135252682408102)) (node (lf 1099008066820260004) (lf 891813892698193962) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359091)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8781442887394336833544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1144045712428351662) (lf 9329000524)) (node (node (lf 10625473221738958618640) (lf 9371927890719907987540) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6375989319) (lf 909804097522712588) (lf 6375989319) (lf 6375989319)) (lf 140204243271902) (lf 1117002666804314136))) (node (node (node (lf 1597603) (lf 9150611967044938924060) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 1103472079396962336) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 882793494874718240) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 1433745) (lf 8412616112101741101100) (lf 1433745) (lf 1433745)) (node (lf 12953559197) (lf 5682263782215928414216) (lf 12953559197) (lf 12953559197)) (node (lf 131407143297191) (lf 891809490222497840) (lf 131407143297191) (lf 131407143297191)) (lf 3506557)) (node (node (lf 1269787) (lf 13422477384) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 999873891047030792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007267) (lf 9329000534)) (node (node (lf 15235113123) (lf 15301640278) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 6125039689778361270292) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 7114244120))) (node (node (node (lf 13221798021) (lf 981890277923356712) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 134701181108260) (lf 16040452267) (lf 16040452267)) (node (lf 14832803997) (lf 7453277329477995986980) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 10805715085) (lf 9371900847131911159852) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 8191047997842755108872) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 999917876880851032) (lf 66527500509225) (lf 66527500509225)) (lf 85771235721244)) (node (node (lf 10478164982626875818004) (lf 1026937269984591948) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933166948361) (lf 666609717644263436) (lf 48933166948361) (lf 48933166948361)) (lf 16712130791) (lf 16643981323)) (node (node (lf 1368103) (lf 1117012562409242714) (lf 1368103) (lf 1368103)) (node (lf 12544200349672429731908) (lf 828750302432985110) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162395) (lf 954848888546983964))) (node (node (node (lf 900799099506311300) (lf 136347495530536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 417827) (lf 1103500667773452336) (lf 417827) (lf 417827)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 10403111059) (lf 1116987273641803820) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 6494001586253917896712) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 999907975907491910) (lf 7315693613) (lf 7315693613)) (lf 954857688331354156)) (node (node (lf 8117414157133615890572) (lf 17046683724) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979623499) (lf 720652913172807692) (lf 58829979623499) (lf 58829979623499)) (lf 893021) (lf 109955994943512)) (node (node (lf 57727649128485) (lf 1103458883646619656) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775720983) (lf 792716004769005590) (lf 52232775720983) (lf 52232775720983)) (lf 3326247) (lf 8043645193033766928412)))) (node (node (node (node (lf 1138821) (lf 1116978477548617756) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1103469879568367636) (lf 97318390292645) (lf 97318390292645)) (node (lf 136354006204616) (lf 7453250302382673575962) (lf 136354006204616) (lf 136354006204616)) (lf 3244351)) (node (node (lf 702640716170477700) (lf 16643981352) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711688377) (lf 1103512764146368586) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 891806191687614506) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 10134634630) (lf 139650862661696) (lf 10134634630) (lf 10134634630)) (node (lf 125908377215173) (lf 1071957875511640072) (lf 125908377215173) (lf 125908377215173)) (lf 1007735) (lf 14228185172)) (node (node (lf 12886220956) (lf 136353669906516) (lf 12886220956) (lf 12886220956)) (node (lf 1695943) (lf 7969669061156398088212) (lf 1695943) (lf 1695943)) (lf 3187075) (lf 125351037075480))) (node (node (node (lf 1409359877) (lf 1144000075715657756) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 1103486373048336416) (lf 3154468903) (lf 3154468903)) (node (lf 999920078253801626) (lf 7969903254934091546656) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195211)) (node (node (lf 1433735) (lf 981879282807177260) (lf 1433735) (lf 1433735)) (node (lf 1432179870104141854) (lf 7969660047360073564168) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1071983720075411622) (lf 8191327243009885143088) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408255)) (node (node (lf 10404368998033136959498) (lf 125357748158536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 927851487757353094) (lf 5903624713299868942348) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859795) (lf 14630469643)) (node (node (lf 55528357437477) (lf 17046683734) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704933395) (lf 7305631310497920057364) (lf 5704933395) (lf 5704933395)) (lf 3162383) (lf 1144034160575987736))) (node (node (node (lf 581639) (lf 109956263641128) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 1103490771497566246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69825364451407) (lf 891813892295540772) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 11879456905) (lf 119858310889516) (lf 11879456905) (lf 11879456905)) (node (lf 175926222913568) (lf 7305631303900850290696) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282196222757233557544) (lf 7969903271426765963326) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 10469212171)) (node (node (lf 121506840682651) (lf 1144030862041055308) (lf 121506840682651) (lf 121506840682651)) (node (lf 13490512069) (lf 7969669056758351577100) (lf 13490512069) (lf 13490512069)) (lf 2023655) (lf 1035953267949748324)) (node (node (lf 10847144907794660253702) (lf 136354743648356) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510599237843) (lf 7305649325995941199894) (lf 121510599237843) (lf 121510599237843)) (lf 3293467) (lf 85769020833820))) (node (node (node (lf 1138699) (lf 1026937269984591912) (lf 1138699) (lf 1138699)) (node (lf 169328146415636) (lf 134703731900490) (lf 169328146415636) (lf 169328146415636)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3309929)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 8191102041038283653128) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 8781623067663315697738) (lf 15906676909) (lf 15906676909)) (lf 1035922481624170540)) (node (node (lf 6375612447) (lf 1144039658134208588) (lf 6375612447) (lf 6375612447)) (node (lf 113263322349706) (lf 7453250294686092181516) (lf 113263322349706) (lf 113263322349706)) (lf 2007229) (lf 94563100622872)) (node (node (lf 1400875) (lf 1103472077786349576) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 7969885235038023893014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244331) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 9150566931048665137180) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 134702523645972) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909840411) (lf 8191102054232423186464) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 253969) (lf 1144039658134208552) (lf 253969) (lf 253969)) (node (lf 12752224410) (lf 134706147213416) (lf 12752224410) (lf 12752224410)) (node (lf 61029808136231) (lf 8191327239711350259754) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 18143619768329) (lf 1026930672914759752) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026937276696404162) (lf 7453376393276635529224) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1007715) (lf 1026937272601968724)) (node (node (lf 2617548835) (lf 9150611997831264501844) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 6272586620770541846548) (lf 14966972619) (lf 14966972619)) (lf 3293443) (lf 14227767320))) (node (node (node (lf 10000343173) (lf 94563100622888) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 134700912672800) (lf 7449468967) (lf 7449468967)) (node (lf 6241869909) (lf 999887085186564128) (lf 6241869909) (lf 6241869909)) (lf 3440973)) (node (node (lf 1187857) (lf 94565114150956) (lf 1187857) (lf 1187857)) (node (lf 17114341567) (lf 828744803935240200) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498697) (lf 909834889216999492) (lf 57731273498697) (lf 57731273498697)) (lf 9060024344)) (node (node (lf 14698111123) (lf 139651399532616) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 6493920523659648335884) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007253) (lf 15301927012)) (node (node (lf 125905692565667) (lf 136347495776342) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 720657311219318804) (lf 14295916691) (lf 14295916691)) (lf 3293455) (lf 16643981336))) (node (node (node (lf 1630343) (lf 1035937872303685672) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 1103478677137915946) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 17047478490) (lf 8191246171619522560036) (lf 17047478490) (lf 17047478490)) (lf 3490139)) (node (node (lf 1450129) (lf 11543593004) (lf 1450129) (lf 1450129)) (node (lf 106115288670369) (lf 6125057697579801018376) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288176133265261609002) (lf 972885278631592004) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 94567328481320)) (node (node (lf 88521223348365) (lf 139646433149004) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (lf 206716307161176) (lf 774704900767711256)) (node (node (lf 1035923583015338118) (lf 139653412798566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 7969741119849947774998) (lf 121510599237781) (lf 121510599237781)) (lf 3522845) (lf 774704903586414620))) (node (node (node (lf 614411) (lf 1144030862041055272) (lf 614411) (lf 614411)) (node (lf 16577454265) (lf 1103492972131467326) (lf 16577454265) (lf 16577454265)) (node (lf 59930162274341) (lf 8781541983078813581350) (lf 59930162274341) (lf 59930162274341)) (lf 3441003)) (node (node (lf 5704458261) (lf 954868679890862144) (lf 5704458261) (lf 5704458261)) (node (lf 1613893) (lf 7231889363602151653384) (lf 1613893) (lf 1613893)) (lf 13503516619794991923246) (lf 109960491532360)) (node (node (lf 4228112407) (lf 1144050653250650188) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 7969786150348663422988) (lf 42336231399437) (lf 42336231399437)) (lf 134156258083004) (lf 981890277923356696)) (node (node (lf 11745468587) (lf 1103486371437723656) (lf 11745468587) (lf 11745468587)) (node (lf 48934106603545) (lf 8191264178321450680342) (lf 48934106603545) (lf 48934106603545)) (lf 3457325) (lf 1035913683047907356))))))
set_option maxRecDepth 524288 in
private def p22331 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c6c14e118a9e158a6a9c0851aa535460428d509a2b017c68a409d81020272247c53d091d0dde043837686f7021c1bd41df80ba077a101c08504050f9629f83e48673017c19c407580b201d204dc0810135123629e848c892b14f424a44918a7a1242249c53d09250fae29f83ea87cf14fc1f343e38a7e0f8a1f4c53f07d101c602c80708acb14ec2b243bf81060efa0a0c08302810cee02f833a867b017c19e4e0f8a9e356a693c2f31a4d34760208d1c9c1b09546d5418f8256063a6e1c6110bff1a342ff4167855a088a0b2c1670afa05925dccbb9028e05145a44bb996da05245dc45d580fa05ec2ea8130812f02040678096867f017c19f45f98b8a185a2eac1fd0bf217526bacd970c33198430c45ed9b8617b22f4c23d02f635d415d85e90d22185a31ec61b0c79173e35085ce9c1700b41924e09810637da703c1b91a19381601783249c0702c42324e01849e143a2dec059008201c2066c0cf033502a62de80a8807b00f402c80cc9bff01046904dfd8082350a6fdc0df072e02f26fcc3b91a2137de06f8df5873202f26f9c36f0e15363602880a900a236326f8c5eb0b4d37be2e886289a7b014469e4ded81be02f26f5c2e91bb137a611b8d749bcf037c6f246378d4618da6f2c085048602f22dbc051015216dc35085a700d200146e94d8f84d202f2089c0a91b1e044a1bec08706f9378e02e824501790de6043839506f1378623d81c69baf03241c48dd69a7b079c69e8d749bbf03241c7849d1bad16ee05485bb1b4601a22e0c5c1015137761f084129bb70b3c1364dd989b60dca6ebc1f3069a18ae028862a8223047c0884dd58b6e02a26e9c1cd03a934f669e82608bc3012c08345ab8b561a442f081909ba301440f1803900c9373e13382e49b9b368c3034dcb823e031c0f382311b013726028803b06a2019a6e3c2d104c136060288d970cc217b40e9800f000a36026cbc0510b5e17246cb45fb8cc217ea08bc05b01d2045a6e2c05b022d18c630d86309b8719842eb4dc1808e086c6dfc1a7038516e62dc80a89b7b0b7c14c4dbb80a2030404780671b4616ca0fcc07d03f1063612d82d6822301440638173031a04442e285e08bf31a242fc4db981b6066a19bc05f072e0bac19b47a581a2087c13647698ed203ec07f880c8ed31e9408087688b3f17ec00986610b3d36de2ae8db58ae21a5435486a69b670ecc205843f0d39168e2d1864e9b6315042ae46598d5219626d7c4f90a291a5e34c86968b7f16fc05446498d521922359c6b50d6635a26d6c01700d936ae1cd80bc80db016406c806c8be71a842f94da98346127c0ec4da78d2217a26d2c5e11b471a442d54d9b80a604426c5c0530152363c08a4d7381ba066a6b2c08706f118161398d650ab9026604080988beb17d4302825c8b631a8c2d845a59ae609722c4c5a50b11167605485bb0b3a17a40eb45e580aa366a2d0c7e5037620aa2cbc5e50bda165c2d085a70c5e362a6d0c5bb015118ae05485b70b76165c2ce85a70c56362e6c580689b3f1a443154d9d8bda19843174d9b834607526ccc2e907e60cca6cbc06500060442302c6a30c09365601f806c9b27021c1ca80bc9b23363405445c58d2217126c7c5c50d2216ea6c6c5bd1a66044212fc25f0c1316843044d8b800e0cb22e1c6a10b85211603280a9108a169a6c4c6890ba9361e0dc89ae9b0b020404b4d7d9afa17926c1c1790221189e35085e48ba31a8c2e845eb8d42189a066c0cd00d9171e2e386890bd5360608880651aff170c6bec6a10b4d35ee2d085ec9af31adc33ec6a90cf907362f680a90b4216fa0e2c1c5003607326bbc36700e535d60d181d29ae702a430188458d4216da421c84d108a1154421407380b201ca6b8c5410b0e340c2ad4d6f803a00bc0e14d178086345a6b6c5870b4b1acc2d286a58d4a15c2682c5411a0935ae2828590835b06b429c45638a76103c2b1469d87a2193c2af85a38b461a726b4c5410cad359e13a8d658d2a1836354860c9ac703740cc454b8aa214ec14b856487eb152c19483f49a5734a401846578ace1622307c2750ae234ac307464b8d32192a2ecc6570d6a17626b0c54d0b21357e3238d5d8d6a195a6adc53b0ac5194e35a86529ab311e429c45db8bb6355e34c860e9aab09ac13280bc88f300ac01684789aa706bc12782029aa3092c1014d4f8a7a12342bc83e29a9b0ec41e74d4b803200b41904d49834e0a8a6a3c29f054602140d3824d0405351615f829e9a87016406b806c9a83021c1ce82f306f934fe43289550996253a69ec5e50d42180a69dc2a9054534e6058845c9a6f02c40ca4d3580be0cda316c62d1a671a242e34d31816a02e40184d2f891234b62b886691a571a643554d29835214e2693c05f073a0cda037c05901ba0da40374d25874e02f2691c39908b9348606a8d1f80b201b268ec05901ae01c21bac08705da0dd268dc39700be0d5c17583389a3301641cb835f0671345e02c80d906ca01ba1bac39506e934561cb835f066d344e2b882d30d4e1aa430e4d11888215ac1b784e90842343e2b886570d6a1a92686c55d0906342e34a86678d52199a108c56b088213c41088d098ae217fc34686ac9a0f15ac220836f084934162ae85871a071a4c680c6b50d6533fe2a284050abd0efe0798140877b0ef41df803099fb157c67dc51d04e5) (ReplayFast.packedGroup 6 0x3c4e28e855c9e2315042ad4f0f88de1232786c313063600c2705c0191c153c2e27781b704b608526becd7d00d135ae2a98d6a9e1315342b24f078a9e1592782c081004a005c0418f03821605b2387c45d0b291be6278870e8ddb1be43764f0184ea185434f855e8df313a437c47058892110c3824eff8cd61842606c2ad010202141338c0c9d4f2eb40a38b3896cf3a9c2b846e7836a06ec3734b5b810a2d6c5b3814702922ec25b3cb5b0102021459e814516cd1c3e275870e9dfb0dbc2104efb87660f42779c0870106112c77946c39df603ec08086c29df71af407f86d09df30ec41ff83d09def0f4477ac2750ca318543284e318102009400b80831c620592779c3bb08713bc600b802703853bbe7278228981b13d41134b9f8d1e19ac2404b5b810202140418b5b181a052c5cf4eed8cf6137a72bc3891cad3bae1148ee9802e009c0e44e799cf2137a773ce8b0b353b9674f83ce9dc7092c0d581de9dc3091476c4edf90ee219418388589dbb06bc29c4edb8a7206bc1514ed9834a077a76bc23d0306368276ac0c501962a9a769c5470b0d3b4606d80bc9d9f0e9419e4ecd8486080a6f0c2051bc13b2e16a861d0c3e183434b8cfc8d671acc3494d0b9a161572764c46b090d3b1e5a5812316653b16025810a9d87091c1364ec189b6140275fc085049a02f2071c0e301ce2cd2089c05302253af602780309d77068410581f89d7311d475bc5570a713ad61c8849906593aa61ce8ea89d67137c15981f705393ac615e829c9d5f11a42414ead87da0f42086c5510ac90426086801902113aae1dd83e29d530bcc19c4ea78bbe054a752c4f30afd0c9e29d82b109ea15fa18fc31f003a0c9a751cd5b0a66123a750c5671d3f193c3554e9d8c820e1274dc44b07760f9274cc4e71cd93a5e1dd83e89d2b1a3c33d84e09d2714dc247848d009e0bbc1904e918a5209d234ec3fd0d393a3e159829e9d1b113409e84349a9f0c5c6a74e8b8c960f42744c5410abd3a1e239847100613a161dd84329b1f098c6c74e83855215fa732c43f1cc93a0628680bc9cff04040a94e7d8c02084a73dc3fd1cd539e633d868e9cef0acc16a4e758ae2145c2af4e739b6a156a738c24f1cdf069c1014e6d80fe01f47334e6b9b6a157a734c58b053d399e23584e09ccb0ecc2124e6380aa18bc6cf8d7b1b42002c0ea4e6180fe0e343314e5f8102033c05e4e5d8032070a72dc2eb06b234d272cc0491b09395e174834d1be30cb46f880689cab0e8c216845c9ca703746fa462d80a60fcc350862d0229394611982d1056d393e29e81c89c9b00ec06481f306a201a2725c23305a216fc30c82b69c9300ec1a3832d1be2019a723c42d077d39160bf8d9a9c870da403a4e4186ba38d470d4e3f883a117271ec39908c538ee25284ab0a7138e62c084629c4f0d747134e37889e15fa71ac28505ef0bdc17a85389afb35f40ea4e3385e20c82718c10b089e05aa717c50b0b1d37460cf8dd11afa074a716c2ab0545173e02d80bc801f08e42e785f31c56003c0fe4e2b82f604c2714c2471bed383602d8e0c9c4f37140168d349c4b10746914289851214e2711c231093613fa692c2551a4938861d1833c9c3f0bac1d18d3499eb33dc1c98cf49c3b03540cd4e1b872e34d2312c3970759001e33185c10b4e18c403480070655134e29d857e861f07542f385ef0c4a18c433b830f065e0ff42694e1987e6045270bc4490be938562c684649bf7011c6c24deb9a52072a6efc0691afa37a26ecc0411a3d375e24e82e7065937561cb833e9ba718842b84dcb84aa08961d280bc844308942bd82209b8f34b42434dbb819e02626d4c04701a636126cec0d30131366606e81948beb15c431082d482c305840b1857e85e30bc4177853883f708bc10381a10bea07ea6cac0dd0759057e08f8d82812f01140af80969ae336741964d3d8286065a682c0551ba5167602a859c8b13159c2c446b580fe375a358c2311bbd1abe1188d3c8b2f015c2cb45d5847217522f4c0550bd11ab61198dc68d5301fc6ec46a780fe37aa351c0571b511a861c58d988d3301e46dd46918ace3412346c05f1bf51a2e0b98dca8d13159c6b8406980a201a2032c05100c9019e028806680d7014403544e38ad2138a270c56909c1137e2b484de89bb15a426e44218ad61082098c07b0261074e02a81d283f701f40fd413380f604ca09bc07b026d0cbe02b832e865b015c196408f80f2023a195c05706550cce02b83328663015c198413580f604d20ecc05503b1075602a81d483af01540eb411580a604521b8c07f06e107f603e81fc86e701fc1b945858ace1612212c56b0849108e2b584228b0f159c2c3468580b63652339c6990ce5195634c86548c671a6431946698d3219a2340c6a90d4d17f635485fc80271a4400946638d42375231ac6a10d09188e35086348c43188c31046158c461852300c6230c01177e31185de8cbf198c32f464f8cc6193a321c6630c85177633185dc8cf71a3434046758d1a19d2320c68d0c8119ae346866a8a571ad429546798d6a19ea30dc61b0d1519de30d86788cc3198433b45e38d12178a2ccc6a30b31189635186248ae31ac42b846ab8d5e15c2353c6a70ae11a3e35685708b371aac2b8452b8d1e14aa009c59b002516662cc80129c2705ec11c82b69bd301546f44d8381ce)) (q (ReplayFast.packedGroup 6 0x4044b484e91d1526fe0fb8fd906da409c7e28e9f203a27b441a897b137e159c080830b09da0ec47f64e9f9f8a408c080901b13da25ec2b3830b09da3a7c1ea501b9e32157c34a860d1d22406a811c835102a20dc40085450ace408a813cfd906da3f6c0fb9027203a275a7edc9e713723f6c41650279042275c2b481011e3239ac2748968a04b0c2c2768ee4a04713b4735502185e60e741bb501f9f8a265280ec3fd13663f144d7501b8c920f441e78101203620b41858800a03719f42b48e670d0213a43fe4fd9889a04f47ec501987fa204a80bc1b9202b15a423584e7202734b42414f2b8ad211ac2738f2aa02306243dc500f9fce157a806c455084116262a484550b11402e00e82ed07d203ac0835009805a0074085500787fa26ba6d9c0ff1b65399e2738e66a00b0a6452250038a5209ca800c64f0cd93eae3528e951aba3eaa0d7c1af034e123a7e9cfd30d713ffe203893a9ffb0ff44d94ffb81de05027fcc55f1fef1a5430686491f8d3fd629483d09f9f159c7e74e8b9d2a3a2c2cd4ff387fa2052745c5251d153d7e340859b0d2a355c7af855c9fe311544d94fef820209e27f6ce9f07a507860f084a29fd7153c2594fe99aae09e2450c8a1037227a23b5c10101fe1daa7f3c4bb0d293f962a68e2e9abf0ecc7328d5f079d3f8e22a89b09fc3013c0e44e078996381a7edc3b11fb53f7e19484a09fbb11b427d84e29fb7040434e4fd9886a14c4741469d8a8a1a727ebc61504e93f560e084929fa71a5c6d84fd19aae09d27e7c6810d2a36c27e6c5691f8a166c74a89911042355c293810104e91d8e07f81010ec53a562b48e949e23159c34086951e21194632882789f97093c28a4fc98a9a164a7e2c56909ce3f127e3ce9107a13f162358e9496cf04045b34fc38ace15047354fc19b6a15827dfc5451cd53bbe2b98eee9f7b035403a4ed780aa3b5a0c7c0c7031d37761b18ddc8c5b060431646af81921aba7c8c4e71f213cd60be8f349f77091c7684fb9847207e2356c0cb0d591aa61c686a88d4f0e2435346a384761a8a350c0570d411a6601a86989f5311347d44e6d889639b2764c4e71d913ede0778dc49dab032476a4fb5854e351204ccfa31f6202627d9c1bb0e813ec600d801d1f5f080c05d83769f5b127c2cb46838e9213d4272807900fa13cc37886830e813eae29284249f5304f421b4fa78af63e9609e82a29f4702bc0588203005e0dda7d0c3a71f3f093c05e4f9d8746396a73ec1bb042539b609e8f848d0739b40dd8e7d0d053be607f8ef89f370b0c79b4f99898206dc2778eae9f2f00ac00c81c89f2b0a7c15282a91aa53e4e06485969be30b7c6dc432f85ce0cba04dc0d30135165e6f885969e5f068c7974f9186163b227c7c55708de12ca7c6c2a3042e351a3fcc92702021fe27c5c30b0612215a7c4c7db0fc60c2c3ee4f8791ba0c2c4624f85877610d27c1c53905e23e0623b80309aa306ac6a84f7f873e10bc23047cb8f9606d40dc87e28f971f2c0dd87d29efb13d41364f7b92020ff448a4f79848a077a1ffc3ff080a265a7bbc4ed09013dd61fe87269e73127c79c4f73887e0ecc1e74f718b0a340c2af4f41833e3d027b7c1c309253db629f8f6b8a7610427b4c53505293d9e29b83e89ecb13cc7874f63855605027a1c61504f1168e18285a3079d359e6b3855c800703240f382310cc6044c2d3800300c9337e1a08f4286970d2c548834f150d0d2e1a3834d0696337a7b0c1a31a09179611b85e49ba3078c6e846b38d6636c27a0c1e11e813d2e2aa8f4a9df710fc77d4f5f8a3a09d27aec46b09ce120a7adc46f091d2c365868af88c6f18dc2f34f47847a360225dc60d04f112de25d8533096d3a96647820919452d7e5af8c1102922daa5afc14b028a2d7a565c53d1d492ac62a085848aa7154c7a34aaf8172008c1bb4aa78c1a09ca552caa515622a840a38aae954b2a94553814915952a960a58145154937c600880051be13d4e1558f529eb313cc2464f5789ee15fa7a7c0ff07a939261738e489b9b3bfc1394bd39b9a097255ccab9177b15446ad4bb39626048455f4b9982322afa56dcadb023e04945ca4adb9766046c5e7411583b2171c08a4ab99e861b1c7a780b9015a103c231810d15722b6c14b819a957302e4231801f002a042c02d805917322b1c08c8ab89733016c5de812517312b6e02d805915b62f4c5dec0ad003e005408d811f052e066c0858bbc9eab0b4c31086ba961b07845864f53889a04f40b44f518afe113c1904ae183d22b8260fcc1f15b607ac61f4f4f8a9a3d2a7a6c44d0afd2ebe02e8059177e2ebc0f58ab09e97017402d82c905293d2627b84949e8f017c02e850509753d1623784b89e8702e405683ac9ddf15dc7774e5182ea39427a0c2311a09165e2cb81d49e7f080c79ec2a9053d3cee0cf8f39847e07526bbc0431aed1636058819a826702c4057858d0a1d0396072814902653cde2aa85909e6b107c09b4f3382f2039c08a4f3185f614e2797c23703b113fe2f7861b09fd3cb61d082fb06ed3cae347867b09b93ca66e282949d630a9c75845d98bb21d9407f88088bb303ec08087a082a317640a84f278a9a356a792c2a70afd3c8e28285530b1d3c862a1855a9e3f13c41c04dd59baa0daa78ec03f00e53c6e23584809e33146c28e8ef69e2f155478ac2c30b25) (q (ReplayFast.packedGroup 6 0x25523eec5510a710e0e4a781bb08d615bc2ac85411a7e343217cc3d50855062e7b783d5030e062c17c88110ace20343ee84eb20420db4347867b206e202c1c1880911fe0ddc1d08f8e87070db440684eb0ace1a3c33d90371016166c334902108d606ec795848309f222847d7880e85f3061c0c582f91196254c04689a306da13c482042f9830e39fc0c5818706da20bc3ef836d1ef615a4347867b206e2334355864305f23cac27c8383204225447d7895485f3267c4cd853b072a0be2466d02106da231c46688c91e56153c27c8835a05612ca417cf7b0fbe20bc419c5690d56190c1c18559129e06ec69f9014905f3dec2b486810d2a231c402c5410aba132c42047df8ad23dec355864312ae233c1c1c08d0705062e7b783d5030e062c3ef8801106e1f9c4028e7f105920162b384f103760f3e1858805106a1aac2cd864f0cd2121c2928469079e20cc1fc8e0e900b159c355859b0c9e19a424385251fe60f3a3efc1871cfe061c7b783d503160db43ef8cfd0ad240bc347867b06da20141c28831105e40dc29d839510560be61bb82f91d7120162b4902f0d1e19ec810836d10061ff440283951e5640dc1bb84f90ffe0bec7f54cfda05e0db43ed8f891e051f7e1ea87df0ad233f41c2882099fb15a4817859b0cd215c430a87fd037640ec67e8fa587963b223efc3d50fb61f8c3f585411f4a1a542af83fd0fbd3e96333901c870b0c2c27486ab0b363f143218669070a082c7c843d585563e920c5c1871cfe061c0c5836d07aa3f2c080836d117e3f6c046864113d241062b3903d8d56190c1c1464183760c2c80d838504ee1904291868e9fb725ec7ecc53b0aa20e541bb8f3185f23cc245fcfcb117e239c478830b0ace1aac32783d30762234a1eac5591f9604040a183d51fb2023481e85670d56190c1c2830b1fb540f608089e903760c2c80d82789fb33f2c4b9897d03763e1e2b38f439e8615c21eacfcb020222fc47388f10616159c355864f07aa0ff4469418b830e062c73fc8ff203d1916347867b206d062e7b7818703150ebe08083850c7e191432585df07a639fc1d7812f0869062e7c3818b1fb215a47bd8101207a02345b3812f086a40fe17c901ea07b15a47bd868f0cf61aac32785710c2a0db481e9037207625d45e08970a07b15a47bd85710c2a40f27ecc1010ad23dec347867b0d56193c2b8861506da40fc7ec88eb11d240dc5e088e4a07f15a47bd868f0cf640841b688bb11862304795903709f222f47d7d02b1fd53e1e7c3818b8afa062a7c3cf7b1f0e04042b485710c2a1aac327903b207202345b3812f086a0ebc7d750398ae2185481c503d92ee40ee0dd8278a073040413c81bb12d13e1e7bd88b90ad21aac32785710c2a040413a8f8720693dee2738f7a91ff00bc00e88fea06f11b427d84dc9fb30c2c781c5691fb1241606f826c813324147d880991e0540a6155813d086a14c42bf501d8f963e427ecc6ab0c860e027e6c2a7057a0a7a7e5cfcb09de13b445f4fcb91ce13c44b94fafa00e0f427bdc4eb09d222ea781c2ab027a3c0a7b7c187072a0ddc0178da98406090c7e54d099a12084a482c02b005a3eba47fc2fb05da3dba450c4cb0f9d061e7ec81870e2b10ac38a471992a611244064715900e1a76224894c8857111422387fa830f0aa4450818709a6062e21582a2830f3a7c34e89951fb21a744038fd90d3a0aa44508da9132e15a40c388f909d21a0434a89050a82157c7bd88fe830f3f641b68187055215a469d829d027e0acc4a684e90d02344c34a8259133221d46d88223098a06fc8148992830f15a41548205053a0acc4a684e90ae21a943408d130c42340434a82d513321c5438c8fcd132235a46d88187031608bc79583930996169280cc66d0cde1854327903504ed1a7674f8fd90d3a20944f081011ffa3fe234ecfd90d3a15a441388290ff6150427490191cd51a7634e82a91fb222846d4891502023fe47bd89069ff33c647fc469d8ad222841b6901d02021a744b689e509d215c434786150cf609d413c8527036213747ad84fb13b91a76080869d0a823fe41fe8569055234ec14e8959025e0acc2748b67206e344a34ec1010ad225bc27485710c2a09d4294869d136d36a613382231b52089a81bc08904b2089a80ec8a11fb20db480e89d513c620944b584ed0ace0c2c08086ab203609d432790358a520f4a80ec2a90ad240cc81a89d7203a25b281ad0330ad240d480c8cfca06b40cc2b482a90ae2040430a8279036208a469d8089025e2d9a819c4e909ce25a2818c4e909ce25d280ec6ab0d1e0c2c321866b070a40747644cfd8ae21aac3408e6b0c2a193c34a851b0a82158467e83cf08fa20c2817c4e909ce1ff2816c64f07a940760d8808904513f1e27d8f2a9783383c1fc8fc691433a7c45082011782407410b848f20570bec80f4bc1a05200b480f4bab97562f040a38b50a05311bc247848d03820bb46988376a04f0f0c09f8434a04706e4757501f872a0dda80ec515072a3802450ce9f1141406e30986150c9e15c429083d29d3f0b24748c5550b2526fe74883d2914307dc1b688a1203e2642450cfd906da26fc4508e8b87f22ef2450c1f71d163f144508815106e20041d88567204922867e2810112d60c2c27683d50c9a193c33586ab0ace147c45084869d1727540fb88210ad2) (ReplayFast.packedGroup 6 0x13a427588b6925324a427484eb117124a64b584f111bd17f68268f65133217f41098d5e8bfb17f44944d5f9f9e21664a684e91329084e45f82130bfb130c2628858842726646d886950c1a17f4462856f055641ac6af8279056603dc14e88a303ee022410948a3887a228c4628f2102de36c40c2869f0c42063443a506f92de0c1449f4f139e2609ca494c929099e21e24c6c56b0ad22632836c4731f0d357e6af8999132613ec4ca506b918a06d443a40cd821603326afc999132624942618690919b27241d98996880310fc6af43fb880223341fd44019302265c200892487f724f41fd89b4a0d337141464f1f9e3e3582833c39f08c5033615580cca0cb020c04282a09e3f0e9c22e46438c863c7a831c0ab033638c2830c2ab006204e47c34fa78556402c09c8fa6881b4184202840d125d41863c584010f553e9e1558dc51f4d417e041808102d903360b480cd02d941762b58569139d39d634f8e74a0b7148c28e8e6a9f4f0b242aa8fa70529416605d845ca0af0a746a98538a0ab1a946ae8d06a0a70bb41bb5051a0a213a427588c2a0a323c4278897c9d6711b427d8eb31da5413e82784e909d62302827c8ef09e225ea826c44f20970aac565504983260b92823c8d909e2259a41dc36f1075411627984d2a08704bc14f43d98a6a0f646ad4f559eaa161a820c2bd1e5140f60da8272a07312e425a902d874a34d2815c2b31fd5409e69481c2a01b0ee48064feb8aa20aac7f549d18ace15ac4e8501d81ee06140b4500b85920a7a7ffc2c9053913f62b584fc9fe711bc2484feb853e0a7409c8d511e5134be0dd8d2e9fbf03ec13c4f018caa196a73fce7f0a2e148c7804dcd9b62343668686950a4e2a9a1bcc51d1b99022e04583789d0713d47414fdb89761ada045c08b089639b41dd84352016407a7e8c1bb0372211a7e3c2450a293ec64e4844112d9212e0dd81b910953ebe22a89b49f4f354414e4f8785460a7c7c1c24d04053cae4b7844113953c8647d844112113c0e4b4844113853bd62a08ef49dbb139c2358edc9deb15144d64edd8a823aee703888a9af315046bc4e8f91c606d444c4e7f9cd6166c28e8fd09af3150c4ef4d0b836a224267dcd3f1d912f06413844912d92abe22487d093d725a422488209317155c7c1495792de1124414494b88960eec47cc04f00960fa2472cd69025e3a3a467c25b1a2522fe4c5844112a1228e4c7844112ad1f7629d87dc8fb7139c3ed408b81160de2450c4e71a163c6a41dd0371af2167a41ac4ef0d0120ce0dd81b9107520160ae82288fd710fc22289628fcf34b478d47e581fe0f423f1c61519f5168e3f189d113da25f44f5894b07663ffc2d18f208fc710fc4e3461f8cd2187a3edc46b0372120a37ac12f03ee0a8a341c5431cd5167e27d85470b0913f61d98ee4886311544d743cf887e11144b043af887e272a1c2c3fd136d06ce07f8ff8830f06ec80a40998a5a14bc259408b9d3e022c4ca818709ea02640458807036615a40c384f5011613cc272836d070a0f3c1d784f512aa10c441788f8886315a443281bb09ca096c77a869d0ae10f3e27984f506da233c45984491e5639fc27c8834870b231c2b483af129d06ce045818709e613941c281b2875f1124046903c870b0db434e88328367139427a84f3036615a446788b308921a0434a880483670db44a788c7089220ca0c5c1f71ccd022e74f818709e613d4272836d0132022c0c58837105a1f9c4008567037611141e7418b89e613d4272844713aa04040d981bb03163e1c4be418b8202111c0c541b38202111c45f408b86da15a404581b3088a0e140c384f309ea02641d781b3088a139445043af8366022c0c384e5075d0f56330862e875f0234222856906da40f20d9c08b030e13d404c81b309e61ff40dd856909ca0ebc13c8615085615c21d7c0ff0ec106ce045818709e6139422385692071022e0d9808b030e13941b683ae876b40b433643af86161114781408b8366061c27a809901162abc2bd85790ae613943ed8101088e15a4813836d1f8a1aac0fb85dd054604bc0a78431114606243bb41b3830e13d404c808b0ad213cc27287e3117611142cd8d570d56193c08083d5178223a2045c4f30d0613d4272836d11ca3b7404587e51f4e1faa045c30b088a13d42bc84e506da04041d7808b1f5e0c2c22285691e561a3c7e286ab09fa13ec335864f0dea3e441e981b31d760ed41db859e9f5f13d42728fae905f3ac415e8551052e20ba7d7c4450ad21a3c3358f910372213276ec4f5117a230c3ed84fb088e3caa472c56909e613d427288bb11d63b744724fa7a06e19fc334901c9dbb111432244318aae021c7e68eb108623ec476e8eb9006102662bc80991f4d20d62ab9021106939de0c28e769f130fe47934f6f88da13ec7ef4ef58c42180430a82d7042a052c13c4e7f918e3f1c4644d3f9dfe09e267ec55111ff104c6ad48cd87fa101c49747df8fbe1aaa450c7cb038a176445043cd8abe1a54333860d1d920f3413c48a184f218542b88109143520be6a8828e901b3fd413b47df8c9e3be238ccef51df1190613c82750a5214741e9847d0ab90f560808447200e3fe21c1c53b1e49061e74f818685f315342c7418b811a19020c3cf6f07aa062c17c8807030e39fc0c581871ede0be4224895711660f5438c83831fb2)))) (q (q (ReplayFast.packedGroup 6 0x110482a437986f2120a0fcc4e703f211ac21185411c0e061c0c58edd11061504273846b1c0e0ee422a8d1110d1108e0c3818b05563e9c37a43c788ea3e020fcc0cd030e062c4e489b507723e9c0fc43af87721aac2c4865f0566410c2114187830e237c0dd84ef19f61aec4f185411b9a132c44a41878abe061c23584e719f61aec45b85411c0e0ebc1e3843f108e139c2b481bb0b36355c3348656878f139c2358eba830f157c23584e719f6061c2a08e0710ea139c2b48e6b087e0f1a1d7ce0710e9061e2af8cfb0d76266447183af030d157e2af8d69827a3f322afc6bb19f6157c76588b709ce11ac6b448b789ce15a44cc88e3075e166c6ab8669116d3b2e67d86bb09ce157c7908eca878f261c46b81bb078d3c86273846b0a82381c7e88875078e3f0a765c8e3075e20ba2afc6bb08d6139c67d82ab027a0a7c15182b303ee157c1c28d698a82381c447cd6910e90e161c289988abf113444785410abd223e4718917136e06ec2a2888e9ad3102c3b948e588aa23926a2c4050f8121c6277887091cb1a5434986591a022394211455f8abe1a54349867d1a02399c6b4836d08a610da447cecb203a403a438c1bb0b36162e3348d5704f209cc07b85271f960fa20c5c13d05560a7c29f83bb1cda1c642c58eda830f061c26582ab111e062c4384cfb819a06844eb80cd19f63514764c44512d9351606688e1037627844778cfb1d3a25b2477c4ef09ce23ba67dc0cd132d232e2228968916f13bc0dd903b1f4a39d2417c1bb1ce90f362828f231c5214521e4c4bd0996224a1e3c3cd078e0f2467d46bb8556402c09e88be8caf3b241e582788cab13bc27388ca8a93102c1fe87aa87ef14346aa904901790b4e18583091239033641781a105a6275446e84eb0ad2243c4b488b7019a270c220889104b640ac68942d3905e0b4c46f905109de271c4b58441116e278c4d98feb05661622169c82f05a50ebe1d7899885a7351427382ab116e15447f582b31e421bd479582d3088222e44ac81bb0a920ee422a86570d6e1ae435d860d0caa18841fb879485a7351415588b70aa23fac1598f2b079e139c79088d70376158c445905b04b63b2430f82d29e571bd427385690d4a1a3c68086790cd63acc795858911a225640dd8f911d9226041838563125d3cae46b8961138a06ec7c88e0f1d92261c207905a8deb139c2b489cb136e3cac4b783b90d4a0dbc6ae86f49e433c8482e504786de40321fbc2d504f2411c08c83f68deb109437a8fc4a0bb245c4848589120d416e4b0830712693c7e4348441111539ee78f8fc89a8b04f415590511a8a39ea828c8b7019939ee155813d089a1c641dd8e7b1f0d411e09382789feb166c307864b1fe93f2e17f84869ddb11ac26f40cd819a1c6276dcedb1f0d1c66226813d0e323a323f3c5690fcd03361dd80cc88031a3c2358eec844b017c112418b86de0c2c7b984010c9a04bc33d818b05453dee7bd8fca9d3b15a46968f909cf7006c0158e7a8cbb3a7432e5037808a042a7fec04f0385340e2af8d030b0d3fc627c845305f13c4e30e818c9d2b0e7c6b24e8f9aba108a73dc10b02d127b62b5856912cd033609e844d055603324e8cd51119b09ec14e4719a0ce10e2321c0ff0e31068632188b7034103361e18f870036033245bc2c91fd5190e32182ab13a1190e09e898d025e06848268929079e15c42cd86ab0c2a192c32f8643116e15446ad83f9119a235c44587b5036a03fc13c48cd8766341c1e880ff0f2922de4c3894d1a0e0ee44c04643931a0f3c49486ab0cbe26544e389e307663a3a2fbc0b108c506862fb81a08bfb159c2b489ec8bef11348254213873e0dda0d0c1a1119907e64b689e51f5e34420d0c2130bf9004e0d080130bee07e22fed04d079e22dc4c6904d130e190c4d24407881606ca109c213080e22fc2fe46438a8a39ea2fed04d079e15ac49486ab0cbe190c1d982ab1e260dbc683812f054607dc74a85270bf9357e2798f5a8bfb0aac7c3801b0c1e03dc6af85fc9e2725bc7e18ecd87fa2562321c64313c53a3e7f884228c8741341e789291ffa3f0a203d04d116615ac1e782ab129a1aac352859b0cbe19e46ab84071332402c7ff812f03ee190a203d04d132a0dbc38d8717055640dc4c984f31eca3d6c18d8313036241846a4812f2006341a1e7c3cf080d36ee17f895389e61252459c8b309e213a446548b392a613ac4594d5f8af205a2109c213119905a60b48dbb02d923367d8904f20ba1aac32f904d055625b446689c913c2341c09789d189e617f2109c9d10425351e00d802f064127467e68eb1057a0aac29e84f31e4a06bc0ab8ecd05c9084e45f8212931b15ac2b489c6917f0b2474f8f371147142c22e4643880e26344a68987132a21641b78faa842713cc1094407929a11044c34213842641346af9051080d17f68368d47091d168e29e85fc842741342d182ff09fa084c4a688c5130e265442c836f0c861aaa109c5a3209a14f41098e93124a130c45f85fd88de3ada109d04d0556084c1908049009a228a109d04d0a7a0bc42ab821289fb15a44e84407879e24fc4e5906f080e13f22d1c5fd209a3d942d18d5f1d1d39d673a861520b609ca747c899099e24fa6afc3cf12520fec7e145a3879e357c82885a30ad215c434086150d2a3a3c7894d5f879e24a47e748b7a08e) (q (ReplayFast.packedGroup 6 0x314a622cc4503da31d245bc54109de22da714c53f089615fa17cc2f91c523582842c5790afa089a734c44f1cd1420e0238d9c87c701341f14efd87723bf2022c0451b39420622783e8a0ff02141279042a0fb06741014fad87223eb283dc0c100d141e60fb812f0541303e1cb833c96d30c1c7bb4b5d96ba05240a28b6896bb2d740a58c0e97472e8c5a34bbb803a01c25d3cb4b174e051c5dd4ba3976e051c5d14343968a2cec5a38391033e0b9c1a1905297532efc5a78147175141de0a5814918291bbe37781bb0e3d41c601c907097e307cc0354bb3976604ac08f8bf0a0eb077c14181ac9737047c5cd5073883a0502838c1ed00c941be0f5849d0b2d0cde1ab8336a0d70064835506d8c121ab27bac04f00620c547ba506b805a0c8a721c0d91c8541a602081c903863cee27b848c807f00fc085439d873a0bcc19f467789363cec2f7867709a14176731832d1f2700340088d049a1b245c41481890f81059e27a816686f3343428c83789a1b34342ae4f8581922f4c0344f75809e072a7a5c46f1abe3d946b7804f2072076c0e14e898a6e10d421c82fb042539a61de83e29c330a9c82182e49b9f0ab46e74b7f809e2dfa696c4f51e492ebe02d829f01de00c25c9c2311f2525ee4f384ed12f52ae60ff81868b7701442dd4ab5810a020411086de9247036402c8df48ea7021412580bc8e9b0e24174832a8e8f0d5c70f418f82ee063a3a1c1811c311cfe2258f848e4f11342694717819201a22edc5db029d1c1e29a813d1d1a0aac7344701827a1b86155829e8d8f3a0c0c3459f862e3d6208dcd2d1eed046608d811915b902de37080ad00ba016c00f8015016e1d3455c8cdf0e021c9c2a585510ac61b1c0cd8717021603fc5d787070b3e2e4a383c05f00b20fcc08f8ab48b3f016c02c8b9b03d62ab205bcf4b016d02e627a82670a2902de38389230e86150c2ae86931a021d4c05c80b700be016c39387470a1e13ec2cf8c0907e633ca383ccdf20d21c04265905d0aa61cfc38b875308de3d647ba872705fe1c1c74484450d2a19246a6506980be017425b855309f21d4c34882b300ba016c830c55705293d9e27b8f6709254176265873f20b713cc82ac3171e1d137627384dc9ddb139c776469d888e1a7278dc4e71e35238e22688e2843f13dc10f4eab88963aaa6c8c0531b21392e0ba8e4aa0a7127c6b88f38a0a311042cd504d807e01c2825c4f3079a35aa821c0dd1b553a062858e809da309247684feb858a02f2589cbc31626046c5f84fcb8106021c21c4fc384fe14e27c6c53501e9365623883150919352e7e18494895b12b429c4c77924a111448e46c18aae12e2190c58d1b29087e23981bf091d0336826818709e603347ad81c11eca14f47498eb90641033682584f31fd6061c63b81c100e606fc10f82b1019a418c279848d08e23e347e5815b02ae1b0263bc953043f061c20d80cd0532087c2798d4b038201cc1908feb05d63b841fd8c771626334466281eb069a127442f4d4b9a962ac414c82b1045208ac7718d4b208636e40b25043853641a281dc4731cb93f2e01881391f1932160188139053d319e6338b2d03c632125ccc2850a712b6e56d8ad317322aca764c39520a5322e041808505453146764899698932664222896e96ff021c7e54b7989e63faa5b9cb7319162dfc1058c5096e72dcc103820d16f12dce5b98209189140ae71e8436a03b0104039500f815602cc13648e38276238a803c463086d2c9605d8b24a007010c0394feb9e423f6e7b885148d83106c02d8cdf07f61b027d3c939098a216a72ec4f3091d2c96058826c819b13cc29e8f25164a064c2798fa7019932060158e5c964b0abc0668267057a0b9256ccc81164a079c65946c195b21b02066c43d01993f4e027848c9f970bb40184ad995b22eec55b811f172d2f46133822a95b32b64562812517a12b6608c811b15b13f0e1908471091d3efe4948fc29f4f099c7904e8f9b8a0a4a65bcfaf1391327e12881de843f087c74784f31f4e011c0e184730919320e12a850e96572cac64f8cb70d5e320a10fc0931d1e13cc10f84949f4f3a3c4a949a3889a0f0c09d89a31a63084c21c49a3889a268c21a8377027634c210fc21f1e413e967ed85869f230a4c07885389d1f3a3c7c0c0491b393dc605780b10a1d3d461cc83ac9d1f3a3c10f809309e63c82795c25303bd3c861d6839b0a29340e2a08d029d9715047b8400380aa000a747c0491d1d3aee4b7836f13953a3e15884f30a7a123c2388f5099532c5465481e718f1381e1dc845507e9373622783bd0062040c1f24cfb930211544c34c6f8f6a2c1622a87aa9563013408540ed81da14e246fc8df18de07ac58249a3889a10ca491c6e1098a1d0a471c3c30869237e0f481f315e1232e7e98ab0916f06ec6e644dd88d6137237ac5670ad2268a0d0c30b0341137e30a9002875f3a3c35241a18612248a0c5c2cb0a1a16420c3c1a1030e03341d7818b1e050ebe0c381a1019a232c4c840cd830e06844ea856911ba13ac15580cd0316270c26f89d9135e11541d7465f8f7210144d744df819a062c45f40cd89be061c0d080cd0caf275c2afd0071321137e0c381a113aa15a446e84eb019a275c7df89ae83f311b426f418783f2237c27781870316271c4c682ab13663e9c4f18455075e11044b544238ad2) (ReplayFast.packedGroup 6 0x183a366c01d1c351b2e29e853f063d1b0e11d8ec08d7b1af462c8c7903c62c5235ec6bd03d6079457146bd988607c457846ab8ece03fc40546a191be32a234ec1e503d62baa341c77310a206243e845b388c2030c05e42dd81ba0b740cd40e595d216cc35080e48c8320cc42945b395d207bc0f881e515dd044627688aa81cf13b4340403581ce047c0638035028e16cc04782051bb604422d9c5b30b8a360a307c0d700e9136608090350c1d10ae00b80270d39108e274842286e71c6c1fe872a84db020c15240b586de3f12014c373005202d437241658e0a1b5422086ce816b02040418ef304da05942154029805202d400b80250286041c1b984d91de61ce46f9874a89b3021c040808317721bec609814b16c100a6014837309b219041558e308c831af420286d289b302d477983730052020404184d90c82059436a86dd0d9e15ac2748e750d0606c46af86da8c830dcc0148025002e03dc08386df0c8113661b98081010613640b286df01ee00a4320c5651cfd136601486d909961b3205ac3730052020401280170106042c0b286c3016a1af4368840b1ff102d600b8025021602d41b9808101060594361802916b61bec37c86cb0e9615a426c86810d56166c34a864f1aae190413c86c50ddd1be604183730102005c012810b02ca1b0c5d380290ab2105205ac6f900520dcc00b80250216020404181650d861d2c05a86bd08161b4205ac6fb16b602d40598081010615a426d84d91756166c6ab82790362357c0e5850e8df7021c040808317722e9237cc3730102020c00b80250216059436180290df21c8438184e91cfd1be67fc80288ddb03ec73f46cb8d96102c38f43738156066c1b981948dcb1c2c22087388d3b070c6af45658df21bb2014c0290ea109b67798025002e042a061c0b5010e020c8034029818602d4014833f016a00a4061826d1a6910ae34e842b0da109b6061835d1c1d030e06187510dca15442a5826d0ac91bde7538b9c82932d946058149175909b63628085010609b413d82a48de702d4375cef308b909b605980ab002e009c13681c30d4307ac0f981f118810dce60681868187030c1b986a109e602d40428083054a072c64185148dcf127459146df856238c2362c085010634ea350c0b30156021404186a11a7609b2350c0831f990dce06183730a223e3a1b9cd5f06e63bc231dcea5170518e65af8ba286e7020404284f706e517d627a83738552089a1b8cb3908fa2d12061cdad0185072e042808305920a92061c0c3155602cc00b8085004e020c69d81cb06e212741b986f30dce077c56f43739556127400b80270396030c26080b3004e077c36f81bb15bd0dc600b8027010a020c69d81cb1d6202cc05587570dee06ec0ef86eb04da03965708ade8187155c1b8837301ca2b4415986a1092e2aac05980ab002e0214013808309fa18e42a58565039238b413d8d3b04da030c31d83f30e5e1cb436286fb0da61c942738189088617d231dc08700ee020c5938acf15ce2bdc585838902f23d0231cc0870e7a1d7439883f3164e0dbc388437195a2021c0418371087614d429b84b904f615943a840e58d4202d423180e486e71a8456643718d422b92072c0e5004a3712072caab158e021c56182e901062af41c7841f01022a8c24b80e506e60dc41bf8afd1c3a2b02072c17d071e18e431d8d9f1b120ccc19680e507da0d145568ac51bba2b0257ec54f010e2b0c0408aa30052005c1bf8ac10646158c1924ae5816a118a568c083010a0a92554c08501062aa2350c6a11ad52aa615382a08d432b94784875d010e021457e8b110a0a136c58b40c58d4237bc79a40c38102030c5548d731da9030e06280c31ae62b42572c50504f612da555caab0ea12b3605a84649557020c5668081155602cc0558017010a009c2a581c915ca3b441108f7d1b7208a456b82b1028e1b640dc86cc9da3020455580851602082c80786df03de2c2270ec029002e1c44192836f1de61cf26e0c4cb03723f9c6d84d8789ea134a685c44f055e2b2a450c56909d21124340451d9e362284337851d1fad2a9e2b789ff89963b424fcc7f1088624224fac4f7063a3f52068c22901a236124f9c3a50b9d27be33387a7954e149c2424771885e11722dacfd11a16237212fcd87110505562938272824f14f429f8991037221d207ec7ab0ee203f4205853f130103f6094812701ee1e9c07f80fd1c3a055412f42db9c0a072212fc5750aee27d40b74155859e14fc29d853d133e21f40dc8577211e27f44fb82db05be27fc12f81551b8227cc83c89f884bf27ec119853d0a7e14ec4cf887d037227dc0e28205028627bc062808f04be16d2847cdff149d387629d8299146638744fe47a781fe1e9a4fac03d13e942262779088a0bf0d5c546498388d22e7a3f3c4e70fcd203e4138101132d1e9e29d853f0f4e03ec407487388161eea3d8c0f70aea15dc29f905f0d851dc643987b10ee121ce29d853f130626123d8c53d0a7621cc07f87b090e7132c4d747718a7614fc3b8887308162222846c5092085422e2848514930714f429f8983099621ca7e5cfcb08b931be63787c0a0af391c82b4e378a7e0ac471b4f9185263e446e2508983760de2843c2011a753b460dc837898eb02dc8254c4589ee123a586c3a71da12ba66228b0d15d1311662281e703c6))) (q (ReplayFast.packedGroup 6 0x8de59d801f047e2d441cd82368e3f06040be871e8ecf371459943d5847e0fcc24f87668573160459b817301562cfc08f8b4104f62d0c1ea82b9169d1c465a1817f166605ec388471783ce1c5a4a0c0f11731248e1d282490e7a1ce2481c2491b55019e063812b00cd237e06c8074918704845a5489b83d62d3a442c34106ce2d3c6eb8b448df307ac11f86f890db12bc1ae8c0e8197032c0648b3700662a8242fc23504c1214e1c8838d168e2d24405c35d1a4d0cc61f98330801b003459e8333092e3b8a15cc0c705a207cc6ba82b88f4b144459f411580be00a405e8ebf045a09441238b3d16762cfc0d1811503aa17bc30d8e2309b640845a447058752378a36dcd1f1541169601483d507e30ba45a143d58466090459f8b5101be0e6c6f140338db616945a38033169e390c5a58d17168a0b9c5a08dff1a420dc400d828116660fc43828f2b07aa2d42382cff311091b6e5a78dff0e0a2ce2312c25313e50d261af8bbb1a310cbe1af8624861f37a42f7863107e20cba019cb3b169e03541878b5100662cfc6fe80751a3e2ce41a0804303ca0d22019c033168e2d3c0f480d500ea37fc1a0835b0cef2ce41a4c3710ced0c3e59d8b4f01aa1b6c59f8033168e1e9403a8dff06b60dc44a9822080672d3c0f48e431696345c5a282e70692127411880d51a3e37fc0198b3906e2067c18747a986820d4419c82eb16891e961d280d500b202147cf41158052127424d8b471b962d42005c009001604523b3c1d90b8e3cca0bac17302e90a1e1438b32845f08bc103825c82eb2ccc0ba8287850e2d0a3aecb49073a2d1a3abc27d16811d2e1748b3a8e7b00a45a7473980b2035c05e423980fa08e46d04237846208dc59f8de716791cc61798d148e5f0bc475e472d80ba281c8388065167200cc0d2803b00620bc45a2472b96821c861408b328e3f2ccc388cfb716691c2e24e8b4e84432cf459c8b3f0442081c0f788488e0b07bc381cb3f0db737c45a0445985022d021eac499168a0dc41a28eb507aa1342174c27b1681073e6938b46833b01f47b0406f81b201bc1a085bc80df01bc0658dff166d01be5a7823f0722127c12b81cf0d0e140c30380d900b2096482e8261056a2d0c22c819d169a414c1cc82e91d7e01bc5a4425783d22d3a0e7c49f0722367c6d3832d00223ce2037cb3f167a08dc0378aa101923eb41a38ec9168901be1ca8b3f167a08dc0d1849f03aa17bc27c81cf010e016406c8041169e01bc12b80bc80df18c424f83910db62d343818b3700de2d2c1f6834906611c0e06581770e051b6e11781a3093a07a40ea85ef0c360e441cc86da88b308c40f4849b033a07542f7863107261c0c281817708b22cdc1988b470b4b0d7c7de419d893607a40148231033a002c00281a3167a093410182050536097459a86071b4601a45508705169a0e4c0be85a48e0b09344914703893607a42d2807d00f62cf414d8b348b4b08c402a8d050b4a06740d182051f062cf237cc49b00021be237dc18302f62d342178b34800300040058d7c8ddf017c5a780290a12394a36ecb331d8e360236dc49f0dab38e428146d187223cb45a846cf969e07946fe8b388d9b02f4365c3991c5d1a6627784ed11851a1620589908b6330945698123179d097e48181010fe5023e3b587a8802b097c00a826904ce023c367835d0d99023e288808f002a14bc296826904c6099c25981df00361b3a12fc25f04ce16c429f803f0d31023e00a82670da6023c13482670d0a390c34cc53b053237f436f8a790dba29122d8c01504ce1b4a047c52d052614ec1338298802b14ec1338299011e005412f853f04ce40dc36f86dd0b5329e4192c53b0a7e1052047c6cb002a00e429d853f04ce081434c8299064a030453d81f120f616a42d8808f0286042436f86ef025229e234cc6cb0a7614fc1348267040a0a64192869902861b4408486de8da3283c34c814302960664519401584ce35cc00a43258a760a64507401584c6099c00a80c7018228bc3d28a088043013c19240158a2214bc2968015096a12cc02e83970db5005636585110a7a14ec131801500ba3b840ef8a4f14a200bc382833b1492126438540158df61b2c288826304ce1c0c3d282170da21b543828021002a393a36ac33b0daa2a3454f8a5b14ca2a4c17383910d46127c6b846d58a7a14ec36a870b9292217c26589408e0b0ea436d47038a7a14fc5278a511482291c24d81eb113621e4185886c8df71b2c288853d0a5e14b429f8263063e0d5c25986fb03be3f845278a511492290411f81eb1f591bee29e853f0036381237cc23f03d616da36dc53d0aee09a427a8d8f1bca0204775425f84be03ac2ba85770a7e09a4133819b021205ac10c8e2c84bf1b6c133853b05321b7c29e8f97148a097c53c86ef84ce14ec14c86cb14f607c437781251ae628ca377c53d0eea1dbc23e836314e91b7e29d8299143d097e133825e8dbb049c07e425f8a7a3e5c29d825f024e401236dc01904d2099c36741278a7a14ec09383fd13ae06e444b425f8a7a03f412f8a188db30e9419f46d58daa126c24e8a948dab297424c8a568d9f347c36946cb8d9e1b543658a8d150e0d241a68a891c862802365c3410d951b561a082690c491b3e29d826705321b3c1a88a7a8d9f099c36786d38a760a644fe46d1805e007477746cf8682) (q (ReplayFast.packedGroup 6 0x5f45a383f301522cd406280e100e6362c03e829b167901ce0158072801b002c59d802b001a032c59f824500e703d424b81de801b2d0c006817d168e038402a8b3303020fcc0628d8b02262d4414885550b061cd2006c17d168e038402a8b330e86172c31885c500162cec0c083f300a603140398d8b04720032039c0a9166a03cc50380cb167e091483a849701e9002e0398b3f02fa2d1c0998b51093e04dc02a8b3303020fcc06280e101ea002c6c5413782fa2d1c02a8b3301c2090c59e850f0e8504ce0398b3f00aa2ccc0c0817d168e0fcc06280e1049225246c5811381522cd4016807f02662d22039c055166606040be8b4707e6014c06280e10032032c09b8aa100662cdc0af81130b8204843188b4b110a01ca0afc07d02be2cf2098c49f04ae04c20afc0a9166a05f45a380551666038414d8b430e8617e4728413781960154599818102fa2d1c1f980c503ce1c2c0984133874204fc1be41319cc63e4c19940a9826604c40548055025e3e340be8b47026e0e245a486d1097104de03d80a916760154599817902662cfc0658131092e031412b859c826704dc5a8801f004a09246f6813707362d42098cb3f02be02a459d80551666007c0128171167e04c45a180cb026e2d4402a8b3302f201ec0be8b47018a038400f80251b160fcc5a681331a4904c60af80cb01522cec09880551666007c0128171870e02f406c80dd15421a2c59b415f819604dc5a880a916760154599817902fa2d1c06280e1005a02ec12a824f16862cf40b88a0102bd04de09b8b3f0196067a09bc237017605f45a380a916760154599817901c2090c59e81a307aa1a8c5a685e70ba238fc09b419f82fa2d1c1c88055166605e4062807b00a6170431885bf1af602a459d849f01c236442ce81d904ae00440cf8b3f065a2ce41a080631a3a2a8211bc17d168e0e440548b3b093e0154599817900f60314070801f004a03d46c5859d07e6095c5a68df7167d03d60be8b4700aa2ccc070801f004a02fc05e8399072a2d343168b48815300ac05480f501963de459f40f5825e03d411b824b04a2091459e8b4302be2cfa11bc0a9046d03d60be8b4700aa2ccc00f8025070e0e441c78b51169a094c8218df7017a036407a8aa107860ae470140a985d202a45a7413180aa2ccc03d817901c2031402985bf0c3216e42e88e4b056e04c459b82cf1a79057e02a8b3300f605e407080c500a616fc30c85b90ba238ac70981431c960b3c0cb8b3681532d0c097817d168e0154599801f004a0fc4129894901520e1c05e80dd0482036459b85a71542170c0af40a980aa05f409783f104a625242538b3302f201ec5a38053018a038450385bf015218646998743169a0e9c15d858108ca0f0c75b43f19f1a12cc29b80f4867f047c59b417d872e00b469a805506820cfc69985ad06be2a842588b3f07e23b1c1ac817d16890fc60658bf1169d0d861ae83571d8e2d3c6e48b4483a7079c38b800503a50cfe02a8b330b6e2d0c1b080a5030205cc0bc84b1169a2cdc59a8b3f006603cc55083f11676079c062802d140e0cfc24b8e3b03ae2d442f7861b0da90fc612883f086c3015459980e106c116de02a8b3301c205fc1b0cd9b06c22a841ae8ec6800307ac000859c86c300cc1b088c3166d12c602a8b3301c200b42588249048a091c1218b5116762d0c59e8d3506ba2d3c24d8f2f1af60d7c2e48aa11d8e3912287c5c71e5d12c6012868c87e30154599802b140e06040bc8b4d166a39541f881de88b32a840bece4d169d05c62eb86190bf6174c6d381a31f72074c12d8e1280ab00b40b88b5102fa1b64258817116a2094c59d8055049e2cf400c80af04922cfc04fcde903ce1b6a02ac4b102e22d441298b3b00aa03bc59a8249167e032c04f80bb00f60314070802d0bce369c2e88a011b4105f6258817116a2094c59d824f167a068c1248b3f019609545a180bb01de2cd407880c5140e125c71d8b47169e07a450485ed03a905c62588171167e03bc1238243054905c60b88459167505c612b80cb013e12c40778b3500f603140b88b4d072605f4550875d00662cdc02a80cb0b7e18240ce8b3d049a1ab45a144d18df22d3a0b8c0cb018a00b400c802b02e20e441c6850f168e2d2424b8e1b0e8e1cc41a08b4515422d3c72686770b5e1824330825d1bc213420b8c0550196027c25880ef166a01ec06285bf0c1235ec0b88b4302fa2a8401986ad166d05f604f80ef166a01ec06284b1017600b40be8b47093e16720bec33f1a6a125c1a085b682e302ec057824d167a068c79c8757168d027e25880bb015e03bc59a80c5003e009404f80a502fa05c40bd8b4d166e2d0c69280331f7609445a88aa1167e2cec0f38757168e3eb41a08f508eaf04545a747398e722d3a258c4b10eae2d0a504c17b018a0384016819d140304dc1c4841d06fa2d2239cc1e903d62cfc39c8aa08db31b645a34949803e009405f8daa8ebb126c5a7450f87220e343ae44b181de0acc015894887e312a425885388483037406f80d9166e2cfc550811f069a2fc211bc02b03bd031611b80c516a209041f840c5873608b411b802b140e03140ef84ad894e12b2062c02d046e08b4070802b01e20f0c0798b3306fa2cd45a4850f092e12bc5a389f3018a38545a649f39e7a3544152450f8a1e0b244a4cf3f0549) (ReplayFast.packedGroup 6 0x4683f80230425003e00f800100362a840198039045a094c5a8824b167a09445a180530176032c00780110c061ab41308b37059e35ca008c07d0196006c55080510be6188c31a86630a02060c0bd8581169a2cd423081fd1efe107400886a91691003e116825316a2092c59e82511686014c00d8aa101960e441c68393168e2d245a68357169e2d1472685a70b5e18243568261166e0b3c6b18143001e05c2029c01b1542032c1a0807d00a2136c5a48ec9168a00ec03485a716820a04599817f0cc60e448108b468067007c1258b3d04a62d4400080cb00362a845a781f300662ce40fd822f09b6181c5a48da31d9239345a240338002007c5a7801b154207cc11680bb00ba032c00581a500662dfc5a28e4d0b5e182412e82051ade0dda019c1a50002006c55081f3003e092c59e825316a208b405d80b300ba002c5a484db00a639345a2804f00620bac5a3834d10c1007e02e8d93169200cc00f8b46807307cc5a7403380ba0e5c019401f80ba007c5a6839900671cf405e401f80ba2d3c000801b154200a405e839b16a2126411a871f0d69000659f8b4f00362a840148001092e016400f8b3b02763b840368b3900720e5c5a38499069a2d4403483a1074e169c5a48b4d0bd61d345a083f30e41007e0008029093612745a88b4704920892000c01b1542000402e8b3b03d61ba400d8aa10002017459d81eb00b6155c149805b1666006c55080330d7d0006014801b1542002c503800103d607c459d8b391682378c0d28283070e01543978b45072e2d1c72481131be22cda000c01f16a200a400d8aa102ea057c59d84b7047e05e46f280bd167a027c123807d0bca2d0c6d386270b4e05f4035807316663b1c0bf8853000105f600d8aa106a20d4c5a28b4b1f3a214c76b8b4c82bf00a46f1838702fa2d1c1ca83990b4a2d245a6801b154201fc1a6815f00aa18aa0bec24500521a320bac02902fa2cec09d82451dc22ce4036818102e9067e0d681de8303006c550834d00720e1c72b80691692169c1cf85eb169a0cc4395417d803e2d4400d8aa1047e05e46f28b3d013e179431385a702fa2d1c1c8806e82fb006c55087a900362a840358069007601cc5a28ec705d60d6419c4179847e00a400d8aa101760e1c036806f02eb1a345a3406f869a165a036c01b013d007e014801e80b3006c55081eb03e22cec7708b38806737c419f401b80b22d3c014806f16a2006c06c8033167e092428380bc8067036400d849702ea2d1c0378b51169e00a402c800b0736345c05e8b4504a6093c1a28b3b167a390c0f48b4b061e1d9a00dc0d9169e006c0378b5100520164019801f167d00ce59d806f16a22d3c01480591b562d3c0f48175168e12740378b5100662cdc1278255167a2d0c0bc85e4803701bc5a88f2b003601b20bac0d900de2d444918b3f074a2d3c0148033166e016405e822d04a6093c12a8b3b167a2d0c0f481a302ea125c0ea81799b4e181c356406f969e01bc24b8499168e05d606c834880df2d3c0bc8d171c862d2c0ba8b3b00de2ce40f2834280df05e45a38391169e345c5a2834505ce0cb43178d7b11be05d459d80d900b201bc59f817d167a1b3c2f2417d875237920bac17d0e8a237c0bc8b4707222d3c68b8b45068a0b9c196863101b2015c0148033166e3b8c59e823b02ea17040658705167d05f60bc8b4f09f200a402c800b096e05f402081a5006211d42ab84b282fb13e40bc84b711be345c06c80591fe605f41d4875282fb2d3c68b837111be03640148705044105e606c832e82e304dc59a415f8302060c143413b81be378a099cb3f05d22d0c136811302ea032c0058e510c2e18646d18d970e5a0a2c5994113823e1caa07ac2311b46369c0e940c5966605fc36e40a986c60eb204fc055154101ce0058dc480ab031c59b80cb0e05014e02e8753167a16bc30485a70c6a014401480bd1bc6094c1288b3f16a22d0c06581f3071a398442f82b50d85007e06f8902801b2cdc550801f001a1e9200fc73d003e09246fb400d80ba003200fcb3715422cfc00f8387017a1a2c59d82b9070e118a00fc253001b1a2c59d400b805a05f45a380a9166a002c1c3838f0712027c5a6400b80e62cec0058b4d02fa2d1c00f80cb001a2cfc05d8249048611745a88b3d093e3cbc31b815e803f0154599800b169a02a459a801f004a014c0b9817f166e2d0c72980af0176118c22e82c502760662029c17d168e01cc59d800b169a014c07a8b5102260e9c38580c500e62cec01287390b3903d602980731676002c5a680a9166a05f45a380c5003e127c099859d04ae382459f405380162d340548b35005a02ec029807f013f03d45a4405382e22cfc0578073167601545998053018a00646d08da702f22d44127809f167905e60be8b47018a127c12b81d682e301cc59d817d168e01545998053018a09241218b51167a127c03e81cd1e5d01ce0058b4d00e6092c59e825316a201f40628245167e032c02a8b3300a609445a1817f0b8218f482c815f81522cd40be8b47083a10bc3538b48826f0e7c3b8413380162d340548b35005a01fc5a4839f01eb10bc1be407380162d3400680a9166a015459980c501c2007c0128e5307322cdc05e817301b22a8408f845d085e2d2403f8d8c801b007c01280bf1be9002e0058b3b001a094402a8b330302))))) (q (q (q (ReplayFast.packedGroup 6 0x38da0ecc5351e2a10b47da41d783be3b84239848e83a73e6430f818c839f0b2c15041cd8a7a3d5a0d6c94b1bd505a6155844d027a05a20d5cd3f1d5d068e148829304a2067a0bac1750b2506760d68f2a831f06e40bec68f0ae219ac30a817c830313bc0dd866702ff18340bec155090505ee27d81f880133554004417585c60b84586859082e705cc0ba886a82f30bdc69a41759dbe05cc182885c82e73e2c76f41718d56040407d87a282db0d3c0c78da500cd011e025804702d904de2cd851f090104ce7008c83053904c627684e913d104764db896f023a04c44f2840f127d04c64f1844b07ae10f41fc853f068204c4099841913960d041b783b913be0ca409b8425025e15447e687dd1a1a065c07a8c3102bf0bdc19d41378652196c319889900c6131c1aa413387f21edc63787c907723bf478083f48263278c1ee844b087a15e42748f0f1d762764183838108d618fc3348b69099a226208ec9e3089620a408e896f18de1edc6fc87b2823b25bc274843d07f21bb208ac8630996251a089ccb713c902a60dc80a904f103d617d837a81c7139c20040cb8196322463581e31661032e34e8afb03e2311a062cfcd1d620af40778ee3052902fe1858f7680df3bd42a285430e4626a4392806f2096269a037c54500de27fc27389aa815b062470b40a99dfe1212051cfb7013f354483040739ec60a72037c545110101b6016801d020d016e1ff805b0816260202fc873132500160028b8116ea081c5bd405d8af60b8202dc3ff1369015602a87be80b32c4c02c8b9502522afa02cc123023a2aca02ac5490f3d00ce02e803280a72ecc2d8403989e202342248d088047083c6e18272803f13dc249401b87722392008c4f901710036299828e8017095405e4009855e0b92002c005191a082c6294005841a082462540039b3a007480f4001800a2cfc0008233168608c43a540018006002459d80731666000400d8aa101ba037c59b868b167d002605280731666000405f801b1542002459c80dd01be2cdc59f811f03da01646cb813301c6182400080df167e037459b86ad05362d0a004c001015e002c5a38b4f00120694039801b1542077c2578b5110a62d2c763835307561dba005c0731666000400d8391071e03745a8800d1699002600d8aa1000a00e459f400581be0002001c00316760ba4004400380e62ccc000801b1542007c005807316660004029800302e60042001c023167e002c0398b33000202fc058801b154201443318da1108a000c2d38da7000a01ac0ea83410652125c19e8b4680a701cc5998001017e006c55080a31b01008e00580731666000405f801b1542036c59b81731b01002e00080b1015e02ac39c400980e62ccc5a1817f000202fc056801b1542002c0118b3b00a601f403f8009167a2d240d58055168a2dfc59c80dd01be2cdc59f811f00b3366c6bf907080ab000402a80df167d0156029807f169201f459e8001017e006c55080550b5e18245a781f304ba08147d1405580361162029c001017e006c550805101ba037c59b8e4b167d00ce0d2872e804701cc5998b4302fe000405f801b1542008c44d8f46804701cc599800100362a8400fc11f0023037459b400f8682349a000c01f00222d1c02f8001001e2cec118801b1542079c0658051072e008c5a78029017a093c59e807d006636840ce8da3092e393468d8b448067008c0088b4700be0e5c5a78029017a09543884023806600445a3805900462d245a88011168e0e5c02f803300aa014c75f8b3d09b6003c59d801f000208c400d8aa103ce13fc2f2405580462d2403f805500222d1c0198059892e303a02ac01f0002003c59d823100362a840f380cb0b39014e5a1839703062d347108d6b08c500ce5a88011168e0e5c00f8001001e2cec118801b1542079c065834101ea13445a786070d0e126c08a885f0a060ad45a14023801e00445a3800116a2008c5a1801f1676006c55080cb00660d0426886fb1a8100ce00881ce804700445a38397003e006c5508001001e2cec0f38756803f00445a3805f0002003c59d823100362a840f380cb070e01cc00f80c51d8e2d0c75f8b3d004600cc5a88d1b168a00ec03285a7169e189c24d85e4806700445a3805f00462d441c68b49070e00040078b3b0462032c00d8aa103ce01cc00f80c516863afc59e84970bca349c31385a706c1008e0118b4d0002003c59d82310196006c55081e700e6007c0628b4300222d1c02f873d1a49008e000800f167608c4065801b1542079c039801f018a2d0c0088b4700be0e4c1c58b51169209546c9401f80222d1c02f885316a2007c5a6838b16920d746c985091d51007e4298b5100e62ccc0088b4700360d7400686ef1d9d0046005801f014a004200fc00f16761c2c00d8aa10002079c11880cb00de2d3a008cdc50002003c59d823100362a840f380cb16662d040088497003e2d445a7806f0d6a0e3c5a48b4d001a348c09b842705ba05b40ca401f8022125c00d8aa10002003c59d8b330462079c0658fad072204c466f819d07e62cf45a6839908c63afc6b540118002003c59d823100362a840f380cb00222d4424f83910e8a1672008cb330002003c59d823100362a840f380cb169e0e6c24e834d0e8a2e4c35a86b116922d340068011167a179431385a700d6393476380a91689) (ReplayFast.packedGroup 6 0x12a202ec28f03be3cac132805c8b6713cc0d28f2b0172070a2d8c473052a3cac770851482e30a640cb8109178630940b884c50d05133e12290748987133c26188928b4b045427980290aae3d946af846f009e16c42d281148b63365481c81db077916962798e930b4511e623c80ec8b3b3dec4b88eb312e5165e3b28797011a1dea287c4e906de1912218c50f0e01071e1888430803b00bc00e81c6879311244a74115822a0f244e984c511210b9e17389c2897b017c26284bd0d0a1dd202ec05d0a29120601483f1211602f208ac11501460af401480b90902373a051c2bd1f9a028c75845839f9a3ac409f8d512081027e15e809e8aa72abc434409f9f9a3ac47fd809e85830b042644549832a373a2a1c53f077614e21dec53f077a3ada265c02909930ea40b9c3ab0179045608a83a902e512ce2bd8514885f0b1c05e41738ab20a6408a83ab005205ca1e6ccfb131d05ce2ab817303ba02f20b9c28f05260b1c2e7411582e6141408a84f9085e114c2068eca83fb0e8c231417382e6155c2ac842f083214fc2ac80290532103426581fd079a12ca0fec44f0a6e07f41f2442f9e4605cc29f855900520a6420c840d0a86132c264844f11c60eec75583e3085d150e2ac82990832103466744c9822a0a4426784c9112105ce2ac83fb082e05ca265c197184a1a0c26584cf126d045608a84cf0992227a0b9c31f0ab20a6466081730996133c3c6891f0a86249a1f1c3e307c9150e22284068a5f35144db451f9f6e3e520d6c3bb035905e61cb81788a1f39dc7a943a79e2e0e9c7cd45079f6e0a52281c2c90e0114060ed86c0835b14fc0d644ff8ace15a44f444258fb2112445542f78af21452148c93508aa24ba088c1110a9a0bdc0c582c91ad60b242a6853f1cf60eec3ee84791b8a0a5483a829087ff3fec14a42399e461bcc11c42b7857e0a9c2aa8f1720ae3e6a088c11105ee14fc15382bf056e0e942aa8f171f36415c7e642b782223e6c28682c31e2e30341ff8dce8223044415b878e879b0e8c0bc4395872a0f3448f42b782221e3415b84ed0f0d0ade4ff876e8223044447b81890286065c1658419056d05460a88424822304441ea82f7074b07e40c341118fee0bdc0fc83a5022213fc45743a585960bdc49b81f907021a0434a893d19fe0e9227fc4f1123d0fde33286791dd90f563fb844912390ece0dd883c87430afc55482a707ed09b615f8aa904da0e8438384610b210e8615f8aa904da118438783990b290e4615f83d51e290bde49283a11f1231dc1d082f707660e42268c4c120450e4663b83811262247c3fc83b1079a3b9a17bc3a10a7607ec1d0893718ee061c1c084f5072a0e441d890250dfe215c11c818f098224e205bc0b705ed052605b8148865f02dc1974221816e088215ac0b7056907f605b81fc82eb02dc0ba4009816e002225bc0b71b25002e05b800a896302dc36644a9816e3a1a253c0b70b650be605b82f8893b02dc7ba4485816e39a2240c0b7211911d605b907e88cb02dc7f54461816e3a0222cc0b71c31094605b8250886302dc6e643f7816e0fda217c0b71315109e05b8f0c884302dc6f2440b816e363a200c0b71cbd0ffe05b8e5287eb02dc6fb43f1816e355205ec0b7017900c605b8030877b02dc1de43a187f631dc49b83f1123213b418583a087e30ec448e8c7707f60e0481243d5914616421e6c4e912850f0627783c0878f194477c42d783120b5a1e1c30b0f0d0e4648c8933072224b21e0c1bb061d0ed62098e0e876724bc1d8893b09ce0b4c1c08f891dc90e9641788ac87430e04772851b1cd624f21cac4ed09ce2482088c4ef02210e461b7844106160ecc79383f91ee61934323867b1aba13747f884208713150c6db41a1925606844a243818ad224ea1bec4ed06a90dc62b58db686c3112c74b435989d236da1aac56b20a10d2623480a8823713b4234811a86873b8c147433fa03609d429185291fd90cf62998535081e353a0d2c473034a123a0a2c1450ded052604180bc828b05240a5814516b10cce03c807f16c1016e154829c80ab016c02a433186622fd41c58bf886630e3c1c48bfe826b174409a432f8a720f0c1e080308393010468f80af1db2345c0d281c9094e41a20e4c32f0082347c05781c91db10cbe0208d1f015e3b6468b81a5095241a20e4c1a51f1e0722196c3e102110c3e22381011e8501ce03982a485f70e841bb42f7810a3e82174c0c903e62f4c72642bb88d206e415d42e788622762171c2a705390976045825c85bb338c64884db19b9019601b80c7024a0192165c40d12790ad627b82b5043e3c3205fc44506160ed405f42c591de23a427589e68577130424242b9a0ee2dbc0a28b62856f0a6461242b5856a1232047c76b011e03ec40842b59d0e070424a42a1977e04645ea428b88162532143c4e712f9068e14c81a28507244c41281890f790476227811c82db00ec0b6426d855e4122120c02b048108e611c8d6a82bf14bc0af416784ce059a11bc4f5046d09762258e8484af034c72c42538ad63eaa128c2ab1909092e2768e9c8493111c5b342418032268a11fc4ef1cf908e62a983cc846f0ab45e84235889a40a2117c2eb05ea0fa2112c0cf1cb108860258d2a8427041c084804d1d55083e28383351f1d057e299815e83fb041408183c683f7113436341f989ea)) (q (ReplayFast.packedGroup 6 0x36006846f188a028a006c01f0c6a40ec006823704ca0242006c4f31cba40ec213800c803f103400f8267015d058615382bd1d62354414640af8066007c0578559018b106466840af89e63ac40d78264803f357c00f8d0b01230a9c15e8d9905c9007e00f82af012213dc11584f70a7a058431e4091830e007e05784f7055a08ac15e80910a66007c1128dce815f02bc15382bd05c102be15382bd1d623f3430f8fb7052a14cc2488d47015e080a048ceb1040213dc06282a719160af429e805d07fe0e2404885488c7f0b0c0bac55502e918f66af863d02cd18c6227801f02063d9a0b0c1610c6118f605c8637873638021acc56906b118d61d58e5912a518ce0808f191fee156a318c2bf1b9d18be06b822a8c5b1a5c1aa86951142206a2e3c9ed0b8e1a02315c57d0455188e1068b8287ff0ffc79e461f9dc6233230dc4ed09de20fa30cc5410ace36c46db86950c2e20d4276883e8c2f2124278886a80bf017c7e04005810a00121c4c4a9065d001601480810009017e1c4805e800b00140728ab48bf717ec4704607807a37f411343f787ee3d72301d03112f5046e185811a8bf71de420288d08bf3223c44b45f381be0eb2057c0af05c917c64d984050f7917ae4cb830b12d906862eb81a0851b0a3414f459d8d3217aa1adc35b0b3a3acc224882c829f06240a745ef83121f822f6c4ed0ae117ae4bb84f111d50a86222902482330a8408c8aba87871e241e1878c85eb0bd471d42fd8a6a14cc17e40d181a2088a2ebc5d7133e0c1418489748baf0c1c184895487e3159c1f8437386e61d42211c42313bd172e202895885430a840928b9a828f18e4552834716ba00042e581471741172e5da8347176d126e227831e82330464564428d9f6e0a32165c2cb081a172a24cc49b15ea126457d42e398762cb408f8c0484cb099416c820305c5126e24d86e68ba30d442e840af815e065216ec5d705ba17461a385d085230a4449f4191818e064226dc5d709b60d142f544db95fe2c7426d8b188bd72c7c59184db1601175e5948b0309b62cc22e8ccf319d2136c64b45cb8f7e100c4da4293993e0a4a0fac5f103e9073622681cc8b9317242208449103517263fd85c788862582176c91b1ede2592082c56f031a096c082414d8776053417684388b8b110c22087fa826f157434a86970cce04da26ec52507a508ee226813d1d11004e1b78e9909ba399c11d80128b873bcc37245c1888a22e20a6c3bb1a621cfa082c14d036a0852081c105020612a22dfc093017916e64109011121d11960128464848300b4120433380f60cca003c057000d136622384d88b670a6c82b45b18ad239e222ccaa908b109161a6906e83af09140eb40e38ad2038a262d065175d092e222824a89870c241838790896b105466841db904a11244b5414983b611240a444b3862e254a240d03313a91196154829d03fe02f221bc08b086d0f363f5894f088226221e4c3cd0791108e7f189c487930f2440443f18ad2278a1f3c7cd09d21f5a1e6c447088a1ff207ac655118e13ac4ce40ed81da03d21dec12f08450d6e415844912e10c4e224882285d713c427488ec84db099c13642cd8b66088a160c4651905033e067822684a3094445584e91161094627584f11241076e40e84410ff90526221896281db111c07640338066052426141c988de00a46ca848d2072076c02c41a388ba3c5a02ecee300b905ce2aa8f2882e311bc7a282eb20710526014811d875205cc08ac2cd0a1a3cda07ac86508921f3a076c4450f9901760ef824504450166237831d077900ce0198059022a130c0148187056a087c0e0802d0272094469d824d099100ce02c80330ab2045426184f30a7a12542478317062614dc299835b048203d402e845f01da068c14c841501d203bc5e18c19199e3324637841f01fe0f32076c4f3092a0c4c18b835b0482123c239831b0a7a0eac21384151a3e0ea4167845f00520b041f880090a2a03940b08475046e2dcc4218b2a80b300cc261811509e6156401480ed062e167c4a985370a6611cc0a485b907ce0fa41fc811d084e016414c800d0566340c6e284f919020bdc13184c880b303b42618115062e167c29b84f30ab200cc4a98533029216e41f383e9023a10f41fc83ab00b216fc0ca8dcf1f7d052629e81c9034503b626183a9006615642618029082a05c41d5848101da052405c8267055a38340ca82e4829332046e240ed8066156420a81710902045426183ab1bf6042401484f3096602e413382ad056a087c07682c1044e0a5412781491f1912ce0198559082a05c42408115098607242998f59063636fc758417180ba15640b84481822a13cc247853309860d6c01980c4884f077c7958fc686b713cc01484952076109a0e4c029058216c202ec05d07fa26c4262888281db3b647718f2b1dc202bc25985b280bb264c262887480b300a4279848d0a6611cc160805c8067045426184f31e1e155c6af81c9063611bc82d80290a7a15641ad82990b463e4420a805503b600cc19780ed01e2117c02c8c6f199d0d6e279820f075612020eec5570a12077425a41c986b607247a245a5904606243dd44c38b4a130a2dcc0e9020e012c2dc44c389863e9a2d9cdfb044d16c62d88f59009e16cc14a45b189e616c22dfc2b305b236bc68145b98052125424785b7863a) (q (ReplayFast.packedGroup 6 0x13cc154821f0aa2109c02f40598aae14f402c8e32874f07040df80308743154414c41e78742079c59081e915e9079e0f981e718f90e866578b0903d631c2118c38f046100fe0b7816b01d600fa1c4c8330c8206d445343798b4a24421b8c4ed12d50d960fc8fd108f63dec1bc412383720eca090c12102462b721acc359068a0d4456b435b861613620a8c44102a109160da8f4284630324118824486b330b41a68ad485f3144417c4343897e1f5219ec4f5007a18bc03a430182823e1a176c7f7031223da175c31701461232172cee3193e0a72166c0330225033e06782cc85c311b42d842c38aae3d2a15bc3bb0a7e252c813428f8b6e028a146c18910250a2e0dd81b90ed908be036822e850f3cc41bd41a3874e068a08dc445023509b62e088c483bf15540ef4235885e1192112c4ef1a5d077e164828e838f071c24241db85161e520dec1c5018504de0dc87d6802704dc009800d13d600cc0de85451b6e15a44ea41bd801a004c4d74137801a004c24040f986160f4a009c0c5002603e44ff855313fe00cc09b81af05fe03dc1b089ed006636dc2a2886681f3004c273896a818b004c019871512d615a427387e71f8227fc0d783cb10c90246080827908fe26fa037c08d1e15004e2768013089227fc3e840138122004c2768033026e0bfc0d780f706c213b4019908913fe0b244c680c51b6e3cf428d854500de0ef444340c591a2235c2a2837081231c5401984ed13fe04dc185887b0ad20312009c013012200cc84484490fc214fc21e8e828027076c01984ed1f9e42241bc81af026e06f407b82ff06020d8427e8db70d4a151433c88190e6627044d680f90025076e01984ed1f9e27fc09b830b10fd031601980c4826f04dc28c8517173d07363cb87a1060a1e320e4c4c3078506be7af85170a46359a0b3c0ff078d0536225814c82cb0cf42b141518ad2143a0a4d055039104c6221815082070b0c0b940f5856e3f32073c5030e3103164478fc08187030c01980c5074e0e847cd40c5818a030c11b82c3074e04542008dce818b03140068f7b13fe422442340c58186003478b8f9b0aaa15641538eb11f9a16cc29f855f0212176420a8a22818700cc0618899001a27644ff8131050d030e08180c501ea13d46d886950a82159c06183a5079e199c0a480e70f2a36cc4b04149932a1f6c43a410381ea031427a800d01860e942a08991138636cc3dc40f5818a059c11b81ff057a373c69b8400818b003408180c50b3a00cc84489ff1099031608180f5001a0e9401980c51ef627fa07ac1030066003445b8165154e27fc00684ed01ea101c3bb4103801a2764006810311ba05241d28033039905262ab80330a82159c7bd8db70b060522081c00d11ba06bc1d28102835f003446e80331b621a4c68086950cfa18342a08567035e36dc153835a835f02bc278809b0ffa06d413c8b7501f6165a081c033001a040c0d781cd839a3f3c6b483cc839b15bc07a84f1080e1e5a0d7cdb10d2a18342a08567079236dc07a84f10ffa06d47f74165815e159c6d88695020622dc41f8841023b1114340410390d621dc222861881a30c2c24440c58aa61862061c13d046a114c35982b30dc102be30d861681232a9c076405d85620732006cd5f00ba003405780910562030c18b90630c61030e2ac8055001a00cc2ac82990969024605784b312a6030c057800d207613cc213811d201e0242061c0af063601740198e5d207614cc06183cf0205030e29e8241089a030c1c440b79a7202da057c40d0ab2003414c80330189017e283829e80bb017c057805d00be003401985590966034420c83bb08963a6c75583e3055e041a057c4b30819017602e800d0ab224a414c80ae81a303442b081df0d2903462b0862d032e15640ed82831f820a6451a405d80be12cc206803300ba35e44ab896f06b2278a02ec2e508e614cc0b280331af2156c349865300be12cc279855905520174068828d035e0ffc13682b3044a1a2435984fb084503460b282a90d8a0b942388473006635e42ad805f063a00c417080d085cb05946bc805f09e6124c4fa82e501a3017c18a80330ab61a4c329869b0cea12cc27986c5055203441008031055e1724112895900360bb2172c4f30926017c18a816513ea00cc6bc855b0d8a0aa4068820100620b8615781af04db15bc27489c7003626ca112c225124105960198d7900be12cc2ac81651cba09b449481af051b1064755426d8ab61a4c329869b0cea0c74254826d1f9e06bc21e828c84db09b4157c44b051909b612882af04da0892157c2eb09d213c44698e0711b10a3609f814c82cb3bcc0b285651f9d09b627588b51ede22f2112c97912ce381c4ad41df8b8e1fea0d7c5c91e2102be2aa82a905920d0c7ff405f8a7a017c057903b022a077c2aa82a90592402c74f8e8308520ffa057c0330e2a02bc1c28fcf10b23b341fe84e9136502be6bc80330e2a06bc42c80ae836713a44a641af9af200cc2ae8715015e06bc34a86491b7635320d7c1af09d225620d7c6331029017e01985590e2a105402a81af00be04242b48769144906be2b788b3035e06cc3198760835f13a427881b30ef9040e6bc892907e236da057ce731e2215a437a8633106d028e29b81032101003600680a304da18f2051c187001b0af4006409186ca001200fc55900a9) (ReplayFast.packedGroup 6 0x1e657c8b21093e2cc203bc2c91cf500e6275817a80471d2403b8023006600e474c40778e92008c0198077007319fc34b803880ef008c0ab81e30e8a155c2b4807b00fe01f403b875b0e1a160c274869509c2196423385251a0e1cec2a1811d0e3901de0118557006601fc03c807d0a7a11bc6af81dd00ee0a1c64e847f171d01de279846f0a323d946af853d0046155c019807700fe01f4178832f203e069c64e41e380fe01f42368fdd080a13820abc2c909b21d140ab86950cfa3cdc27c874900fe01f40f1421b8a7a3f3415e84071b32373a0f1c46d09c5055e0118131806600e600f85608047090c01181310de1008e01181b10e9e1544129813102ae103403e803909e6357c72e89531ab6065c239832d1aee36a421381e30ee61a0c07d8bb080733ecc011c02304b61b8a011c25300f201f4011852300721c22098c1570dae086c39b840d0dfa01ec03f80790e520ee409881890d91086e10d87550e9e14ec15482491d05094e0ab86d68493402c2148e9e8487103437e421b8e920aa42b3870909d21d3c0ab807b00f2361c22586d70492062a0abc74f081a055c0c3416f8aa20ef20aecfe90801056e121890482af055c0ad83711aca057403c8001056216340b7844f031603fc364415782ba056c1b882b102ae16340b7843d00f601fc03e87090e6e094c3a4415782ba01e403f833300fa2ddc14d8b85056201dc6c3840b02ae2df45b682d10df9056e0ae821b02b60cca10dc37102ba0ac410d837b02b605ac227900882b7056c193421b8b1a35920aec15d056213d40fc872704361c2424084e909da1d62240c4810e81086e0fc84f5012a01ec03f807d0b66305c10d8ea31a960d8c7a4448184da01ec03f80790e6e062c732830b0cb9094e274825282bb0574193440d8a961d3a202c4e90e250dc6226832685c7421c018412185c60484564812b17a906ae26081aa84ef11140dc84ed061609da010c0211ba908be01e8dd90455084e1178d34829b12048198370803f17c42b4814d003e1014019865f001a06c41e3840d062e0fe4006855909ca13ac82a85fb0b3e07042388dd50756347a0a6c5f109ce053420280331f9e22fc29740b78aaa0aa41648fff1d3e02dc2c8414d803e0fe47558e9b029a03ac09e8212880b09b41fc8033080a3a6c75580f705fe10342f883170a3a197a202c5c7080a269422085ca8b8f1ed4220879483cb171c3bc41e38bde07940f18b028bdf31b40f88aec8b8f17bc45245c393aa13044ed433980da0ce22e0c5711b8e055630a8154867f03fc19f45b7860e371a2d9c3270116113474a45b1856215e44024423837209e405484230c2516960dc87728b47199c0dc87a68b3b139c44a451f832e1406341835986b2147a07cc44501f1019e1a7806688ef11dc28045978b8609b20a4c5570291076e0ed896c8b0700cc6d845659f2e05022aec05b042f085c31b8514867b407419e444387ba0c7a175c4f305d60332131c2a904c6110a02fc9d100bd15262a8856283eb190c29187de830306e412d818103e902fe07f80be8a83062c136816685270a64149451f986630bc1a38adc8a371534164851b1ac2147c14a451b8fba0b247b480f102e5087610e8514871b0e341c5839319d50e36673838d19e114667e9848e8a1f30d41688cd48a07151c7aa44d588e2124a261c1a71b510a2e1e58a4483db0a2c0f6448b888e18ca210c13d201501ce1648072837f2c9421041b38a6e122c1f4418b898623140c5899109fa06fc0d982b3076506ce0c5899109fa06fc26188c507660b244ca81bf132626642a3856704da13ec0d98d6c837f130c46282a90316264427b871b0b463c3c7ad82ef036206fc1d3821701e634ea0c5c50309fa062c43a81b909fa130c462826d1332159c27a879f129a13b42b88615055209cc13c89950a5203ec4038727130e33ec68841bf89aa21d427e84c3118a1c6c27a85150a1206fc2878991099a1324492450f89ea383c7878363082506fe26a84c3118a13d427e89951c1e1c6c136901513223c3c0df81c106c6016226ac4d50a0733f427e44d59326135428189908a0f0b2402f45038986231427b84fd031614541cd813289ab21d41368469098213544a684ed202513f64ca8569132e00cc13688591b6e15144c044c385ae24042a584fd133209b44cb803309863f3a27ec2d712021c6c26ec2a7057e35ac31f855507790b5e4ca8205030e201c275856904da21d412d879f1ba60b5a26cc2c91ad5062e2a6871b0316132226ac5691329130e278894c896b3abc337861504e6148c0be41ed8ef606d43ba419d81ca067425a84c3166207b463544c383e607bc57544b5997a2c3c0f88c5486eb10741ba40678076019a248c0330f7d12262e6812c890b125c01984d488ff086c73743cf944e15fa136c26d040a061c38a426d8e2a09b423f8c51079e140c3808c4905661acc2298e8d207e3ea223fc03318a109b61368715087a0c9a232c1251ba1110e0ff822684ef09dc80c8613090e108e32784dc880313c42cd4237880208da203c1871b9e055c696425184a236d21fec86f036a23021f8c3990179064e20e845e801300240c980bc8797212c1e543d38832167c20a43cb913a06d4474421183ee08421e3c5710fc636da1e1c60d0c920f0a048c44701210f0e13a85290fc90ef630f805e8767)))) (q (q (ReplayFast.packedGroup 6 0x3a3c7fd80190546347c10b86bd0d06309c1668c2882b311bc29984f71ab6056c67e83dd12a6070410b815882b7059422841598162347c2998d5b0a7a11bc29b80bb033e086c0cd847119fa0cec1ee81590a3e0d641cd828309b60b742e881eb069a31ea0acc85b05221e2c1768c1e82af0aa4645846f0a6614dc10f821b09ee38a421d813f1f6e0ad467e8292826711bc03f82a90266322c27b851504d210ba09dc56909d23fd2050c5bd03320282039c1f900e504b607d812c804700cc01140f5856a33f406640df8d9602f42308515048e1642002c073022a037c67e8f27000a132206fc53d01be061c07a829903bd040e482851481bf13cc0d280df084d001606f84f3004e00947788427092a0d9c081800481bf10ac63a40cb862a1352039c4f30aaa037c03984b30a2a143482a80cb0276320476c82991d1d01ce06584f31b2a407c039844b077638a421c84190776112c75583e307ca0abc0ac810680e7037c2798f2101b2145428284f90196155429e80731cba003429b819d112d01ce27984c3190201ca09ac1410afa3e1a06fc5550d96144406f85910b1e091c37583f0819713cc0658e2900ed032e2aa84f30472158c784853d026a0f640658157099e146a0abce5d063a13cc79080ab09520abc03b40cb8a7a032a09ac5550afa13cc29e848d092a14dc09a81b282771554279853d0722112c79241358096409a023c2ab027a05a42268046823b0ac4565405f857a0a9c02f40f9a03a400c24940f182621a5401986811f9e15ac4e540e9838a004a011c3c70a2e148c30240078046001a070c0230b75029e0118598814b008c33140a195b61efa029c0530f7e00cc00f8cd0800b403c002409d861606e427682770a4e14a4243900101f101fe1548acb049202da03ec7b503122422032c3ad1ea23f92030c2790ade184433584d0808b06e4427402f8aca3f32016c18701e9003e07f83c2800701f4007802d0a2201141c7838b00c2202c0328205005e000c03f813b071e0e2c796806080ff2844531820914d500be1278203005e0bea032c2051946019473880030c46315a032cca3040a323c31d82072106315a030c06100ca330c19b835d10da32fc35081e3199501960328cab1b8a009400c80e101e203bc60d8285151e081429c8d53192608245c380d31f0202747068cd90286334c7158ce90ba6368c726406586ba3db4720404580c20e2c1028135199232cc03f80a7171a01145e58065186e11d464d820702bd019605080a5024a16ac0324045840a029c0228b8c814f0814106820918ca39c464d407f85022b62016c00f08a60e4c1c7838b00fe0e1c1bb802d1b8901fe0f88cf4801f0e2c1c78393001e300c603880b17f5003e1c5800f17fa08142298331071614445f58c0103e60772007c38f001e01fc2888be880ff08140bc400f873a02840538205092e12bc03f8037101630145ef80e9001e01a42d386270bca04741278be6823b17940ea907d17cd03a60f581f30a222f7203fc20510162e5c0228b570a222fb4104820d17ce39c45ed407d80fa01fc1c5838f072604740bd8cf719da349c1c7839302f633b41c58cf7059e08141ab815701d201145c881bf18d208341058cbb02b632820dfcec51d5635020abc17b07260b3c5e681571ae630f20bdc2cf071e0e4c05082051ae605ec1a0835d06c6331c66d803b00d2169c313827d0a1e32c406f828118fe37a40df8c9882f70e2c1c7839308a605ec0f8cccd071a2a5c720417b871e0e4c1028d2702f6000c5c5417b87260e3c6938cc7152a0b3c6b98c35010e08140ab8bc901d205ec76283db074235bc110417b840a318c106820b1962056c64c411d80fa0e4c603838f07262fec1c5880b180501f603f838b071e114c288811d02f62ff403e8bf682f705ec5f4880b17d505ee102817b066207760ee8b551f022fcc1ae8c0103c70d4442d41dd840a08341048bd91ce22f920bdc20503ba05e60bc8be31ce2000c5eb820d16a505e61028209040e2d4c8418bd6823b0e2c1c78453023a05e40458cc314ee0d740bd82f5181d0776179817b86ba40b20bcccc500fa332208ec51107160e1c08e8135196605e464d8085049e173c06e8c3705a209f466b4179840a08241038b8d02bf420c6324157824a1dca09ac38f071601f41028ce5195a04d45c4820d041231747388c94826b0814001411d8a2201fc167838b071e35cc08e813504fa3cb46558cd305a230c209ac35d094a057a08ec2cf1ae60e2c08e813506ba303c69384ab147605e209ac2cf1ae60e3c61181dd1ae609f41c78c2b070e08142298fb718220a040ab8c1d1842082409a8b6b0286026a08ec38b02f604740eec2810d81047613e835d023a40b41688d2714fe38d20bdc27d1f6e0e1c22982a502af3a447004135814a17a46f48457026a179a09dc9411b89032e6948ffc80ff0b3c1c5838f040a096c03f80cb0a2204ec5f68beb17d20d747548bef095e07ac5ee413b8276329c65c81eb050231ca09dc11d194631347388fb704fa0a9208ec35d1a4e32945368e4081970e2c1c78393019632ec65a880b1961032e1c78393070e403c06581eb02762f846438e2718fd032e6048cf91c4e33ca03fc061071e0e4c0d881f100fe32f480780cb070e04ea03fc1b100c2144407281f1197221b4657407d85e60bea03dc033101d) (q (ReplayFast.packedGroup 6 0x393417480e10b5e08141c58661090a00741ce8a4b086611f417340258a7e000429d8a7115322a74004c1f30bf1000e0008357075602cc055827d000629c45458a9d150603240f982331c9a16bc30482610d5a0b3c0cd8a3c800702ac1d580010ae6145403383570752000c53e8a67146e2a1406481f31c9a065401485af0336002430482cf045a0982001c0ab075600042b9851500ce043c1a0818300d600ec0128a6f153603240f982331f0a000c0704025800215cc28a83ab015615d42bb853f004a28fc539819508ea066c7828a65059e18943578a5a804b02ac01d80010ae614541d583410052026451884750c4a009452f8a53012e00d40278dde813307cc72685af0cc2121429e853b0a7e12f42f584d680d70d5c000905f14d228e401484750c4a066c5308a55059e1aba033c35706820004063806720be29a4544802903e604ac706806b14fa41b42d740678002019c5378a9b03e600a47268e0d0b5e41b45404067800215d42bb853f0ae604ac033816d031616b40a181010bc602640608a1d05a20f3c51080291c19030629f8108816701542d440ab8a7614fc02a84151405015629d853f00a902660bb8190809f000406480c1141900d600081eb03d227ea012c0010a7628740948490802b013c29e853f05b5000601280010a7a14ec3078a05006600540e283cb13ed009629f80010a7a0c7c012402786a60d3c5464025800202dc29d853f07f6105c00bca8906a22a6a000c099016602ac0408025002e021401380830a7e3bbc80780db05be1ec46a18dc50216285c4f88a13000200d450a40db802e021401380811dde403c29e8ee90186044206bc53d0a7614fc2fc81270372157c4dd403f807a00fa04cc53b013236f406b80da8133036c04c80d7806629ea04cc0db01ae14ec296857705320b640198a3f020a0a546f180990779041629d829905b22a142ba853d0aee15cc1408dc5022e296c00c8f97079e08f46a18a4f140a031c23240db8a7614f406d80150795026619a839b0131036e00a853b0a7a14fc0e28055082a293206bc26b01b6035c29d829914f6124429d829914661b4c0928105022e1b7a082c1051455044629e853b038a0a2a082c9fd023e28ca081c3bb0e3102de05b80a1126e041449c81111276139c783829711ee216c0dc878b07020e9417687f701f609e47a1860d1e26040a088c111076a02da088c939020b02dc050893710b613040828381072a063a082c105020710f408180b70a763a0c26982ab0849041642d80b7014224dc7cc866f0c2a06dc13c86010c42130421e81030706134c15581050fda06040e981250f15041621e8103016e0e0c224810511e9040e2bd8579016e040c088811d115606ec2728381030e1fd41ea8f4301f61e2a088c13710b60474091847b038a13941c0859b031e3d0c6ab80f704e6149c6e381110a2604e2088c30b05fe216c0f9818b023a048c23d81c5022215e41f5836108be0a447218ae6827302dc7ec8c4f06fe2dc40c3809a826f04dc08ec57b016e15e46c34103a08a24da05bc0b7126e04e4081843d023a0f540814139820604de0c383d4820724f4081838104a204c2081c0b700a624da05bc93d02621a5423d8381072a1a0413683a507a90246136803302621a5430686490206062c05b8101012206ba05bc6bb020609b409c8569026e02da09cc6bb020604c434a826d0d02139c27688008207040c099c0530009040e09886950d7609b4081818b0066007c2454103905a15a4817868081f304c434a826d0d0202de2b6802280430ac421080b6803b007401040f58ad60eba077c0ef034503ce15f845881df0afc56881d9054e15642aa81750b2200cc1de8507003e12b429f8415153502862a580a081bf09b47a14079893201e2050c0a100a613cc06f81d7034a0b0c7878d5f0636070a06fc05309e6037c1618f0f08de055a06fc55100a613cc050800501be32046e28295048e3b0c7b8810281bf15446ad80a100a62c942f984f306c61252050cbbd00a600142798515073602841b184951eca123464085330352320c6e284270529028602982c300a600145bc40598d963f2c06f405380a601fc27b85f708be016457282b5003209046c2826307e10166029807f0bee3d42029c0f51e7604cc02c80530aae05c2029c13301ea3cec27b807f043614f40ac80a11b2a0bbc17887dd051209fc066841101f2014a050c6c509ee3cec24782a9043614f41d3815b1a7604e407980ef01d61f747e1815f014200cc00f83d319a1057e1348257044d056e27b8217091d014e0cb805282b313dc07a848f00fe157202cc2a9043e0b9427b85191e76087c362805882af083c2a78e0f1cb612e2099c6c502660b1c26441338552419414e81ff099103d629980f5026614f4237853700b607fc0ab819f1e7a0aa464582b5027e0ffa0abc47108de03d402d81ff055214cc29b821f0a7a067c0ab84c50529055e27b81c1092a0034021831d02ae356c4ee893d07f6225c2638c6682af13dc0e08495063a0ecc208413381ea3cf41548c8b0a6601fc09c82b5051e23fc06640f58552322c03f8157074a04cc00c80f4826701fc0998157074a11bc05d82a9191613dc25481390546085c2648d4a82af022c03f821b0266055c058819b0a7a3a0c05d846f0a6614dc154821f09ee067c0ac82990526) (ReplayFast.packedGroup 6 0x1c091801a8207006c06f8103000e042c091c3b91a22034208fce6d000d000e00189d6823b000c3df411780062772089c0030795044600183fc821f000c0d0410b8006044a082c003058903f6001880e81f3000c12f40f1800617f2077c003209d03a60018fae81cf000c7d840e180062f0206fc0031369036e001891481af000c46040d580062572068c00312d903260018802818f000c41340c580061fa2061c003112d030600188e08167000c45440ab800623ca053c00312fd026600189e4812f000c3f94091800620e2047c00311a901760018888808f000c40b4045800621f2019c4bf016d008e0018602803f15541648e911ad60aa479e807f0016391c12480510281006e00189e080270eec00340038036014c4948002801b3204299847303660adc09a40038ab2000c00d8013001a007c09886950c1a00cc07886811f9e0174022401f84da165c02c400d8006006c00681b101f2008c00f85c8808b148c2b4903d11e1007e71e825c8037000c02280470066007c00d89bd0a8a156c34a883113d222844bb40478036275400d8045104200cc6d88695114225a2022c003029a00cc00d89d91b621a5427f868104da040c781400381220e940998002802701143e881310d2a183400981b104f203ec3b94045808a211c00d889102621a54306800d10d206c42788279004603dc0238f1e808b006c02988908037011409886970036023c1dd8096811f023c00981310d2e0114073809786fa001a017c44b005d023e02284ed006604c434a8667036205fa022c01b008a026423d81f9000501164b78033003636c434a866712d63d740d883650025006e01981310d2a199c02281b11eba029c055809711fa01140d8803302621a5433380ab012e02447ae897d008a02ac13680c503620264158803302621a5433380970d3e188425d80f70862001c00d8958808b011423d808f08f60532022c09900260ac402240a78186029c055c55909f9029e0d8803302621a544f7830b0cce3d7425d80ff0f35029621e800a813f10cc0034099830e11ec074409789da0342047c091000e04c434b835501e20f3421f8aa710c901f61a2834d15e607a4583407b8142274a03bc305016d011627a804480e702840e2406b89ea009a034c0a70c51019e2bc862a80b301cc17540558e02001a000c00108f101460008d58809f00040cf404580023d32020c00103f500fe000832e807b0004696403b80023b6a01cc0011d7100de0008f24806b00041784027800215fa012c397042500761358fda802f000447c8dea800f001c484854b002d001e0038027002d001e01287b5003a159c27781bb005a0b5c1d28006805b0f1407f80de804b235c01287b51386269444581b90a82001c2278327002d009e05089c2804b028400b401d803a001a00bc007002e007635d89ca802f00741028016803b235c02989c3138e3b744e44017830e001a008c4ed0ace371c0aa85ec80170004741400986120c7c5e2400790361ed4003807d0012002c05080fb1386222c0dc82790c2618342ee861d05aa063415988d71e7a1724097814e8017001c3bf80070012028448580771396159c4fc890d09ce1fbc07d80451e85002640d89c9138e04c434a88a112c1001e004854b000e004c1538eb1034e320418040099036002c2a580070436270c07789cb11160024637400b8a96001c07789cb00660044465400981f63702003c007103e00047e6812f057a086c6968dcf139a1efc21e888d030a06e407d85db04f1001e000881f11b6027c4ee8eb1005a273c0fb89cb111a00e40da867f0f7e355c7ef400381220b247488f370aaa142c009845d0002112c74181ac8003002c001853d0aee15cc0008041038a393c0d386068003001c001836900aa002400180010a7a15dc29d8573149a0f2c01e822a801302cc001800901aa000429e85770a7615cc11781bd0531002629f809109f20024229801d0066232c00b808e803b00cc00b80c10aea15dc2b983ce8013002400bc53f000615d42bb803e8013000c00380c106d20d7c0048017153a2a6c54983ed01f9005e29f853b00f500563b1818a801314fc048853d0a76288c44786571b820e12003c00301b20e6c1d640038006001c2ba852d0ae614c41d580591c79001e02a80071eda280a003c003000e00247b68e1f1511002629f853d0a7602dc2eb8091000607f4003c0b70a7a14fc18f8f6b0695000e1928003015614f429f831f016e009c00b40038a7614fc20a8003000e02ac1b580010a7614fc00a85f901ae290c0f98a4e800f00240018341016602ac02880010a7a14fc54c8a6f15022a44064823303060e3c05285a706d62a6c70581f3046201a40038a59006e0fcc55882811425002e00085730a29002629f83a90756000429d8573003a2a6c1b9800b0a29000e00085730a2a000c0048255004a132c82f4025856600042b9851509f214f429d853f003a2a6c54e8a2d0cae076c1f7830b130a02443488384803b00042b9851504aa132a004c0ab000214ec29f801d14ce2a040048a84803b00041ab80ab0a7614fc00e905f14d20024544401d8a7a14ec29f801d1536195c0ed830b031500760558003004a000429e853b0a7e00745148a6f07de195c0ed830b0066261200ec0ab007600940c1852d0b2614c41a085750a7a14fc06481f30466))) (q (ReplayFast.packedGroup 6 0x31a001c01b00a601440098027008a000a013c0830101006e07780df004e00ac0688001016e045c41d801a80570ee400080b7011a029a013c0030056014a001c07b00050036276800c8007008c06080b90ace00bc08280e10006014c018804701921a3c2cd86a50bfe355c6ae81bb004e09cc01b900d08aa411c138826f06fe021c2ea823e806f06ec008403181a2000c07080b90ace041434785ff0012030c03780da805f000404c802f0012036c2b380e1020a233c02e856701c2000c029858900a2004c438402f8ace041400480b301ae0314056811c801300242ab8053005e017c0b0402ba0b60b0a013c0510026162a006c01f13050026004802700a600340158ef11902012c02281068057009c02984b3007a038427980cb0676003407b8097022e030c015808f01aa06d40ae402b80fa0b2c015811108323172015c0c1018613c40708244803b06d4060400d801a3bc4015400d804e000402984f3001a0c5c061831d1cba11cc00e842700e23c8413286bc8057009c02984f3001a0c5c01e8c81093a0a9c01b802b00a1003602989531eb23bc4051800c8053004c018402780a60474000802f020a006c0898117000611a401384830cde185404884fb04f201ec01440918006044c1fb81f71d61009e013811680a7014c048826d03160cfc08e409180f60bfc011818b000202642b380c70182014c1e0830f000606c44a940238002008a029c09101a1008e02980030036139c078802301c2166c325810b018e062c1ad80d0800f019400340978ad6014401b402b805641cc6a4409189d2006a046cd110035021e2b5857109be03d2040c08700e501ee0118186809b0aac55c81ce809302042df40238002012403282ab00460a7a024c0d10132006c029800309da02d42b38d0f06de403406f404381d641ca020c041039900a607d8090803300a4050802900f6153c2b18018806b00042314019805201ec2a78019006a0c8a00cc02900320c64021804d0092000419b8e3d07b23b24018854b06420e94839804f1042024c3e8404f954a025c31c403180a2027a014c2ff00f602f4066831906220d5c06183ab0752000c00080cf04ae034c0148105038a00c42b38a0b014e024404680aa806303842e04029805211dc027803081a706e400140cf80f603341b1831906ae00a423b81c6819b02f40018093018502f603d84f3029102e6000809880f701ec08b80b9062e009c00140b980f6045c04a80c280f7152403d80b90066224a05cc0a1112101ee04a809300f502de0748098816b110406840a586820caa04dc347016d025e1a680b680c7018c05b4095898e02da049c4cd016d02261a880b6810b102405b407f880602da03ec329016d001e21a800680e710e4003406788b6001a032c13d000d0166226800680a3112c003404f8d8a08d2022c0a100b1010623d81c8807b0004066402187d215e4790401f860e02da002c359016d000626c8001003e155408a800505923a7c4f9818700a210b4027401f8042007a000c11509b2072c26480b709ba011427a807f00160194790851501ba034c06c84f90bea019c0fb81b10592000408b801b000612fc1fb4001836210f405b84d90a9a356c7e48e210082110c01e800108520142020c0411cf500f6412902f007a0b84415403d807a0fda000c0b7028601cc18f814700021782039c3df07ba051a032c3f50a220be40118594808b01140e58187013613246b1807d05f201940588073010a2092039c0a11ef6061c05b84d90ad20214039882b0ffe0c4c2d0846b0b6d01ce0508187016e01cc07287d30aa61f2c25f9014810b02842a68d5b030e13640448007038a03942da8085028a04fc1648172810b021405b40898a9a02dc20e81c501ca16d40288145010b0ce4042405182820efc0284085865a140203ec1870396132405b84d9022e006c00280e1000612fc0899014808b072c26480d908c23d4401fc5550b1d00f61a1807d03cd009e26080c280470b24085801b00a615a40118009055213d4013803f044608a40448259007a0aa401382a3007e16c4005403f8362006c029800301a2092c0c5403d84da0acc15185711a2604bc2ef809701f2054a013c027007a086414d804500a60aa40b580090566006c21e802304b215a401f404580a6008c01e825900360acc004856901c200fe68980da807b006c14d81f7008a16040298003010a001c01e80e101c63f1427c836d05ee40aa01ec085000e00f414d82a9004e113401f816a810b014c001801b03ee107407380b501a1011605280d1007a02dc0298003060e006c12680850552011404c855501a612c201fc05304020a6c1268085055208ec210844d0482024c04a8103086e0b8c01f831f094e0e7c1d182fc808b13d411581b108d6139c2b48dc6807b093404284c8804f35cc004c02f007a02dc10d8003055a047420d83fb067a009c07e8109156e018c0048044804f0ab427a802f007a0fec20d833d004e047405b821b0936043c58d8063018500be0fc802e807b02e401e82ad181a099c27a83a907560b046e780bd019e07fc0798e00817b0ab4013816308ea421201ec3ab0172142460683a9017900be01e821b1d620af40ff8dcf005e34dc11b410b8206038400d80530006139c2b4859b0216037c09183bb0896162c0dc80c28217114c12e810a8247) (q (ReplayFast.packedGroup 6 0x61c01b800f013e001402f826d0316006c1fc8d4d0c8e357404c807f208e021a007c005012e062c1858098801b00140c58101013a0202001c01f01560004004801500062764002818b00e60014006826d001e1adc76982b30061000e0048003003e208200ac0090002000c00a801f0eca1f1c3e2803702a21e5a001c0030002002400f89d8800700140c58101088e000c306864904ea14a40134003801a151c35b8587002a125c1598002802b007c00a800911b900560028015003e0084000800913b1008600f8547001a002c010800901561dcc03980230b0e1adc007844510d5008e055877300e603fc00482b300aa10fc057801280430024011801f00160094159802901fe0082014c01f03da1dec12d82ab00aa0a7410887968043008c00f800b004a0acc0558073005209e4309864f004100a6011801f0016009415981b500aa22ec0a888e6804b00342a385030b0e096c35b86b90ef6183433980ff04ea09e429381ef03c1008e005800d0a8e007c01182b3001202dc04880ff1f49008e004801f016e002c04880ff04f2184c32780ab00e6008677d8054803f00140c58021000203fc012879d003e06e426084450045009601080ff003e06e4260800504da159c08d90150f35008e27684b48043007c0108001037206ac01184c1037212ec234856d0692005c13c8303061a182c309864f004a1ecc1d8802780de0f42012c6b70ce2151c00685850942009c01283b11d59009e13883b70a55008600f8023015600040398020804706e40304021804213040dc84bb013a11a401182bb06060c3478c82790c26193c77c83d1076e257c012c6b70ce200342c284a109460e3c02b81d100d20292011c66d0cde193c30a880c8043130423482d30151007e002826d0ee602ac0398001113221a418584ed1d423d3a001c2a9000500662238189004d005e049804680273fd429085231ded002e002818a800f02245df4005800e029c038807b0012002c2218017000a001c03d801301b2183c0104017800e01ec00980170072386a00bc00700f6029c0058071000200242218e3d011600a41d2808d00b5002e00380a7000238f403d808b005215ac0028009074a01c4046801307d2009400582ff1a2e006412b906b0b8a41cc6e2804500f21d94112875e800b0e9400380a700e20f7c00280170086000471e80490051005e1d28005008600f2002c00700f63c7400380a7074a01c41f080230af63c3c046807b07be007c1098005017a00bc0dd804f00260aa400b806d0002407c05a846300521154041401f800e029c03883e1004615ec787807b074a01b404680b1209a007a011c007014e01c41ef8007014e004c005803a803f386c01e803f00b5001e00f804b000e03641d6401f809601d4003c04b181e00cc0038001032602347db8035003e006461f802300f20482019c04b181e001c0008193011a00d400f8375003230fc61c841f1829007e003800103260e94004804b009e030405e801f00fa00cc6774035874a0004004804b000e02340358005018200cc05e4007806a00a40038051007a012602e80131d920fa201ac03d0069001e028808d00260aac003818700ca014c0b5804d00ce0122009c013011b0e946cc40138a6a01c41eb80a3002602cc000808d074a0094004805b80b601aa046c53500e2028c46f4075816201d201fce25007d020e62d8ae70136317a03cc3e100320462035c193000a013c00f8cef19c2026c597405b91be0064002805b01790176036837680b7024c05c400d89f6225400484fb092e159c27c8083012a016c03187c50372303c3d7807d18c201ac21e800d0f35016e27c84fb00ba125c04188df012a00246078b2100f201f405d8ee31372060402d88d28107002424b804b0b8627541368567029a063a035c009038a13d410e806a80bb017427d808280bb13ec046805d00be01f404a849700c600746078e43164101760558009009601c40c583f9012e023c04c8469098202fa001c00300b902ee13d805c80b3028c0c54015802a04241368009040a16d46cc8205038a286c5d680bd09de3d0a01fc39b007d013e02f828d0f5501160278044806f016405d401f88aa007a017c037005d000e0b78002818300dc1bc40bd806e16e205dc327000502e601b8682816f00dc1c440b5806e3432059c3d9000502b601b8d728157154400140a78a9e000a051c40f0005028601b87f0813f00dc4884099806e23ea04bc037121d024601b8782811f00dc3c0408d806e1e12043c0371225020e01b8854810300dc428407f806e245a03dce11000501ce1fc80719ab6000a037ce8b0005017e01b890680bb0434001403d816202ec1cc803c80a7113c0098065023e419c039401f800602844ec801f0126226200fc00301422764029801f12dd014e001803700ba02844ec87c100a622642d180630b9a0e944148d0d0259017600180a113b209b40c58899008e03fc3e040538f8201fc4db404b8a92000a023c2d30845011615c8ba8800f0164003403d896e00a201bc54b000500c6370806513aa00044ec815112d100be15482ab03c900ae0dc8166804f03fc007848880472c143e0401d977a000a00dce0f0005002605080038046002406d80010132030400184f101a1000e2b380c1000603842b886210d1e17fc061801d1e86096c0c682150296) (ReplayFast.packedGroup 4 0x1bc001801d00b2002400289af000a00042b3800b000e06e401684e7136500160058009000a05340fa4001801200044ec8003003a016400089b7000a001c015800b803a00043e0800b0012159c00683b10f720a843ca400d80121eb43d785a504961e4a005c0590005001e00e80030ee60164004800501fe004c2ce889080070024001800b0035000e00180110042003400180110002003c2b38019000e00540dc809300c6060400f801702fa13b40114017806e000c220802280230004001802505a6005c3e485a5000a00443cc4017800e005c01b8186802f03fc0128003087e005c44940258006274a002c00504d9008e0028950804300143d1401f800a232200cc005133500560028878801f00144d0400b800a104a003c005000e0c7c00681090016062c223810105a6005c3b98005031604040c48d991769002e0028007063e002c0028109002a003c3b94015800a0b4c07f8bc701260f9c076833e800f001418f818b0bb2042400387fd00ee02b405e8bb4800f001408485d90792062c0018007002a1e5c3e1801b0f8a0fe409d4015800a04242ec831f001a06240568bb4800f00140068041010a062400c80ad000d003e002826d0126005c80b8768801b003c04b8099001a0282007c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22331 : (runProg 6 (evenMask 217) (s22331,get4 s22331 0) p22331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5008 u102 102) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1054 93),Z5998,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2250,(R Z7281 u116 116),Z2250,Z2250⟩,Z3534⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5157 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1375 91),Z6586,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2581 u58 58),Z7619,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3806⟩,⟨⟨(R u26 Z459 26),(R (R Z5610 u48 48) u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1718,Z6822,Z1718,Z1718⟩,(R Z2849 u56 56),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1945 u40 40),(R Z6990 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3211,(R (R (R Z4831 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5036 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,Z6134,Z1123,Z1123⟩,⟨Z2316,Z7427,Z2316,Z2316⟩,Z3619⟩,⟨⟨(R u7 Z306 7),(R (R Z5189 u84 84) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6713,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2634,Z7684,Z2634,Z2634⟩,Z3866⟩,⟨⟨Z553,(R (R Z5659 u102 102) u117 117),Z553,Z553⟩,⟨(R Z1760 u102 102),(R Z6867 u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2943 57),(R Z4576 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5782,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),Z7060,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5063 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z6350,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2356 62),Z7490,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3675⟩,⟨⟨(R u7 Z335 7),(R Z5266 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1584 91),Z6756,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2670,(R Z7744 u28 28),Z2670,Z2670⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z647 u79 79),Z5693,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1818,(R Z6891 u28 28),Z1818,Z1818⟩,(R u57 Z3019 57),(R (R Z4651 u48 48) u112 112)⟩,⟨⟨Z909,(R (R Z5813 u107 107) u117 117),Z909,Z909⟩,⟨(R u121 Z2126 121),Z7081,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,(R (R (R Z4888 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5134 u84 84) u117 117),Z141,Z141⟩,⟨(R Z1207 u56 56),Z6462,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z7550 u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3756⟩,⟨⟨Z387,(R (R Z5296 u48 48) u112 112),Z387,Z387⟩,⟨(R Z1654 u128 128),Z6795,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2744,(R Z7815 u116 116),Z2744,Z2744⟩,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩,⟨⟨Z692,(R (R (R Z5725 u48 48) u102 102) u112 112),Z692,Z692⟩,⟨Z1853,Z6926,Z1853,Z1853⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨Z971,(R (R (R Z5848 u48 48) u112 112) u117 117),Z971,Z971⟩,⟨Z2177,Z7226,Z2177,Z2177⟩,Z3471,(R (R Z4930 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5015,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z6042,Z1079,Z1079⟩,⟨Z2257,(R Z7292 u116 116),Z2257,Z2257⟩,Z3550⟩,⟨⟨Z247,(R (R Z5163 u84 84) u107 107),Z247,Z247⟩,⟨(R u91 Z1386 91),Z6614,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2586 u58 58),(R Z7632 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3823⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5625 u48 48) u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1726,Z6832,Z1726,Z1726⟩,(R u120 Z2858 120),(R (R (R Z4527 u48 48) u102 102) u112 112)⟩,⟨⟨Z770,Z5762,Z770,Z770⟩,⟨(R u7 Z1990 7),Z7018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3234 u64 64),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5041 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,Z6190,Z1127,Z1127⟩,⟨Z2325,(R (R Z7451 u28 28) u116 116),Z2325,Z2325⟩,Z3644⟩,⟨⟨(R u7 Z317 7),Z5245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6720,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2655,(R (R Z7695 u28 28) u116 116),Z2655,Z2655⟩,Z3875⟩,⟨⟨Z561,Z5667,Z561,Z561⟩,⟨Z1773,(R Z6872 u116 116),Z1773,Z1773⟩,(R u57 Z2947 57),(R (R (R Z4595 u48 48) u107 107) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5791 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7066 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3352,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5067 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z6374,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2368 62),Z7508,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3708⟩,⟨⟨(R u7 Z340 7),Z5272,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z6762 u116 116),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2680,(R Z7755 u28 28),Z2680,Z2680⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨Z657,Z5700,Z657,Z657⟩,⟨Z1826,Z6895,Z1826,Z1826⟩,(R u57 Z3030 57),(R (R (R Z4659 u48 48) u112 112) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5821 u48 48) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2149,Z7157,Z2149,Z2149⟩,Z3428,(R Z4897 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),Z164,Z164⟩,⟨(R u120 Z1224 120),Z6502,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2509 57),Z7563,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R u65 Z415 65),Z5301,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),(R Z6804 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2780 62),(R Z7821 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4170 u84 84)⟩,⟨⟨Z701,(R (R (R Z5732 u48 48) u102 102) u112 112),Z701,Z701⟩,⟨(R u104 Z1862 104),Z6938,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z977,(R Z5859 u117 117),Z977,Z977⟩,⟨Z2187,Z7241,Z2187,Z2187⟩,Z3501,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5020,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),Z6074,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7300,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3568⟩,⟨⟨Z285,(R (R (R Z5172 u48 48) u84 84) u112 112),Z285,Z285⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6638,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2610 u116 116),(R Z7665 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3854⟩,⟨⟨(R Z514 u27 27),(R (R Z5633 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1740,(R Z6842 u28 28),Z1740,Z1740⟩,(R u120 (R u104 Z2914 104) 120),(R Z4548 u102 102)⟩,⟨⟨(R Z783 u48 48),(R (R Z5768 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u7 Z1996 7),Z7033,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4849 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z6306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,Z7468,Z2339,Z2339⟩,Z3651⟩,⟨⟨(R u71 Z322 71),(R Z5254 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1546 126),Z6733,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2659,Z7717,Z2659,Z2659⟩,Z3879⟩,⟨⟨(R Z620 u29 29),(R Z5674 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1790,(R Z6883 u116 116),Z1790,Z1790⟩,(R u121 Z2952 121),(R Z4616 u107 107)⟩,⟨⟨Z864,(R (R (R Z5797 u48 48) u107 107) u112 112),Z864,Z864⟩,⟨(R u57 Z2086 57),Z7070,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6398,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2396 u102 102) u112 112),Z7518,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3715⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,Z6782,Z1614,Z1614⟩,⟨(R Z2689 u56 56),(R (R Z7764 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z4084⟩,⟨⟨(R Z676 u30 30),(R Z5712 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1834,Z6900,Z1834,Z1834⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4668 u48 48) u112 112)⟩,⟨⟨Z921,(R Z5834 u117 117),Z921,Z921⟩,⟨(R Z2159 u58 58),Z7198,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3443,(R (R (R Z4914 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5147 u84 84) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6522,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2541 121),Z7581,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R u65 Z428 65),(R Z5309 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),(R Z6808 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2792 62),Z7831,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z5738 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z6948,Z1893,Z1893⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨Z986,Z5958,Z986,Z986⟩,⟨Z2198,(R Z7253 u28 28),Z2198,Z2198⟩,Z3509,(R (R Z4984 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5028 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7358 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3611⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5177 u48 48) u84 84) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6690,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2619,Z7672,Z2619,Z2619⟩,Z3861⟩,⟨⟨Z547,(R (R Z5654 u102 102) u107 107),Z547,Z547⟩,⟨Z1753,Z6857,Z1753,Z1753⟩,(R u57 Z2939 57),(R (R Z4563 u48 48) u112 112)⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z5773 u48 48) u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7050,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3319,(R (R Z4854 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5056,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z6318,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2346 u125 125),(R Z7477 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3665⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5261 u48 48) u102 102) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1578 u27 27),Z6745,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2663 u116 116),(R Z7728 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3883⟩,⟨⟨(R u93 Z631 93),(R (R Z5688 u48 48) u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1814,Z6887,Z1814,Z1814⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u26 Z879 26),(R (R Z5803 u107 107) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,(R (R (R Z4883 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z6434,Z1182,Z1182⟩,⟨Z2420,(R (R Z7529 u28 28) u116 116),Z2420,Z2420⟩,Z3735⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5288 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1637,Z6789,Z1637,Z1637⟩,⟨Z2729,Z7797,Z2729,Z2729⟩,Z4100⟩,⟨⟨Z684,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z684,Z684⟩,⟨Z1846,Z6918,Z1846,Z1846⟩,Z3071,(R Z4679 u117 117)⟩,⟨⟨(R Z943 u27 27),(R (R Z5842 u48 48) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2164,Z7209,Z2164,Z2164⟩,Z3451,Z4925⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5152 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6554 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2556 u117 117),(R (R Z7595 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3800⟩,⟨⟨(R u26 Z446 26),(R Z5598 u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u65 Z1703 65),(R Z6816 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7851 u116 116),Z2825,Z2825⟩,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5743 u102 102) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6978,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R u126 Z3207 126),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z1044 u29 29),Z5982,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3522,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5010 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),Z6014,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2251,Z7282,Z2251,Z2251⟩,Z3545⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1376 91),Z6590,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2582 u58 58),Z7627,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3809⟩,⟨⟨Z473,Z5615,Z473,Z473⟩,⟨Z1720,(R Z6827 u116 116),Z1720,Z1720⟩,(R Z2850 u56 56),(R Z4516 u102 102)⟩,⟨⟨(R u7 Z725 7),(R Z5755 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1948 u40 40),(R Z6994 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3231,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5037 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z6154,Z1124,Z1124⟩,⟨Z2318,Z7437,Z2318,Z2318⟩,Z3620⟩,⟨⟨(R u7 Z308 7),(R Z5236 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6714,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2635,(R Z7690 u28 28),Z2635,Z2635⟩,Z3868⟩,⟨⟨Z555,(R Z5661 u102 102),Z555,Z555⟩,⟨(R Z1761 u102 102),Z6868,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2944 57),(R Z4590 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5785 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z7061,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5064 u84 84) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z6358,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2358 62),(R Z7491 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3677⟩,⟨⟨(R u7 Z336 7),(R Z5267 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1586 91),Z6758,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2674,(R Z7748 u28 28),Z2674,Z2674⟩,(R Z4012 u76 76)⟩,⟨⟨Z652,(R Z5694 u117 117),Z652,Z652⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,(R u57 Z3020 57),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5817 u48 48) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z7133 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422,(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5137 u84 84),Z161,Z161⟩,⟨(R u120 Z1212 120),Z6466,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z7551,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,Z3763⟩,⟨⟨(R u1 Z389 1),(R (R Z5297 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1655 u128 128),(R Z6796 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2745,(R Z7817 u116 116),Z2745,Z2745⟩,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩,⟨⟨Z693,(R Z5726 u102 102),Z693,Z693⟩,⟨(R u104 Z1855 104),(R Z6930 u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨Z973,(R (R (R Z5849 u48 48) u112 112) u117 117),Z973,Z973⟩,⟨Z2183,Z7231,Z2183,Z2183⟩,Z3472,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5016,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,Z6047,Z1082,Z1082⟩,⟨Z2258,Z7293,Z2258,Z2258⟩,Z3563⟩,⟨⟨Z265,(R (R (R Z5165 u48 48) u84 84) u112 112),Z265,Z265⟩,⟨(R u91 Z1387 91),Z6618,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2596,Z7639,Z2596,Z2596⟩,Z3825⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5626,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1729,Z6836,Z1729,Z1729⟩,(R u120 Z2859 120),(R (R (R Z4528 u48 48) u102 102) u112 112)⟩,⟨⟨Z772,Z5763,Z772,Z772⟩,⟨(R u7 Z1992 7),Z7021,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3256,(R (R (R Z4842 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z6194 u28 28),Z1128,Z1128⟩,⟨Z2330,Z7454,Z2330,Z2330⟩,Z3645⟩,⟨⟨(R u71 Z318 71),(R Z5247 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6724,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2656,Z7712,Z2656,Z2656⟩,Z3876⟩,⟨⟨Z564,Z5670,Z564,Z564⟩,⟨Z1787,Z6878,Z1787,Z1787⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4596 u48 48) u107 107) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5792 u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7067,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3353,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5071 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z6378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2380 126),(R Z7510 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u7 Z342 7),(R Z5273 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1594 93),Z6764,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2681,(R (R Z7757 u28 28) u116 116),Z2681,Z2681⟩,(R Z4028 u76 76)⟩,⟨⟨Z663,(R Z5704 u117 117),Z663,Z663⟩,⟨Z1827,Z6897,Z1827,Z1827⟩,(R u57 Z3032 57),(R (R (R Z4660 u48 48) u112 112) u117 117)⟩,⟨⟨(R Z915 u90 90),(R (R Z5822 u48 48) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2151,Z7159,Z2151,Z2151⟩,Z3430,(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5142 u84 84) u102 102),Z166,Z166⟩,⟨(R u120 Z1228 120),Z6506,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2512 57),(R Z7566 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R u65 Z418 65),Z5302,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z6805,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2781 62),Z7822,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4172 u84 84)⟩,⟨⟨Z702,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z702,Z702⟩,⟨(R Z1868 u116 116),Z6939,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4750 u76 76)⟩,⟨⟨Z980,(R Z5865 u117 117),Z980,Z980⟩,⟨Z2188,Z7242,Z2188,Z2188⟩,Z3503,Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),Z6102,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7301,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3569⟩,⟨⟨Z287,(R (R (R Z5173 u48 48) u84 84) u112 112),Z287,Z287⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z6646 u116 116),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2611,Z7667,Z2611,Z2611⟩,Z3858⟩,⟨⟨Z515,(R (R (R Z5634 u48 48) u112 112) u117 117),Z515,Z515⟩,⟨Z1741,(R Z6844 u28 28),Z1741,Z1741⟩,(R u120 (R u104 Z2920 104) 120),(R Z4551 u102 102)⟩,⟨⟨Z798,(R (R Z5769 u48 48) u112 112),Z798,Z798⟩,⟨(R u7 Z1997 7),Z7040,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4850 u76 76) u102 102) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5047 u117 117),Z35,Z35⟩,⟨(R u7 Z1137 7),(R Z6310 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2342 u125 125),(R Z7472 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3654⟩,⟨⟨(R u71 Z325 71),(R Z5258 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z6738 u28 28),Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z7719,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3880⟩,⟨⟨Z621,(R (R Z5676 u107 107) u117 117),Z621,Z621⟩,⟨Z1791,Z6884,Z1791,Z1791⟩,(R u121 Z2955 121),(R Z4617 u107 107)⟩,⟨⟨(R u26 Z873 26),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2089 57),(R Z7072 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R (R Z4875 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z6406,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,(R Z7520 u116 116),Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5281 u107 107) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6783 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2690,Z7776,Z2690,Z2690⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z677 u30 30),(R (R Z5713 u102 102) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1838,Z6910,Z1838,Z1838⟩,(R u121 Z3055 121),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R Z938 u27 27),(R (R Z5838 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2161 u58 58),Z7199,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3445,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5148 u84 84) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6526 u116 116),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z7584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3787⟩,⟨⟨(R u65 Z431 65),Z5312,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),Z6810,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7832 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4232⟩,⟨⟨(R u7 Z710 7),(R (R Z5739 u102 102) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,Z6955,Z1897,Z1897⟩,(R u126 Z3204 126),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112)⟩,⟨⟨Z989,Z5966,Z989,Z989⟩,⟨Z2207,Z7266,Z2207,Z2207⟩,Z3517,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5029 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z6115,Z1108,Z1108⟩,⟨(R (R Z2294 u76 76) u112 112),Z7377,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3613⟩,⟨⟨(R Z297 u102 102),(R Z5178 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1487 93),(R Z6694 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2620,Z7674,Z2620,Z2620⟩,Z3862⟩,⟨⟨Z548,(R Z5655 u102 102),Z548,Z548⟩,⟨Z1754,Z6859,Z1754,Z1754⟩,(R u57 Z2940 57),(R (R Z4564 u48 48) u112 112)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z5774,(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7051 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3321,(R (R (R Z4855 u76 76) u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5060 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z6326,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),(R Z7484 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3666⟩,⟨⟨(R u71 Z332 71),(R Z5262 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z6746 u116 116),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2664 u116 116),Z7729,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3886⟩,⟨⟨Z632,(R (R (R Z5689 u48 48) u112 112) u117 117),Z632,Z632⟩,⟨(R Z1815 u107 107),Z6888,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 (R u121 Z2992 121) 126),Z4627⟩,⟨⟨(R u26 Z882 26),(R Z5805 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z2115 121),Z7078,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385,(R (R (R Z4884 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z6442 u116 116),Z1193,Z1193⟩,⟨Z2441,Z7543,Z2441,Z2441⟩,Z3737⟩,⟨⟨(R u71 Z368 71),Z5290,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1638,Z6790,Z1638,Z1638⟩,⟨Z2735,Z7802,Z2735,Z2735⟩,Z4104⟩,⟨⟨Z685,(R (R (R Z5721 u102 102) u107 107) u117 117),Z685,Z685⟩,⟨Z1848,Z6920,Z1848,Z1848⟩,(R (R Z3092 u58 58) u64 64),Z4691⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2166,Z7211,Z2166,Z2166⟩,Z3454,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5153 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1372 91),(R (R Z6562 u28 28) u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2560,Z7605,Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u26 Z452 26),(R (R (R Z5601 u48 48) u102 102) u112 112),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u65 Z1704 65),Z6817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2836,(R Z4436 u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5748 u102 102) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6980 u116 116),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u126 Z3208 126),(R Z4778 u76 76)⟩,⟨⟨Z1046,Z5986,Z1046,Z1046⟩,⟨Z2244,Z7277,Z2244,Z2244⟩,Z3524,(R (R (R Z5005 u48 48) u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5011 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z6022 u116 116),Z1076,Z1076⟩,⟨Z2252,(R Z7288 u116 116),Z2252,Z2252⟩,Z3546⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5159 u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1377 91),(R Z6594 u116 116),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2584 u58 58),(R Z7628 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3818⟩,⟨⟨Z484,Z5616,Z484,Z484⟩,⟨Z1723,(R Z6829 u28 28),Z1723,Z1723⟩,(R u120 Z2856 120),(R Z4524 u102 102)⟩,⟨⟨Z758,(R Z5759 u107 107),Z758,Z758⟩,⟨Z1949,Z7003,Z1949,Z1949⟩,(R Z3232 u64 64),(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5038 u48 48) u112 112) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z6155,Z1125,Z1125⟩,⟨Z2320,(R Z7449 u28 28),Z2320,Z2320⟩,Z3633⟩,⟨⟨(R u7 Z315 7),(R (R Z5240 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6715,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2651,(R Z7691 u28 28),Z2651,Z2651⟩,Z3873⟩,⟨⟨Z557,(R (R Z5665 u48 48) u112 112),Z557,Z557⟩,⟨(R Z1763 u102 102),Z6870,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2945 57),(R Z4592 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),Z7062,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3341,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5065 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z6362 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2365 62),(R Z7499 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3679⟩,⟨⟨(R u7 Z337 7),(R (R Z5270 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1588,Z6760,Z1588,Z1588⟩,⟨Z2675,(R Z7750 u28 28),Z2675,Z2675⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z653,Z5696,Z653,Z653⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,(R u57 Z3021 57),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5818 u48 48) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,Z3425,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z5138 u84 84) u102 102),Z162,Z162⟩,⟨(R u120 Z1217 120),(R Z6486 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2453 u79 79) u107 107),Z7553,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3775⟩,⟨⟨(R u1 Z392 1),Z5298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1656 u128 128),Z6799,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2772,Z7819,Z2772,Z2772⟩,(R (R (R Z4164 u48 48) u84 84) u112 112)⟩,⟨⟨Z699,(R Z5727 u102 102),Z699,Z699⟩,⟨(R u104 Z1857 104),Z6932,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z3119 u116 116) u128 128),(R Z4745 u76 76)⟩,⟨⟨Z974,(R (R Z5852 u48 48) u112 112),Z974,Z974⟩,⟨Z2185,Z7232,Z2185,Z2185⟩,Z3498,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5017 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,Z6058,Z1088,Z1088⟩,⟨Z2262,Z7295,Z2262,Z2262⟩,Z3564⟩,⟨⟨Z267,(R Z5170 u84 84),Z267,Z267⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6622 u116 116),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2607 u116 116),(R Z7641 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3830⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5628 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1732,(R Z6837 u116 116),Z1732,Z1732⟩,(R u120 Z2860 120),(R Z4531 u102 102)⟩,⟨⟨Z779,(R Z5764 u117 117),Z779,Z779⟩,⟨(R u7 Z1993 7),Z7023,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5043 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z6226 u116 116),Z1129,Z1129⟩,⟨Z2334,Z7461,Z2334,Z2334⟩,Z3647⟩,⟨⟨(R u71 Z319 71),(R Z5249 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1541 126),Z6731,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2657,Z7714,Z2657,Z2657⟩,Z3877⟩,⟨⟨(R Z572 u28 28),(R Z5672 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1788,(R Z6879 u116 116),Z1788,Z1788⟩,(R u121 Z2949 121),(R Z4600 u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5795 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z7068,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,Z3355,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5072 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z6386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),Z7515,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3712⟩,⟨⟨(R u71 Z361 71),Z5275,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1597 91),Z6772,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2682,(R Z7758 u28 28),Z2682,Z2682⟩,(R Z4052 u84 84)⟩,⟨⟨Z667,(R (R (R Z5710 u48 48) u102 102) u112 112),Z667,Z667⟩,⟨Z1828,Z6898,Z1828,Z1828⟩,(R u121 Z3045 121),(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5826,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2154,Z7169,Z2154,Z2154⟩,Z3433,(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5143 u84 84) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z6510,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2518 57),(R Z7576 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3782⟩,⟨⟨(R u65 Z422 65),(R Z5303 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),Z6806,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),Z7829,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4212 u102 102)⟩,⟨⟨Z703,(R (R (R Z5736 u48 48) u102 102) u112 112),Z703,Z703⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,(R u62 Z3181 62),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z982,(R Z5871 u117 117),Z982,Z982⟩,⟨Z2194,Z7244,Z2194,Z2194⟩,Z3505,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5025 u107 107) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1102 u30 30),Z6106,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7305 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3570⟩,⟨⟨Z290,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z290,Z290⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6650,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2612 u116 116),Z7669,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3859⟩,⟨⟨(R Z519 u27 27),(R (R Z5636 u48 48) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1746,(R (R Z6846 u28 28) u116 116),Z1746,Z1746⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z5770 u48 48) u112 112) u117 117),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7043 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5052 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R Z6311 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2344 u125 125),Z7473,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3661⟩,⟨⟨(R u71 Z326 71),(R (R Z5259 u102 102) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1563,Z6741,Z1563,Z1563⟩,⟨(R Z2661 u116 116),Z7722,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩,⟨⟨(R Z623 u29 29),(R (R Z5680 u48 48) u112 112),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1797,Z6885,Z1797,Z1797⟩,(R u121 Z2956 121),(R Z4619 u107 107)⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u57 Z2091 57),Z7074,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378,(R (R (R Z4876 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5123 u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6418,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2413,Z7521,Z2413,Z2413⟩,Z3719⟩,⟨⟨(R u71 Z365 71),(R Z5283 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6785,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2691 u56 56),Z7781,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z4092⟩,⟨⟨Z680,(R Z5715 u102 102),Z680,Z680⟩,⟨(R Z1843 u40 40),Z6911,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u121 (R u91 Z3057 91) 121),(R (R Z4671 u48 48) u112 112)⟩,⟨⟨Z940,(R (R (R Z5839 u48 48) u112 112) u117 117),Z940,Z940⟩,⟨(R Z2162 u58 58),(R Z7200 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3446,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6538 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R Z7586 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R Z436 u89 89),(R Z5587 u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1700 65),Z6811,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7837,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4233⟩,⟨⟨(R u7 Z713 7),(R Z5741 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u102 102),(R Z6957 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z3205 126),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R Z996 u28 28),Z5970,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2210,Z7272,Z2210,Z2210⟩,Z3519,(R Z4991 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z6126,Z1113,Z1113⟩,⟨Z2295,Z7416,Z2295,Z2295⟩,Z3615⟩,⟨⟨(R Z298 u102 102),(R Z5181 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z6702 u116 116),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2623,(R Z7676 u116 116),Z2623,Z2623⟩,Z3863⟩,⟨⟨Z550,(R (R (R Z5656 u48 48) u102 102) u112 112),Z550,Z550⟩,⟨Z1758,Z6862,Z1758,Z1758⟩,(R u57 Z2941 57),Z4567⟩,⟨⟨Z811,(R Z5775 u117 117),Z811,Z811⟩,⟨(R u71 Z2016 71),Z7054,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322,(R (R Z4858 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5061 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z6338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,Z7485,Z2348,Z2348⟩,Z3670⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5263 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6748,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2668,(R Z7732 u116 116),Z2668,Z2668⟩,(R Z3976 u76 76)⟩,⟨⟨(R u93 Z635 93),(R (R Z5691 u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1816 u107 107),Z6889,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 (R u121 Z2996 121) 126),Z4644⟩,⟨⟨(R u26 Z884 26),(R Z5806 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2117 121),Z7079,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386,(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),Z6446,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z7548,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,Z3738⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5292 u48 48) u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1644,(R Z6791 u116 116),Z1644,Z1644⟩,⟨Z2740,(R Z7806 u116 116),Z2740,Z2740⟩,(R Z4108 u117 117)⟩,⟨⟨Z687,(R (R Z5723 u102 102) u107 107),Z687,Z687⟩,⟨(R u104 Z1849 104),Z6924,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4716 u117 117)⟩,⟨⟨(R u91 Z961 91),(R (R Z5845 u48 48) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2173,Z7216,Z2173,Z2173⟩,Z3456,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1373 91),Z6570,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2576,(R Z7616 u116 116),Z2576,Z2576⟩,Z3803⟩,⟨⟨(R u26 Z454 26),(R (R Z5604 u102 102) u117 117),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1706,(R Z6819 u28 28),Z1706,Z1706⟩,Z2840,(R (R Z4443 u48 48) u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R Z5749 u102 102) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u117 117),Z6986,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3209 126),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R Z1049 u29 29),(R Z5990 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2245,Z7279,Z2245,Z2245⟩,Z3528,(R Z5006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5014 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6030,Z1077,Z1077⟩,⟨Z2256,Z7289,Z2256,Z2256⟩,Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1384 91),Z6602,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2585 u58 58),Z7629,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3821⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1724,Z6831,Z1724,Z1724⟩,(R u120 Z2857 120),(R (R (R Z4526 u48 48) u102 102) u112 112)⟩,⟨⟨Z761,(R (R Z5761 u48 48) u112 112),Z761,Z761⟩,⟨Z1977,Z7016,Z1977,Z1977⟩,(R Z3233 u64 64),(R (R Z4838 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5040 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z6162 u116 116),Z1126,Z1126⟩,⟨Z2323,(R Z7450 u28 28),Z2323,Z2323⟩,Z3642⟩,⟨⟨(R u7 Z316 7),Z5241,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6716,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2652,(R Z7693 u28 28),Z2652,Z2652⟩,Z3874⟩,⟨⟨Z559,Z5666,Z559,Z559⟩,⟨(R Z1764 u102 102),Z6871,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z2946 57),(R (R (R Z4594 u48 48) u107 107) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5790 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),Z7064,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z6370,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2367 62),Z7500,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3707⟩,⟨⟨(R u7 Z339 7),Z5271,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6761,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2676,(R Z7753 u28 28),Z2676,Z2676⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨Z654,Z5697,Z654,Z654⟩,⟨Z1822,Z6894,Z1822,Z1822⟩,(R u57 Z3029 57),(R (R (R Z4658 u48 48) u112 112) u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5819 u48 48) u112 112) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2147,(R Z7150 u116 116),Z2147,Z2147⟩,Z3427,(R Z4893 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5139 u84 84) u102 102) u107 107),Z163,Z163⟩,⟨(R u120 Z1223 120),Z6498,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2507,(R Z7562 u116 116),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R u1 Z398 1),(R Z5299 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z6803,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),Z7820,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4168 u84 84)⟩,⟨⟨Z700,(R (R Z5728 u102 102) u117 117),Z700,Z700⟩,⟨Z1859,Z6934,Z1859,Z1859⟩,(R u62 (R u57 Z3125 57) 62),(R Z4746 u76 76)⟩,⟨⟨Z976,(R Z5858 u117 117),Z976,Z976⟩,⟨Z2186,Z7234,Z2186,Z2186⟩,Z3500,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5019,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1097 u30 30),(R Z6062 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2282,Z7299,Z2282,Z2282⟩,Z3566⟩,⟨⟨Z268,(R Z5171 u84 84),Z268,Z268⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6630,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2608 u116 116),(R Z7645 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3833⟩,⟨⟨Z493,(R (R Z5632 u48 48) u112 112),Z493,Z493⟩,⟨Z1736,Z6838,Z1736,Z1736⟩,(R Z2877 u117 117),(R (R Z4540 u102 102) u117 117)⟩,⟨⟨(R Z780 u48 48),Z5767,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u7 Z1995 7),(R Z7025 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3258 u125 125) u128 128),(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5045,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z6294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z7466 u116 116),Z2336,Z2336⟩,Z3649⟩,⟨⟨(R u71 Z321 71),Z5252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1542 126),Z6732,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2658,(R Z7716 u116 116),Z2658,Z2658⟩,Z3878⟩,⟨⟨Z599,(R (R (R Z5673 u48 48) u107 107) u112 112),Z599,Z599⟩,⟨Z1789,(R Z6881 u116 116),Z1789,Z1789⟩,(R u121 Z2951 121),(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z7069,Z2083,Z2083⟩,Z3357,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5119 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z6394 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2393 126),Z7516,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨(R u71 Z362 71),Z5276,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,Z6776,Z1606,Z1606⟩,⟨Z2686,(R Z7763 u28 28),Z2686,Z2686⟩,(R Z4080 u102 102)⟩,⟨⟨(R Z675 u30 30),(R Z5711 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1833,(R Z6899 u116 116),Z1833,Z1833⟩,(R u121 Z3046 121),(R (R Z4667 u48 48) u112 112)⟩,⟨⟨Z917,(R Z5833 u117 117),Z917,Z917⟩,⟨(R Z2157 u58 58),(R Z7192 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3441,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5146 u84 84) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6518,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R u65 Z424 65),(R Z5308 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6807,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),(R Z7830 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4216⟩,⟨⟨Z704,(R (R (R Z5737 u48 48) u102 102) u112 112),Z704,Z704⟩,⟨Z1879,(R Z6944 u116 116),Z1879,Z1879⟩,(R u62 Z3191 62),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z983,Z5954,Z983,Z983⟩,⟨Z2196,(R Z7246 u116 116),Z2196,Z2196⟩,Z3506,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5027 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z6110,Z1103,Z1103⟩,⟨(R (R Z2292 u76 76) u107 107),Z7337,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3609⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5176 u48 48) u84 84) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u91 Z1427 91),Z6670,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2613,(R Z7671 u116 116),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5637 u48 48) u112 112),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1752,(R Z6847 u28 28),Z1752,Z1752⟩,(R u57 Z2938 57),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z5772 u48 48) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7049,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3318,(R (R Z4853 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5053 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z6314,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2345 u125 125),Z7475,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3663⟩,⟨⟨(R u71 Z328 71),(R Z5260 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6744,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2662 u116 116),Z7727,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3882⟩,⟨⟨(R Z625 u29 29),(R (R Z5687 u48 48) u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1813 u107 107),Z6886,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2961 121),(R (R Z4623 u48 48) u112 112)⟩,⟨⟨Z877,(R (R (R Z5801 u48 48) u107 107) u112 112),Z877,Z877⟩,⟨(R u57 Z2093 57),Z7075,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3382,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5127 u84 84) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1177,Z6422,Z1177,Z1177⟩,⟨Z2415,(R Z7524 u28 28),Z2415,Z2415⟩,Z3733⟩,⟨⟨(R u71 Z366 71),(R (R Z5285 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2692 u56 56),Z7783,(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨Z682,(R Z5716 u102 102),Z682,Z682⟩,⟨(R u104 Z1845 104),Z6913,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 (R u91 Z3059 91) 121),Z4676⟩,⟨⟨(R Z942 u27 27),(R (R Z5841 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2163,Z7208,Z2163,Z2163⟩,Z3447,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z5151 u84 84),Z194,Z194⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6546 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩,⟨⟨Z440,(R (R Z5591 u48 48) u112 112),Z440,Z440⟩,⟨(R u65 Z1701 65),Z6815,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z7839,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4236⟩,⟨⟨(R u7 Z714 7),(R Z5742 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6976,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u126 Z3206 126),(R (R Z4773 u76 76) u102 102)⟩,⟨⟨Z1023,Z5974,Z1023,Z1023⟩,⟨Z2212,Z7274,Z2212,Z2212⟩,Z3521,(R (R Z4995 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5034,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z6130 u28 28),Z1114,Z1114⟩,⟨Z2310,Z7420,Z2310,Z2310⟩,Z3616⟩,⟨⟨(R u7 Z304 7),(R Z5182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z6710 u116 116),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2632,Z7682,Z2632,Z2632⟩,Z3864⟩,⟨⟨Z551,(R Z5657 u102 102),Z551,Z551⟩,⟨(R Z1759 u102 102),Z6863,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2942 57),Z4568⟩,⟨⟨(R u1 Z814 1),Z5777,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),Z7056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3325,(R (R (R Z4861 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5062 u84 84) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z6342 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2354 62),(R Z7486 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3674⟩,⟨⟨Z334,(R (R Z5264 u102 102) u117 117),Z334,Z334⟩,⟨(R u93 Z1583 93),(R Z6754 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2669,(R Z7742 u28 28),Z2669,Z2669⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u93 Z644 93),(R (R Z5692 u48 48) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1817 u107 107),Z6890,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z897,(R (R Z5812 u107 107) u117 117),Z897,Z897⟩,⟨(R u121 Z2119 121),(R Z7080 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388,(R (R (R Z4887 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),Z6450,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z7549,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,Z3739⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1649,Z6793,Z1649,Z1649⟩,⟨Z2741,(R Z7813 u116 116),Z2741,Z2741⟩,(R Z4124 u84 84)⟩,⟨⟨Z689,(R (R Z5724 u102 102) u107 107),Z689,Z689⟩,⟨(R u104 Z1851 104),Z6925,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4734 u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R Z5846 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2175,Z7223,Z2175,Z2175⟩,Z3458,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5156 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1374 91),Z6578,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2579,Z7617,Z2579,Z2579⟩,Z3805⟩,⟨⟨(R u26 Z456 26),(R Z5608 u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1712,Z6821,Z1712,Z1712⟩,(R Z2848 u56 56),(R Z4472 u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z5752 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,Z6988,Z1931,Z1931⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4830 u76 76)⟩,⟨⟨(R u93 Z1051 93),Z5994,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2246,Z7280,Z2246,Z2246⟩,Z3531,(R Z5007 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22331 ok22331)
