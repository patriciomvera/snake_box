import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105561572507659) (lf 90117) (lf 90117)) (node (lf 1008911880251736208) (lf 1026919679543509044) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1026932878448541828) (lf 134704133898320) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974509)) (node (node (lf 221195) (lf 8412526029114077249560) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 8412580091001303466042) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (lf 2007253)) (node (node (lf 1812127763) (lf 1035911485635477528) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1117009263874179144) (lf 132503030849709) (lf 132503030849709)) (node (lf 2023623) (lf 1071939182069088278) (lf 2023623) (lf 2023623)) (lf 3227927)) (node (node (lf 12416393353) (lf 9150503889449974857772) (lf 12416393353) (lf 12416393353)) (node (lf 102816283967642) (lf 9150666049822886068324) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 891820490707484740) (lf 15369789603) (lf 15369789603)) (lf 1026904286984699928))) (node (node (node (lf 1204359) (lf 1117004865827602443) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 105557948629046) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 675614717875765256) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343)) (node (node (lf 112711552835717) (lf 837753098406936600) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8855464078357723643962) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8781343810401557757964) (lf 14966972615) (lf 14966972615)) (lf 991336)) (node (node (lf 46732801155093) (lf 1116978477548355612) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 131949851967560) (lf 3691421747) (lf 3691421747)) (node (lf 16711852185) (lf 8781587012478017601562) (lf 16711852185) (lf 16711852185)) (lf 3309863)) (node (node (lf 837756402579759250) (lf 981883680853508148) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105565935485086) (lf 134699302060040) (lf 105565935485086) (lf 105565935485086)) (node (lf 1099008066820260004) (lf 7674728344649111994430) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1035913683047514123))) (node (node (node (lf 4630814725) (lf 1080987063388209163) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 8456306742) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 909828288926007304) (lf 120410282221763) (lf 120410282221763)) (lf 132507192107185)) (node (node (lf 81605370723245044590002182) (lf 8855301930079440338968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 8265096213702441074752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 855760901994168332) (lf 132506252353741) (lf 132506252353741)) (lf 17248952545)) (node (node (lf 117110136283269) (lf 954848891365916700) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 9150566961834990714964) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 909828290939273254) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 2080595991) (lf 8486367063997741006900) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 134702523662358) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1071964470836527172) (lf 135805189808295) (lf 135805189808295)) (lf 98965106786356))) (node (node (node (lf 581639) (lf 136347898544139) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 119855223881782) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 7674755336560062316552) (lf 114912724082885) (lf 114912724082885)) (lf 811059)) (node (node (lf 3288473609) (lf 9150503878454858579992) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1026926276613275712) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 8191246162823429537812) (lf 1728707) (lf 1728707)) (lf 3326217)) (node (node (lf 1677901844) (lf 954857684640120876) (lf 1677901844) (lf 1677901844)) (node (lf 16711688377) (lf 1008926171754922074) (lf 16711688377) (lf 16711688377)) (node (lf 15101321425) (lf 7231979454286396899370) (lf 15101321425) (lf 15101321425)) (lf 3309929)) (node (node (lf 10671595673) (lf 8265096207105371308084) (lf 10671595673) (lf 10671595673)) (node (lf 46734412161093) (lf 1103496269726875696) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642313) (lf 864793387331960843)))) (node (node (node (node (lf 548871) (lf 126452897726536) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 9150666023434607001652) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 7305541231908302716936) (lf 56630151028807) (lf 56630151028807)) (lf 16175177957)) (node (node (lf 42334217805837) (lf 837753097467379736) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1008908577555415098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 8781316788803793485836) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 119855223881800) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 7453250302382673575962) (lf 14966907031) (lf 14966907031)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 954857687458938924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1080990362862747750) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859779) (lf 936857586492899398) (lf 1859779) (lf 1859779)) (lf 1116976279532273688))) (node (node (node (lf 1597587) (lf 116556688949259) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1026926274868150326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 7674539163777948139528) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 8264979098121896673304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299309604) (lf 1035930177333149754) (lf 26391299309604) (lf 26391299309604)) (node (lf 53331750412361) (lf 7010528436916257636364) (lf 53331750412361) (lf 53331750412361)) (lf 2105589)) (node (node (lf 86321931657363) (lf 837755301054070812) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 9150539935839179931724) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083914) (lf 792723701350400036) (lf 51683154083914) (lf 51683154083914)) (lf 3178801)) (node (node (lf 1286173) (lf 1116991671687888948) (lf 1286173) (lf 1286173)) (node (lf 532542) (lf 1103472078054785036) (lf 532542) (lf 532542)) (node (lf 1892455) (lf 8781541996272953114686) (lf 1892455) (lf 1892455)) (lf 837764092583575563))) (node (node (node (lf 13221568645) (lf 1035953267681312868) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 1117004865827602486) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698537163) (lf 7231979435594699227144) (lf 14698537163) (lf 14698537163)) (lf 132507057660081)) (node (node (lf 1695889) (lf 954846689523990552) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150539929242110165056) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 909804097522712588) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 8855464061865049227292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 1008922873220038740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12913288357932668928030) (lf 1071957877524906022) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162443)) (node (node (lf 6375596055) (lf 918833285130944564) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103492969715548186) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 936857581124190278) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080962874132037643))) (node (node (node (lf 1630343) (lf 702645113209454616) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 123153758814262) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 999873891047030792) (lf 112713566560397) (lf 112713566560397)) (lf 2007267)) (node (node (lf 1187981) (lf 954846692342661144) (lf 1187981) (lf 1187981)) (node (lf 12819226795) (lf 9150666030031676768320) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 999880488116797460) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 12416393367) (lf 7084387488397454164012) (lf 12416393367) (lf 12416393367)) (node (lf 34638576050203) (lf 9150621008329054142554) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 936849889374634032) (lf 17248821471) (lf 17248821471)) (lf 3342703)) (node (node (lf 15101075615) (lf 954862085505450036) (lf 15101075615) (lf 15101075615)) (node (lf 97926090784102505085681668) (lf 134703463465030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040960203) (lf 981886979388424203)))) (node (node (node (node (lf 286739) (lf 136348502523976) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 954865381221548086) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 7305577260705321746440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906676909)) (node (node (lf 86321394720901) (lf 981868287690719256) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 102263037689914) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 6493947545257412608012) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 1035953265466703944) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843413) (lf 936849887898239002) (lf 1843413) (lf 1843413)) (lf 3326235)) (node (node (lf 102815008792731) (lf 9150611975841031946284) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672815) (lf 1103463281693196296) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 936859785516154954) (lf 57731139018789) (lf 57731139018789)) (lf 85765531074571))) (node (node (node (lf 872488965) (lf 1117012562409111563) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 112155286896694) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (lf 62129856913489)) (node (node (lf 253969) (lf 9150422813661565763608) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1026926274868215872) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 792710507210866700) (lf 62128917192781) (lf 62128917192781)) (lf 69826438225983)) (node (node (lf 117110136283283) (lf 864776898818342940) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 8486529206778466173004) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 855774096133701668) (lf 122610245066907) (lf 122610245066907)) (lf 3326257)) (node (node (lf 15944663597068) (lf 8855274923874838855732) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575601) (lf 1103490769752735756) (lf 12953575601) (lf 12953575601)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 1008900880973791243))) (node (node (node (lf 11074183301) (lf 1080990363466727526) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1026937269984591926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 7305793433487435923464) (lf 44535388921925) (lf 44535388921925)) (lf 1085498367919390896)) (node (node (lf 1433759) (lf 1035911484024619032) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 981890280339488832) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 828753600833699860) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 84022336846697872777953286) (lf 1116978477951549468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 531458844581576742) (lf 1026937271729553492) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123710025195679) (lf 8781505954281794551846) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 1564831) (lf 1116991671688036404) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 1103490771363348516) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 936859780147445834) (lf 66527500755045) (lf 66527500755045)) (lf 102258474139659))) (node (node (node (lf 9740205138888510980100) (lf 9150359763266782461976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 1117019159478976566) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (lf 2023635)) (node (node (lf 11879456905) (lf 9150593950447406153752) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1026932871938015304) (lf 16040583343) (lf 16040583343)) (node (lf 46734747664404) (lf 936849887629803542) (lf 46734747664404) (lf 46734747664404)) (lf 3244303)) (node (node (lf 10268876937) (lf 7822284272944942678060) (lf 10268876937) (lf 10268876937)) (node (lf 32438948806682) (lf 1026943868799320160) (lf 32438948806682) (lf 32438948806682)) (node (lf 17248821457) (lf 882802290967740464) (lf 17248821457) (lf 17248821457)) (lf 83571943604235)) (node (node (lf 12953297041) (lf 9150566944242804670516) (lf 12953297041) (lf 12953297041)) (node (lf 125907840311491) (lf 134706147819630) (lf 125907840311491) (lf 125907840311491)) (lf 16040878251) (lf 102263037575179)))) (node (node (node (node (lf 1106053) (lf 1026932871938015243) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1035930175722176566) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 666607518621007880) (lf 15503843527) (lf 15503843527)) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 1080947480969265176) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791339) (lf 9150566947541339553850) (lf 12550791339) (lf 12550791339)) (node (lf 16040730831) (lf 7453178237092054122508) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 1220629) (lf 864776894657511452) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1080990361923141704) (lf 16174686353) (lf 16174686353)) (node (lf 1843353) (lf 882790196339834906) (lf 1843353) (lf 1843353)) (lf 3162407)) (node (node (lf 120409073885339) (lf 837768490630168628) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 134702523547656) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383196708) (lf 1071971072872398928) (lf 57181383196708) (lf 57181383196708)) (lf 918820090991050763))) (node (node (node (lf 1409392645) (lf 1026943867054456843) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 125351037042742) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 792708308187611144) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129789796432)) (node (node (lf 647179) (lf 8043645190834743672856) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 7822338327135587500096) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 936849886958714892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826371108926)) (node (node (lf 117110136316053) (lf 9150503880653881835548) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179412) (lf 1035940072937799756) (lf 3557179412) (lf 3557179412)) (node (lf 122060489244826) (lf 828759099599880230) (lf 122060489244826) (lf 122060489244826)) (lf 3227973)) (node (node (lf 86322065875085) (lf 7822284277342989189172) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 1103478675661520916) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 909834883848290372) (lf 127008828350631) (lf 127008828350631)) (lf 94566456066059))) (node (node (node (lf 1105927) (lf 126452293746699) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 116556688949302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43985633099844) (lf 882780300735184904) (lf 43985633099844) (lf 43985633099844)) (lf 974947)) (node (node (lf 1187857) (lf 7822338305145354944536) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150593972437638709312) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 7674701299961603538964) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 10268893331) (lf 9150395803058917769260) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184565) (lf 9150666041026793046100) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 7674737338654227218470) (lf 1843297) (lf 1843297)) (lf 3342673)) (node (node (lf 14966579355) (lf 8855355988668131672116) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 134701315325990) (lf 15235375299) (lf 15235375299)) (lf 66527500755017) (lf 123151745204235))) (node (node (node (lf 10268778629) (lf 7527082313574408159256) (lf 10268778629) (lf 10268778629)) (node (lf 12416589961) (lf 136347898544182) (lf 12416589961) (lf 12416589961)) (node (lf 1062962225558880396) (lf 828743704692031500) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1728691)) (node (node (lf 14027202705) (lf 9150611964845915668504) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 112158642372680) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728711) (lf 882787997316579350) (lf 1728711) (lf 1728711)) (lf 3195157)) (node (node (lf 12416393365) (lf 981879282807144492) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 1117015861346893920) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806307) (lf 882809992917844030) (lf 6778806307) (lf 6778806307)) (lf 83571943997464)) (node (node (lf 15101075601) (lf 8855446060660679245876) (lf 15101075601) (lf 15101075601)) (node (lf 125907840311429) (lf 134703328591940) (lf 125907840311429) (lf 125907840311429)) (lf 130857723248810) (lf 1008911876090232843))))) (node (node (node (node (node (lf 155653) (lf 116557292929096) (lf 155653) (lf 155653)) (node (lf 1008911880251703440) (lf 8855473082258443518004) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1026937276495052932) (lf 1103512764549021776) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941733)) (node (node (lf 352267) (lf 8855247886883911794712) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 8486367067296275890234) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (lf 2007221)) (node (node (lf 5570224147) (lf 9150666008041444212760) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 116556688949320) (lf 12953460911) (lf 12953460911)) (node (lf 1630359) (lf 7231862351899992031258) (lf 1630359) (lf 1630359)) (lf 3277079)) (node (node (lf 1269787) (lf 918828890439909420) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1080989263351119972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892579) (lf 909834889216999492) (lf 1892579) (lf 1892579)) (lf 1035911486239457304))) (node (node (node (lf 1335431) (lf 112158642372619) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 954868679756480566) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 828747002958528520) (lf 57729796874311) (lf 57729796874311)) (lf 16175194319)) (node (node (lf 112711552966797) (lf 7527109335172172431384) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 738667311682322444) (lf 16040714439) (lf 16040714439)) (lf 16712130745)) (node (node (lf 46732801187861) (lf 85770363125788) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 136347898544200) (lf 3959857203) (lf 3959857203)) (node (lf 136354475966616) (lf 8781650062872800903194) (lf 136354475966616) (lf 136354475966616)) (lf 3326247)) (node (node (lf 981871590655615122) (lf 1008905279020384308) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015844126878) (lf 1103512759717183496) (lf 105015844126878) (lf 105015844126878)) (node (lf 1099004218327990436) (lf 882809987549134910) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080949679992307723))) (node (node (node (lf 9463472261) (lf 1117015861950873696) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 954875276826345526) (lf 12148056197) (lf 12148056197)) (node (lf 13758980291) (lf 936849886690279432) (lf 13758980291) (lf 13758980291)) (lf 141303419363537)) (node (node (lf 1187975) (lf 9150449835259330035736) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 8412670166292385923136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 7674728317161321299980) (lf 132505178579089) (lf 132505178579089)) (lf 17248952513)) (node (node (lf 6641530511650192507012) (lf 9150566931048665137180) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 981901275455766612) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 936849888703545382) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 4228112411) (lf 8855301945472603127860) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1103489670912180246) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 7674755370644922777670) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 98960878764043))) (node (node (node (lf 1122439) (lf 702645108377616408) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 1026943867054456886) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323595) (lf 909801898499457032) (lf 130306155323595) (lf 130306155323595)) (lf 679987)) (node (node (lf 5435957257) (lf 8043735262827291246616) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 8855473088855513284672) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 891794097059708948) (lf 1728659) (lf 1728659)) (lf 3178765)) (node (node (lf 1677885448) (lf 981879282806997036) (lf 1677885448) (lf 1677885448)) (node (lf 16711622809) (lf 8486529214475047567450) (lf 16711622809) (lf 16711622809)) (node (lf 17248821471) (lf 7453340383171314171946) (lf 17248821471) (lf 17248821471)) (lf 3342697)) (node (node (lf 12953313437) (lf 8412670159695316156468) (lf 12953313437) (lf 12953313437)) (node (lf 55530505183301) (lf 134701986414640) (lf 55530505183301) (lf 55530505183301)) (lf 13282196226605860044900) (lf 102263641669690)))) (node (node (node (node (lf 155659) (lf 126450682888203) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1080962875072053300) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 630578721601978376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175177933)) (node (node (lf 80999653353768227677749252) (lf 864774695634255896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 1026922976333332538) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 14161191059) (lf 810733698457960476) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1026943867054456904) (lf 11879686289) (lf 11879686289)) (node (lf 16577716375) (lf 7674611231267590848538) (lf 16577716375) (lf 16577716375)) (lf 3244315)) (node (node (lf 85232590957988797898440714) (lf 9150566939844758159404) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956087) (lf 1117019159881777254) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859747) (lf 999907981276201030) (lf 1859747) (lf 1859747)) (lf 83571944439832))) (node (node (node (lf 1597603) (lf 1008926169741606923) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1035933474257109046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 693629116385280008) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023)) (node (node (lf 918828892453732493) (lf 8412553050711841521688) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309580) (lf 9150666026733141884986) (lf 26391299309580) (lf 26391299309580)) (node (lf 62127843434569) (lf 7453250294686092181516) (lf 62127843434569) (lf 62127843434569)) (lf 2105581)) (node (node (lf 99516071190675) (lf 864776895194464284) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 9150566957436944203852) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083866) (lf 855785095276511268) (lf 51683154083866) (lf 51683154083866)) (lf 3211569)) (node (node (lf 15944730714125) (lf 98964502659124) (lf 15944730714125) (lf 15944730714125)) (node (lf 532528) (lf 1103475376589717516) (lf 532528) (lf 532528)) (node (lf 61029942616135) (lf 936853183077679166) (lf 61029942616135) (lf 61029942616135)) (lf 918828887084204043))) (node (node (node (lf 10000375941) (lf 1035953265466703883) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 112158642372662) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 7305766411889671651336) (lf 14698504387) (lf 14698504387)) (lf 141303419117745)) (node (node (lf 1302663) (lf 981868287690866712) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 954868682575216704) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 8781559983183671934988) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 9150611967044938924060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 8486529211176512684116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913288357382577569822) (lf 7231979452087373643814) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195211)) (node (node (lf 6375858207) (lf 1008905279020531764) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1103475378200330276) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 999907975907491910) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116991671687872519))) (node (node (node (lf 1122313) (lf 774702702415675416) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 1035953265466703926) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 1071931485487693832) (lf 130306155323589) (lf 130306155323589)) (lf 2007251)) (node (node (lf 11879456909) (lf 9150566928849641881624) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1080969472141819968) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1071938082557460500) (lf 46734814781461) (lf 46734814781461)) (lf 3293453)) (node (node (lf 1253527) (lf 9150422824656682041388) (lf 1253527) (lf 1253527)) (node (lf 34088820293674) (lf 9150666044325327929434) (lf 34088820293674) (lf 34088820293674)) (node (lf 17248821457) (lf 7453340386469849055280) (lf 17248821457) (lf 17248821457)) (lf 3252619)) (node (node (lf 10537345169) (lf 8265123228703135580212) (lf 10537345169) (lf 10537345169)) (node (lf 97926681079912863791333380) (lf 134703731900490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960171) (lf 1035930175722176523)))) (node (node (node (node (lf 548883) (lf 9060728904) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 981886979388424246) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 7453151213295266594824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906480301)) (node (node (lf 95117487743109) (lf 1008889885857595416) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431523) (lf 7822338323837052616762) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 7010456379322219577356) (lf 14027448523) (lf 14027448523)) (lf 16712130791)) (node (node (lf 12013756563) (lf 9150395794262824747036) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1080989262411497544) (lf 132503030833297) (lf 132503030833297)) (node (lf 2040021) (lf 7674701303260138422298) (lf 2040021) (lf 2040021)) (lf 3195173)) (node (node (lf 120407194837147) (lf 9150620983040286703660) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 1103464381204840456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57181383442500) (lf 111063023288394) (lf 57181383442500) (lf 57181383442500)) (lf 837755296490422283))) (node (node (node (lf 1409359877) (lf 119855223881735) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 116553870278710) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 7674593206973476683784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913457)) (node (node (lf 385041) (lf 837753102030815256) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 1035933474257174592) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 882806691430170636) (lf 62128917192777) (lf 62128917192777)) (lf 69826908110942)) (node (node (lf 86321931657349) (lf 1026906483658915868) (lf 86321931657349) (lf 86321931657349)) (node (lf 837768498751226002) (lf 8855464088253328293964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 7674728330355460833316) (lf 122610245001371) (lf 122610245001371)) (lf 3244351)) (node (node (lf 1946320908) (lf 9150422829054728552500) (lf 1946320908) (lf 1946320908)) (node (lf 141300197744817) (lf 1103496267310956556) (lf 141300197744817) (lf 141300197744817)) (node (lf 4353927054535982596134) (lf 8191246189211708604484) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035922479140667403))) (node (node (node (lf 13221666949) (lf 1080990361923141643) (lf 13221666949) (lf 13221666949)) (node (lf 56628540137507) (lf 1035944469373550646) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 7453367386077380771848) (lf 44535388921869) (lf 44535388921869)) (lf 9445818464107209818288)) (node (node (lf 1695903) (lf 1080947480969412632) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 747678908983590932) (lf 6107603027) (lf 6107603027)) (lf 3285391)) (node (node (lf 10256524826167014998022) (lf 7084360466799689891884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 531458844581576726) (lf 8855473099850629562452) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14967070927) (lf 7305793449980110340134) (lf 14967070927) (lf 14967070927)) (lf 3178833)) (node (node (lf 1826975) (lf 98964502806580) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 1103496268921569316) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 999913473465630800) (lf 57731273498697) (lf 57731273498697)) (lf 105557411676171))) (node (node (node (lf 9740205143286557491204) (lf 774702707247513624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 126452293746742) (lf 12416589989) (lf 12416589989)) (node (lf 1062963875027697860) (lf 6124985642184786214924) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023603)) (node (node (lf 14026940553) (lf 1008889887871205400) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1035940071326974024) (lf 1450033) (lf 1450033)) (node (lf 5704810516) (lf 101165136936982) (lf 5704810516) (lf 5704810516)) (lf 3260687)) (node (node (lf 1253525) (lf 8855301941074556616748) (lf 1253525) (lf 1253525)) (node (lf 105015911276715) (lf 9150621011627589025888) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 7674737344151785357360) (lf 1859683) (lf 1859683)) (lf 9060139019)) (node (node (lf 15100780689) (lf 981883683269722164) (lf 15100780689) (lf 15100780689)) (node (lf 125908377182403) (lf 134702925938750) (lf 125908377182403) (lf 125908377182403)) (lf 16040681643) (lf 105562176553024)))) (node (node (node (node (lf 1204357) (lf 1035940071326973963) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1080966172666970166) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 828744803935240200) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13503521126143398363182)) (node (node (lf 112711552868493) (lf 1116976278525100056) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 8412724206189379584058) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 7674539165976971395084) (lf 13893198023) (lf 13893198023)) (lf 8121139304)) (node (node (lf 29139004465171) (lf 85766739247132) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 1117019159478976584) (lf 132504104607889) (lf 132504104607889)) (node (lf 2039961) (lf 7674755346455666966554) (lf 2039961) (lf 2039961)) (lf 3211559)) (node (node (lf 120407194820755) (lf 864790088797044788) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935583406) (lf 1103489669972656136) (lf 105565935583406) (lf 105565935583406)) (node (lf 125909316706469) (lf 122058139566174) (lf 125909316706469) (lf 125909316706469)) (lf 981870486713761803))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 126450682888246) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 855785093397463048) (lf 113813212455107) (lf 113813212455107)) (lf 62129789796400)) (node (node (lf 385055) (lf 8265006119719660945432) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 8855355995265201438784) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 101164465848332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17249018097)) (node (node (lf 99516339626117) (lf 8043735265026314502172) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140413874196) (lf 9150666036628746534988) (lf 29140413874196) (lf 29140413874196)) (node (lf 122060489179290) (lf 855785095410728998) (lf 122060489179290) (lf 122060489179290)) (lf 3342661)) (node (node (lf 10537312397) (lf 8043645206227906461748) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 134702523645972) (lf 17248559289) (lf 17248559289)) (node (lf 135805726941383) (lf 8191291225207982391364) (lf 135805726941383) (lf 135805726941383)) (lf 98959670804491))) (node (node (node (lf 73735) (lf 1117024658043895920) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 1026940568519524406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099788) (lf 7674737322161552801800) (lf 43985633099788) (lf 43985633099788)) (lf 974931)) (node (node (lf 1140957193) (lf 8265060162915189489688) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1008911878103760960) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 855765300040679444) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 711652314142883974) (lf 837764092583657516) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 1080980467258097748) (lf 12416622745) (lf 12416622745)) (node (lf 6510329936) (lf 891803992664358950) (lf 6510329936) (lf 6510329936)) (lf 3277151)) (node (node (lf 12819095703) (lf 9150503893848021368884) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1103478677137915946) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642341) (lf 131948911968267))) (node (node (node (lf 10268844169) (lf 7822230218754297856024) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 864793387868880954) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062963875027648652) (lf 7010429357724455305228) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1108019663920054450)) (node (node (lf 1204243) (lf 1026904286380720152) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1026937269984591944) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1827015) (lf 7674737329858134196246) (lf 1827015) (lf 1827015)) (lf 3277077)) (node (node (lf 12416393353) (lf 1116987273641525292) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 8855473108646722584676) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 891817192172601406) (lf 15504023779) (lf 15504023779)) (lf 918817895927611416)) (node (node (lf 864778000343957648) (lf 9150593965840568942644) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 125908377182341) (lf 1103496271203270726) (lf 125908377182341) (lf 125908377182341)) (lf 130857723052202) (lf 1035933474257109003))))) (node (node (node (node (node (lf 286725) (lf 125353386082376) (lf 286725) (lf 286725)) (node (lf 1008911880117485712) (lf 9150620987438333214772) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 8412670172895966150788) (lf 134706147213416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941709)) (node (node (lf 614411) (lf 9150395792063801491480) (lf 614411) (lf 614411)) (node (lf 101166882259080) (lf 8855301948771138011194) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 8191020978444014092300) (lf 7449747535) (lf 7449747535)) (lf 2023543)) (node (node (lf 10134659219) (lf 1080947481909264408) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 1026940568519524424) (lf 16174686383) (lf 16174686383)) (node (lf 2023575) (lf 828753601236353050) (lf 2023575) (lf 2023575)) (lf 3293463)) (node (node (lf 50031738724379) (lf 8265096202707324796972) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1117018060370149476) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 936856486981271620) (lf 15504007363) (lf 15504007363)) (lf 1080947482513244184))) (node (node (node (lf 1597575) (lf 1026937269984591883) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 981890277923356726) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 7231817306008113594376) (lf 44535120453641) (lf 44535120453641)) (lf 16175194287)) (node (node (lf 774704907479523460) (lf 7822257240352062128152) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 1026922978078392378) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (lf 17249018041)) (node (node (lf 46732801122309) (lf 7084387479601361141788) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 8486457149184428113996) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 828753601907441700) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 981886983952629915) (lf 1035926877187260468) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581121) (lf 1103463281961631756) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7674737351848366751806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116978477548142603))) (node (node (node (lf 10000343173) (lf 1117015860944044043) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 1035940071326974006) (lf 15369412773) (lf 15369412773)) (node (lf 14698520779) (lf 999900281473581064) (lf 14698520779) (lf 14698520779)) (lf 141303419363505)) (node (node (lf 1302673) (lf 864774699795087384) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 8486457142587358347328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 7453376395475658784780) (lf 132506252353681) (lf 132506252353681)) (lf 17248821441)) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 8412724220483030745172) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 999900283486847014) (lf 69825498701855) (lf 69825498701855)) (lf 3293511)) (node (node (lf 6375596059) (lf 9150449850652492824628) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 134700241584150) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 8191264204709729747014) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918833285130780683))) (node (node (node (lf 1237127) (lf 8412417942723020161048) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 1080987063388209206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8191291192222633558024) (lf 114912724082829) (lf 114912724082829)) (lf 64877763379250)) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 9150620994035402981440) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 909808495569223700) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 10268893333) (lf 1116987273641377836) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120764056) (lf 8855464095949909688410) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1843423) (lf 855777394668585002) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 15100797085) (lf 8855392017465150701620) (lf 15100797085) (lf 15100797085)) (node (lf 55531042054213) (lf 134702926594110) (lf 55531042054213) (lf 55531042054213)) (lf 13282160193960349040712) (lf 918836583665713163)))) (node (node (node (node (lf 286731) (lf 131950455947336) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1116991672091082804) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 6124985639985762959368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177901)) (node (node (lf 81000833945388945089052676) (lf 83567715991576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520702000933650442) (lf 1080966172667084858) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 6125012663782550487052) (lf 6375989319) (lf 6375989319)) (lf 8523800679)) (node (node (lf 10403111059) (lf 8043591149838238384156) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 1117015860944044104) (lf 16174686381) (lf 16174686381)) (node (lf 16577519767) (lf 7674638252865355120666) (lf 16577519767) (lf 16577519767)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 9150593961442522431532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1117024657439916144) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 108864000032838) (lf 1876069) (lf 1876069)) (lf 774704900767711243))) (node (node (node (lf 873787397950718084) (lf 1035947767908483083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 1116998268757737526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 738665112659066888) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317645164718)) (node (node (lf 918828892453707908) (lf 8486340027006813945880) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741830492172) (lf 1116994970625966138) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750395977) (lf 765688909446594572) (lf 53331750395977) (lf 53331750395977)) (lf 2007277)) (node (node (lf 99516339626131) (lf 8043645193033766928412) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 8412724216084984234060) (lf 12148170899) (lf 12148170899)) (node (lf 51683154018330) (lf 936849888569327652) (lf 51683154018330) (lf 51683154018330)) (lf 3244337)) (node (node (lf 1946370068) (lf 7084387492795500675124) (lf 1946370068) (lf 1946370068)) (node (lf 106115691389105) (lf 1103478675124649996) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 8781587032269226901566) (lf 61029942616103) (lf 61029942616103)) (lf 954857684640038923))) (node (node (node (lf 11074117765) (lf 1080989262411497483) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 981901273039798326) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 7674701293364533772296) (lf 981897982156300482) (lf 981897982156300482)) (lf 1153054011731837136)) (node (node (lf 1433735) (lf 1008889885857742872) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8412697187890150195264) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 936825695286984716) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 9150620974244193681436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 8855464092651374805076) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321435) (lf 7305766428382346068006) (lf 15101321435) (lf 15101321435)) (lf 3244363)) (node (node (lf 1302683) (lf 1026919677798449204) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1071965570348154950) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116991671687872523))) (node (node (node (lf 9739988966106397196292) (lf 7084324427007554584600) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 1117018059967332406) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 5534689831825006821388) (lf 114912724033677) (lf 114912724033677)) (lf 2007219)) (node (node (lf 14026940557) (lf 981868290106933272) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1116998269160849472) (lf 12819226791) (lf 12819226791)) (node (lf 5704925252) (lf 828753600967917590) (lf 5704925252) (lf 5704925252)) (lf 3162383)) (node (node (lf 10268893321) (lf 837764097147093036) (lf 10268893321) (lf 10268893321)) (node (lf 34088820293658) (lf 1117012562812010586) (lf 34088820293658) (lf 34088820293658)) (node (lf 1843409) (lf 855780693203468336) (lf 1843409) (lf 1843409)) (lf 3187075)) (node (node (lf 12953297049) (lf 8412697181293080428596) (lf 12953297049) (lf 12953297049)) (node (lf 97926681115943860034904068) (lf 134704134553680) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15906463915) (lf 1080966172666970123)))) (node (node (node (node (lf 548899) (lf 8456306699) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1008908577555300406) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 7674512142180183867400) (lf 13893165251) (lf 13893165251)) (lf 1957999)) (node (node (lf 112709673787525) (lf 1026904284635512856) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234467) (lf 9150539925943575281722) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 7231817308207136849932) (lf 14027448519) (lf 14027448519)) (lf 2040055)) (node (node (lf 14161240211) (lf 810733703289798684) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1117018059967332424) (lf 12953460881) (lf 12953460881)) (node (lf 1745049) (lf 7305793443383040573466) (lf 1745049) (lf 1745049)) (lf 3227941)) (node (node (lf 102814874558611) (lf 9150666019036560490540) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1103472077786349576) (lf 106115691405487) (lf 106115691405487)) (node (lf 57181383442468) (lf 999913478834339920) (lf 57181383442468) (lf 57181383442468)) (lf 864776894657298443))) (node (node (node (lf 2483101701) (lf 119855223881739) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 119852807815222) (lf 15369281699) (lf 15369281699)) (node (lf 12175202411205714526218) (lf 747672311913824264) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129856716849)) (node (node (lf 647185) (lf 864774696171208728) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1116998268757803072) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 891813890684928012) (lf 53331750363153) (lf 53331750363153)) (lf 69826908110910)) (node (node (lf 99516339658901) (lf 1116978477548503068) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9150611993433217990732) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 936838889426518052) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 10537361557) (lf 837768495193604148) (lf 10537361557) (lf 10537361557)) (node (lf 17248559295) (lf 134699570495500) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526599) (lf 891820485338775620) (lf 131407143526599) (lf 131407143526599)) (lf 1080958476085461003))) (node (node (node (lf 13221798021) (lf 1117019160485757030) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1080980466318344246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 7674728314962298044424) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731607728)) (node (node (lf 1695919) (lf 1116976278525247512) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 936849887495585812) (lf 5704933443) (lf 5704933443)) (lf 3318163)) (node (node (lf 10256632915856673923078) (lf 810742495758942252) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953526453) (lf 9150621005030519259220) (lf 12953526453) (lf 12953526453)) (node (lf 14967070879) (lf 7674728331454972461094) (lf 14967070879) (lf 14967070879)) (lf 3211601)) (node (node (lf 10671579287) (lf 8265060178308352278580) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 134701181108260) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 1071971067906293840) (lf 66528037642343) (lf 66528037642343)) (lf 9060286518))) (node (node (node (lf 9740205143287027277830) (lf 810731499434704920) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 1117024657037197366) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 6272559594774731063308) (lf 936861435992506508) (lf 936861435992506508)) (lf 1859795)) (node (node (lf 1450129) (lf 8486529178191163850776) (lf 1450129) (lf 1450129)) (node (lf 62126769446957) (lf 1080976068271767624) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 855766399552307222) (lf 14295802005) (lf 14295802005)) (lf 3293455)) (node (node (lf 101715094446217) (lf 9150449846254446313516) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 9150666047623862812768) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 891809490222497840) (lf 6913040483) (lf 6913040483)) (lf 83571943850008)) (node (node (lf 15101075613) (lf 8412724202890844700724) (lf 15101075613) (lf 15101075613)) (node (lf 125908377247941) (lf 1103490773510832196) (lf 125908377247941) (lf 125908377247941)) (lf 15235375275) (lf 918839882200645643)))) (node (node (node (node (lf 1335429) (lf 1080976069815566412) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1116994970222805046) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 7305586267904576503816) (lf 44535120453701) (lf 44535120453701)) (lf 13503584177088541343790)) (node (node (lf 95118293049477) (lf 83571339870232) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 9150593969139103825978) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 8191048000041778364428) (lf 14966972619) (lf 14966972619)) (lf 8121139304)) (node (node (lf 29139004497941) (lf 954848888547098652) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 126452293746760) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950549) (lf 8191291202118238208026) (lf 16711950549) (lf 16711950549)) (lf 3227943)) (node (node (lf 120409073901723) (lf 98960878780468) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583390) (lf 1103490769484300296) (lf 105565935583390) (lf 105565935583390)) (node (lf 130307497435301) (lf 130854232637544) (lf 130307497435301) (lf 130307497435301)) (lf 1008892084880637963))) (node (node (node (lf 4630618117) (lf 1035951066443415563) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 131948912115766) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 882806691161735176) (lf 120410416455883) (lf 120410416455883)) (lf 62129789599792)) (node (node (lf 647199) (lf 8412580072309605793816) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 9150503900445091135552) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 7231979437793722482700) (lf 132505178595533) (lf 132505178595533)) (lf 17249018081)) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557064724) (lf 1080976069211586636) (lf 3557064724) (lf 3557064724)) (node (lf 120410617757850) (lf 882806693175001126) (lf 120410617757850) (lf 120410617757850)) (lf 3162439)) (node (node (lf 86321998758028) (lf 8265006135112823734324) (lf 86321998758028) (lf 86321998758028)) (node (lf 17248559281) (lf 1103489670777962516) (lf 17248559281) (lf 17248559281)) (node (lf 135805726941351) (lf 936856481612562500) (lf 135805726941351) (lf 135805726941351)) (lf 837768490630152203))) (node (node (node (lf 188423) (lf 1117024657037197323) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1080983764853276726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336164282380) (lf 8191246156226359771144) (lf 42336164282380) (lf 42336164282380)) (lf 974899)) (node (node (lf 3288473613) (lf 8412634115505134338072) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855464081656258527296) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 882786897804951572) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 1253401) (lf 864785690750533676) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1117009264277127252) (lf 16711622837) (lf 16711622837)) (node (lf 794718) (lf 792726999885283370) (lf 794718) (lf 794718)) (lf 3318163)) (node (node (lf 14966579351) (lf 918833288486420532) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 134702523875376) (lf 1613893) (lf 1613893)) (lf 62129454227529) (lf 136347495350283))) (node (node (node (lf 684626317392527492) (lf 8043591147639215128600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101166882275492) (lf 7822284280641524072506) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 1543675923) (lf 8855473066865280729112) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1035944469373550664) (lf 11879702701) (lf 11879702701)) (node (lf 2023647) (lf 891795196571336726) (lf 2023647) (lf 2023647)) (lf 3162391)) (node (node (lf 1253513) (lf 94566456295468) (lf 1253513) (lf 1253513)) (node (lf 104466155454618) (lf 9150621013826612281444) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876195) (lf 936853188446388286) (lf 1876195) (lf 1876195)) (lf 954846692946640920)) (node (node (lf 1008893188419813520) (lf 1008905281033994292) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1026937276964839618) (lf 134703462809670) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 129757540335786) (lf 1080969471201902603))))) (node (node (node (node (node (lf 548869) (lf 125351037042699) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1035926878798266420) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 5460866824533992112136) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941677)) (node (node (lf 1155085) (lf 810731504266543128) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9150449853951027707962) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 666609717644263436) (lf 5302214727) (lf 5302214727)) (lf 8523817079)) (node (node (lf 10403094675) (lf 1116976278928293912) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 1117012562409111624) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967005383) (lf 828755800259641370) (lf 14967005383) (lf 14967005383)) (lf 3326231)) (node (node (lf 85231410240267290920763402) (lf 9150539918246993887276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9150666050922397696102) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 107764488405060) (lf 15504007331) (lf 15504007331)) (lf 1116976278524854279))) (node (node (node (lf 1335443) (lf 1117009263874179083) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 1008911876090232886) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259986953) (lf 7305604282303086018568) (lf 57729259986953) (lf 57729259986953)) (lf 132507192058031)) (node (node (lf 918820095555379332) (lf 8043618169236979400728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7453232280287582666764) (lf 1712209) (lf 1712209)) (lf 1153058410315284664)) (node (node (lf 83418980732527781374738436) (lf 9150422815860589019164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 8855392030659290234956) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 765702103586127908) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 981886983952621714) (lf 1080962874132054068) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362584112) (lf 1103466580496564236) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820014244) (lf 891817186803892286) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 85770362912779))) (node (node (node (lf 11074084997) (lf 123153758814219) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 1080976068271767606) (lf 15369281669) (lf 15369281669)) (node (lf 13893198019) (lf 101164197412872) (lf 13893198019) (lf 13893198019)) (lf 132507191877809)) (node (node (lf 1433745) (lf 918817891968155672) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 8855392024062220468288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 8191264172823892541452) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1157561459784024256)) (node (node (lf 7822230220957885309074) (lf 1008892086894460956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 9150593983432754987092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393756454942) (lf 101166210678822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663)) (node (node (lf 4228112407) (lf 864790092957876276) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1103475377529241626) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 8191291226307494019142) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035926877187244043))) (node (node (node (lf 1368199) (lf 9150287705672744402968) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 1117015860944044086) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871749) (lf 936823496263729160) (lf 130305886871749) (lf 130305886871749)) (lf 2023669)) (node (node (lf 9731940489) (lf 9150539907251877609496) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1035933475868033088) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 936830093333495828) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 10268893321) (lf 94566456148012) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 9150612001129799385178) (lf 1531963) (lf 1531963)) (node (lf 15101321425) (lf 1071950177185366058) (lf 15101321425) (lf 15101321425)) (lf 3309935)) (node (node (lf 12953313433) (lf 9150539922645040398388) (lf 12953313433) (lf 12953313433)) (node (lf 55531042086981) (lf 134703329247300) (lf 55531042086981) (lf 55531042086981)) (lf 13282196226605860044872) (lf 954865381221548043)))) (node (node (node (node (lf 548875) (lf 136347495497735) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 102259413696566) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 7010429355525432049672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906676941)) (node (node (lf 81000834017446539126980612) (lf 954846689523843096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1116994970222919738) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (lf 8523800631)) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 123153758814280) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568218308758) (lf 8191147086930162090010) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293467)) (node (node (lf 87421711769747) (lf 1008900882987483180) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 1103458883646619656) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139264581) (lf 1071965575314260038) (lf 57731139264581) (lf 57731139264581)) (lf 810733698323546123))) (node (node (node (lf 1089541) (lf 1080983764853276683) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 105561572507702) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 828753600028393480) (lf 57729796874249) (lf 57729796874249)) (lf 1974385)) (node (node (lf 139275) (lf 8855274908481676066840) (lf 139275) (lf 139275)) (node (lf 26391299260428) (lf 954868679756546112) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843418185) (lf 828759097855049740) (lf 62127843418185) (lf 62127843418185)) (lf 17181868268)) (node (node (lf 117108525670547) (lf 9150449837458353291292) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 9150593979034708475980) (lf 12550824099) (lf 12550824099)) (node (lf 50033282596890) (lf 7231979450987862016036) (lf 50033282596890) (lf 50033282596890)) (lf 3309873)) (node (node (lf 1946370060) (lf 8264979113515059462196) (lf 1946370060) (lf 1946370060)) (node (lf 12953575609) (lf 134702523580428) (lf 12953575609) (lf 12953575609)) (node (lf 57731273252903) (lf 1071961172301643838) (lf 57731273252903) (lf 57731273252903)) (lf 981879282806915083))) (node (node (node (lf 13221601413) (lf 1117018059967332363) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1008922871206674486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 855758702970912776) (lf 1679437) (lf 1679437)) (lf 1153054011731837104)) (node (node (lf 1695879) (lf 1026904284635660312) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150566950839874437184) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898653840) (lf 1071933684510949388) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3252619)) (node (node (lf 30238650343447) (lf 9150666010240467468316) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 855775195645329446) (lf 123710025195727) (lf 123710025195727)) (lf 3260747)) (node (node (lf 1302679) (lf 1080962874132201524) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 134702523777060) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 8191291228506517274698) (lf 62129454243941) (lf 62129454243941)) (lf 98964502642699))) (node (node (node (lf 79791760533807327459983364) (lf 774702703623634968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 125352782102582) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323533) (lf 5682263784414951669772) (lf 130306155323533) (lf 130306155323533)) (lf 2023651)) (node (node (lf 1187977) (lf 8855446045267516456984) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 981896874993221704) (lf 16040452263) (lf 16040452263)) (node (lf 5704925204) (lf 891813891356016662) (lf 5704925204) (lf 5704925204)) (lf 3211535)) (node (node (lf 12416393367) (lf 864785691287486508) (lf 12416393367) (lf 12416393367)) (node (lf 34088820228122) (lf 9150612004428334268512) (lf 34088820228122) (lf 34088820228122)) (node (lf 2105569) (lf 7674728336952530599984) (lf 2105569) (lf 2105569)) (lf 3219847)) (node (node (lf 15100780697) (lf 8855419039062914973748) (lf 15100780697) (lf 15100780697)) (node (lf 117111747289283) (lf 16443179112) (lf 117111747289283) (lf 117111747289283)) (lf 16040878283) (lf 1116994970222805003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1026922976333217846) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 8191020976244990836744) (lf 15503777987) (lf 15503777987)) (lf 69826572574823)) (node (node (lf 95118293082253) (lf 1035911484024471576) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550774955) (lf 954865384040333370) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 7305604284502109274124) (lf 14966989007) (lf 14966989007)) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 837755296490635292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 125352782102600) (lf 16174817457) (lf 16174817457)) (node (lf 2040033) (lf 7674728324857902694426) (lf 2040033) (lf 2040033)) (lf 3309861)) (node (node (lf 120407060603027) (lf 1116987274044571692) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 1103478674856214536) (lf 106115691405471) (lf 106115691405471)) (node (lf 55531914428452) (lf 114361558171728) (lf 55531914428452) (lf 55531914428452)) (lf 85766739034123))) (node (node (node (lf 4630585349) (lf 1026943869403299936) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 123151745351734) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175256455500821782538) (lf 7305703361494888349704) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 62129454063665)) (node (node (lf 385035) (lf 7527136356769936703512) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 105561572573248) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 909828289194442764) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826907979838)) (node (node (lf 99516071190661) (lf 85770363273244) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557179428) (lf 9150621000632472748108) (lf 3557179428) (lf 3557179428)) (node (lf 122060489244874) (lf 828755801064947750) (lf 122060489244874) (lf 122060489244874)) (lf 3195205)) (node (node (lf 10537361549) (lf 864790089333997620) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 1103472078591655956) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 7674755369545411149892) (lf 131407143526567) (lf 131407143526567)) (lf 1116987273641295883))) (node (node (node (lf 7231862348606289805445) (lf 1117019159478976523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 1117009263874179126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 8191237149027105013768) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011597390000)) (node (node (lf 927837191354318982) (lf 83571340017688) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 8855446067257749012544) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 7231979442191768993812) (lf 1745107) (lf 1745107)) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 8264952087519248678956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288703129) (lf 1035944470984310868) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008928926708908190) (lf 882796793409601574) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 12819095707) (lf 8412634130898297126964) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 134702523793446) (lf 14161633475) (lf 14161633475)) (lf 62129454243913) (lf 119852807667723))) (node (node (node (lf 9731907717) (lf 810731500642664472) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 131949851967542) (lf 12416491657) (lf 12416491657)) (node (lf 1062963875027697804) (lf 6493920523659648335884) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1859763)) (node (node (lf 1712273) (lf 8855464059666025971736) (lf 1712273) (lf 1712273)) (node (lf 11215908654132681342992) (lf 1117004865827602504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 7305793441184017317910) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 10268876937) (lf 864785694911365164) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 1080987064327864416) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 1071953475720249392) (lf 6778806339) (lf 6778806339)) (lf 864774700399067160)) (node (node (lf 15101075609) (lf 8486511179185817124916) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289221) (lf 1103496271069052996) (lf 117111747289221) (lf 117111747289221)) (lf 130857723248842) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 1080976068271767563) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 102263037575222) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 7674521149379438624776) (lf 57729259987013) (lf 57729259987013)) (lf 110621361578709332299202606)) (node (node (lf 112710479093893) (lf 7084387477402337886232) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 1008908579568877626) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 693631315408535564) (lf 16040714443) (lf 16040714443)) (lf 991350)) (node (node (lf 46731190542357) (lf 981870486713974812) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1117024657037197384) (lf 1466419) (lf 1466419)) (node (lf 15101239449) (lf 936833391868379162) (lf 15101239449) (lf 15101239449)) (lf 3260711)) (node (node (lf 120409073868947) (lf 954862082686631988) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 1103496267042521096) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820260036) (lf 7305793463174249873470) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1026906483658555403))) (node (node (node (lf 4630683653) (lf 1080987064931844192) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 136347495497782) (lf 11611185285) (lf 11611185285)) (node (lf 13893214411) (lf 891813890416492552) (lf 13893214411) (lf 13893214411)) (lf 62129386946608)) (node (node (lf 647215) (lf 8486367048604578218008) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 8043735284817523802176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 7453340366678639755276) (lf 132506252353743) (lf 132506252353743)) (lf 17249018049)) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 1117004866230616140) (lf 101716973740197) (lf 101716973740197)) (node (lf 999919527894007962) (lf 891813892429758502) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211591)) (node (node (lf 1302559) (lf 8412580087702768582708) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 134700107366420) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 999906876395864132) (lf 131407143297191) (lf 131407143297191)) (lf 864790088797028363))) (node (node (node (lf 319495) (lf 131949851967499) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 1117012562409111606) (lf 11745419427) (lf 11745419427)) (node (lf 43985633050636) (lf 891787499989942280) (lf 43985633050636) (lf 43985633050636)) (lf 811091)) (node (node (lf 5435957261) (lf 8855355973274968883224) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150611986836148224064) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 7674737328758622568468) (lf 1794259) (lf 1794259)) (lf 3293449)) (node (node (lf 13745439023113) (lf 94562832269356) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 9150593986731289870426) (lf 12953526425) (lf 12953526425)) (node (lf 794704) (lf 936849888971980842) (lf 794704) (lf 794704)) (lf 3342687)) (node (node (lf 14966841503) (lf 8043735278220454035508) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 1103490772168654896) (lf 55530505150531) (lf 55530505150531)) (lf 66527500738633) (lf 8456159243))) (node (node (node (lf 106507) (lf 8264952076524132401176) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 8265006138411358617658) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (lf 2007269)) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1080980466318344264) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826967) (lf 936831192845123606) (lf 1826967) (lf 1826967)) (lf 3211543)) (node (node (lf 1515673) (lf 7822338316140471222316) (lf 1515673) (lf 1515673)) (node (lf 104466155389082) (lf 1035953267077333092) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 104465953521726) (lf 15369789635) (lf 15369789635)) (lf 1008889888475185176)) (node (node (lf 1008911880251736216) (lf 9150611980239078457396) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 954875284410613892) (lf 134703731245130) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857051963562) (lf 1116998268757737483))))))
set_option maxRecDepth 524288 in
private def p31479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2e36580169bef03cc6fb4f3981ee383a2d0c67f0b410d2e341834a9bcf019c6f3426580ce099220dc0690835056e032815a8b3f19fc2cf45a78cfe169a2d1c67f0b45169633f85a489ef1a0427b43498d060d221a6c68306990d1e34183468d4f19f43534e238d06388a79bc0491c2d376e0338dda9e6b1a443324f338c1e1aba747c0e900ca3a3a733c065039e05a40ad4165839e01940b28e669e6316240164e9581c23a52797c3bb0d5e183c1aa82509e5707f479581fa9e5b01940e7816702b53cae3628de89e53184c2394f2782ba01f6021806301ce01f2792c56d09993c8e2b786ae9e43074c2b281fc9e3f03dc26647339ce61cca78ec5571e37137c29e4f198c0e0b0a78bc0f709951d4639a87509e2b01fc06e82a70076022a789c1d91e11395e0e780d68d9b1b341464df3809237ca060c0c10c6a395a12bc05f04ad3c460778f0f80c601f2379c6f301813c3607c8f0b892a035a784c0f91e0f125c06b49259d16023a48bc91707162492782c4a301ad3c0e18180d69e030c1406b46fb8eca1bea77fc63509713bf604186ce9df71cf436b4ef98e121cfa77bc0ed01553bd607680a48ddf03043a586ee9de70f1c21c4ef1894a143a738ce7101813bbe07c8eea9ddb1cfc3a5c76f0e953bae16f80d68ddb016c06086ed0eda1b5c03880051cbd0c4e18980d69dd303d40fe4ee7809e029a772c06705c2035a771c42b096d3b8626086569dbb070c0408edc9dbf01340564151869e054276ec1011db70d3c3674ed98062023a76bc0e1090e25da769c47f00b60f1c7694ed580b63b4e212840c9da3038424685af12ed1d4e3a984b89d9f03ac32b4ecd8986035a765c0ed058d1bde37b80c09d931ac42a543938d620e4a763c0c10dda1db436b80709d8b013c0524ec38db61d5a4bbc4270e83016c3a049698dda03024aec96912ee0e3c4ae4e579cae0bea72fce5f04ad399636d872c80eb016c03a4e5580b63952390c05b006e10b4037415180b605443ae872104aa00440028e6482a3016c36f870502a139c6738825a8e4f1d743934ec181aa133239cc76b0e713afe10782c29d7b041439247478e6a1d1a745ce8b01811b4e1b480c10da6061a75dc2e50c993ae602d80db011601bc75bc6db0dcd0a261b482889d6b020c1444eb387120e9a758c7270eba1baa757c6871c993a4e07582b91d253ab60b5850e9d57134c27746f58dea0302754c32306713a9e19183709d4b0e2c1d34ea38ba21a72750c327071e0db2729c0e91ca53a7e191836c9d3b134c3324e9b8932035a74cc4a50aad1c6607387188e4b01940ed815a8d9b030436687248e3b1dac38e46db8ed61b6a74ac05f1d291b3e02e86ce9d2f0c8c19b470181ee15b410146f181a60e8a367c0c10de21b3c38081569cef1c9473b82f882e301140b84e95806601b2372c76f0dc9396672c82f89d2701340524e818106017c1058e8105161c6c748c76f0e493a3e0b3804300f939c6738871c9d1b017c7404e8b8dda1db43714e89809e02a2737c0dd054e0be238cc04301491b56021804503791b2638c87210d921b5436b87451cdd3a1e37880c08e83030437686f10d921b3c36b87411cdf39bc0384e858ed61d02741c7210eba1d12740c20b04ad39fe1e384129cfb07441d1415180da000c0a84e7b81160bdc73cc6e51cef1dbc3954e758926035a739c76b0e0139c63b586f08e5f1b543974e6f800e1032729c1bb1ca51bf63b686fc9cd701747354e5580da030472a86d68e1b1d943864e639cc61c62736c76d0e311c263b787088e7b1db439e474f81821b4e38486cd8ede1bba004c1890e121c3436686d30dde1d3c0608009086539ae0808e6981821bc4367870102a5399e082815a8e071c0c3b2871e9ccb054403686fd1cc71db436b46f98ede1be2730c6d50e41397e39080c10daa1bd272ec10d034d396e17b8e598182395e3948e558eda1bb2729c04b0149394634686b49c9f0914718439d8d0e1a721cdc39d01a20e6a726c5e10d35392e10b82190cf53926259855a9c8f198c2954e45813211ea721c6890bb21a6a720c6870d6d38fe17983a69c7b19f435d86a69c7738740164e3989a614aa18dc68f0d6d04e6340832902720d22183c31b060e035a71bc2e90539133e302844508e5131e26380c9099d38d6347838b06a138ce00d802907fd141e2848507022d380e1e88e029c631a0c1aa83469c5f1c643b687289c5b031406485569c57032406981fc9c5301a434b841a82e3018c077817100f9389e3a18e258eca1c0a711c329068d38860e985569c3f033c0164e1d8422084c33d4e1580c603dc70a4e1b894a035a70cc0ef039e059c0fe4e1781de018c70ac17d00f9384e0b985229c2305940828144840b030c065820083ff081406281fe9c1f159c706c4970999382e06882009c1303d418e4e07896e1cf43b687529c0b0b943164e03893611322b8c5710d5d380634182450b4d37fe0fd81fd1bfb1b143574df1879637c26fdc4951bf301a41e4841a9bef12542664df583a6159c24b85569be7018c079807c9be311846f7c493089937b627084e30cf219ac1a3823b849e08ec0164deb842a0a726f4c6130d5d379e2df8dda9bcb1a2c34f4de389b613740164de18d3e197419b4ddf85ea18fa6eec327070e0daa6edc21505ce09926ecc2f50551375e25784b3165d) (ReplayFast.packedGroup 6 0x14441ff480b85761fee07580a88fd7129470247c78aea16523d0c13506910aae11e8346829b1afc3574147829a006c0a341b980fe06e43d08081035d06e60dc882d2032215c8058517107906e680c88570cfa0aac35786bf0ff64154429807f010606e47fa47b387ba13ca0dcd01910ae19f415586af0d7e1fec42c808101061fac0cc901910ae19f415586af0d7a20f4405808100fe020c0dc8297191d0d6617483a085570aac301884a8557181c3d986ab20aa214c405901910ae020403f8083055a0aac110822505e60bd43e387fb06b20d1c1df8e23065606ec0da8e37191d202e80c88570cfa202c82888529017406442b867d10b20204041880b0d5e1afc68487fb037a06643f5d02b0fd5202e042807f0c0a206c405845a9a13406442b86bd107a34243d980a31fc9342680c88570d7e40a43fd41b98372342282ad01910ae414e33e90509a13406442b867d1a12414635d90218c021aba684c081010a020c81084450c0a14f429d8d090cea17dc17584a50c59413e1e8841aa09b19f4825c6bd0d5d412603f8083208f089415650458cc2165a203c6090cad0ff61fe801f080d410e35d86aea0831194263503f88d2101a81ec0ed015140ee027846920730f2c1ff503786420cda81ac6770b4940ce2a1855ca06311147bc502f810a01fc1f3845ca05b136427b502b87120dba814c07f01063fca813c199037940961fa84f6a0471b0c18b864ea043206c7f18852a03f09141a6501d8d821aba80dc5410d6540668028858879b19d42d0859f00aa0f341ff501787ea169280ac2970701404e2be85f6a023111429b500f833214e2806c5810059402e42c900981020214296c5430a59401e04080851fb50dc63318370a00b1a1c34f500385d20e7a799c67f1e65400636186ae9fff04f427b4f0d8b023c327fec4d90a6d3fee0cc831389be14e2180c30106253fe60f981e501ad3fde09f834a9feb1ecc7f9c2f505553fc609181b0901712bc4054fef8cd217da7f6c2970bf13fae2be85a09fd31a043574fe7852e0dea7f2c81b1fc7021403f8fe18962116a7efc08100fe06ba7eec497098a035a7edc4d30a5d3f6602f87451d0a3984743800d04ad3f5e042848b0ec53f5607480d69fa71b9439f4fd1878e109c7e7c40d1f9b3bec0384fcb83a603dc7834e2780ba1dbc71381569f931bf43714fc7806e038421680709f8b160c2fb4fc38086029a796c10d1e59154e2a98fc189be14da7dfc61308f13ef631885ab0c353de626f854d0a6d0a2e3018f78834b06840d281150a6d0826150820905153eee06a84ca9f733ed472981bb00960aec15c81ff1f161a042b84f3183a2080a6e7cf770c5937162c58f309b873714241848d1b8537166e784811b893ede2da85bb0cf53ed61db8e530376012c15d82b91f161a047d64fb385c60c727d8c3d507a619ea7d7c08305aa1b3437b80150e8e102a369c08305aa1b4a366c08305aa0da43664e639cc6095a7d6c3bd0d5d3eae24a841a9f5319bc3534fa78dae120c3b14fa58ace080a7d1c0310856115c0378eb701193e860b481fa9f3f18142fe4f9d8afa167a7cdc3ad07313d86169820b0106017c37a87271ec1395e18487188c97019472b46498c9619243574f998aea165a7cbc0db006201b27cac0d509913e4e1cb80d69f230b8c0ef8f089f1f182c3574f8d83be386a7c5c145029a04241a34f898c5a160c2fe4f878786102a7c2c62301ad3e0e39a87229f0301541ff4f7f9e8e100a7bec4a51ec53dee16685ad0c66186a70dc2f11c353de62be85fc9eef160c2e44f758c0217f27b9c45701193dc60a98e25002d3dbe24a84c89edb0c8c1b542bd857a1aba7b5c3c907fd3da601584009ecf0c9c1b64f658cfa1aba3a9c7630ea53d8e178862c9ec30a347afc36707313d761b381869eb738741284f598db601c26fcc4a31bf13d5e341867d06c93d560238f0e9d0716bc7418e8c9ea7181c1604105820a056a7a8c1c10202054a73bc2f11e090a2e1658e7705153d3e178839e9e9b18143574f4b8db601b27a4c3c908053d1e1e783cd0cf53d1602682bd08e202a27a1c2f107413d0636b8f3f8dfa054a73dc2cd01ba00ec1538e7a9e7b03dc2644f3b895e1162786c57f00593bce1f084ec9dc71c7c76ece2502ad3b6638e82549d073a0c2064ed78202055a004c085001139ee03f8e7a924b01fc4924e5f80be397a738c05f1ce13b560228f0e9da3021476b4ec9859a3b42364c0610d910a2604182889d73038c7714e81810a3bca73fc4911d9125a616c8edc8edf122473f476d80fe3ae23b5c0691e191da62408ed48ecf01fc76c476585a63a02038c05b00e101b602d806c80e7016c039406f80b601ba0c3c081030d095602f8254811f01fc047428b81060a2a0c4c08103110636040818c881f0184207440d80c21032045c07f011510d6042843488170184205441380c2104a208c0610821096602f825884bb017c12e425b80be096a0abc05d02ad054e02e815282ab01740aa4433810a10ca21bc085086d023603f808c851b020c1464439810a10e20c5c08103151c563b587148ec71db44b447498eda1d2239ac7350ed11d8639a87628ebf1cd43af47598e6a1d6239dc7350e751d763ae87668eb71d743b047178eba1c5a39bc7650eb51b2e3b786ca8e271dbc39b46d18ede1c4a00bc6d1002d)) (q (ReplayFast.packedGroup 6 0x45143ba80cf018644940bc85230d02452421091431b7945263ba85230d0201a406780c3228637228a2c42d084e45128a3d001040545163ba80cf018601a48928bf51b62450e26691418eee44fe8009122a2430f1c24380cf019616a42ab85252242104a2e5c6430d5d171e2e5866f0b8d448e06580c3224544f601280190d0219fc2018bbca2771dd4034852309ea44e689c842d0842363289ccd81084e361a897c4211b09449e00784129aa701a46c480cf01861334034806717d2018c68ac649050520760348063224e207467bcc3f10b710bc6c6481da25e10ac2179127095212b425a84b32272057489d87750196030c034806700ca009400c81fd040606d41dd83af103a148c34086af10b6100467b8d531b3e25a468a481d8cfe1abc3078609103944ee89c912f085e449c03480652276057c67e513ba24e44bc217806919c5216e305885aa27344bc0bf842f0eea44ca812c4d7204944de34b90f8a26b11142fb51338d421e22897c17f225d44c62998556a25f01a4893806300ce30c40328c1d095212d406580c303fa080c1d78c4b038e0d3c16c8969184e06dc0da8c09182201fc07e86cea25b184c051847aa24f12cc89384230eea216e350885aa24f1094211877500c6311c896852302ba449a896c0cb0186145489686c3040544b60318423084a107462c912922572e843575129804a006430586090801449e211842500c62e8406580c302fe080c3bd83bb0d5d44960bc84f50a45448e0bf8202a2433bb4219511f878e10ca735c1c11cd5447626984eca23708942cc5119a22630fa88bc06900c630fc2118c46a22b01a40318c19084630427e7c015000a3f3a3c2c06900ca018c610842318391dfe304859e8ef71dfc3c284ad0c161dea889c42508563602888c6d70e7a102a7e9cfd30119443e212842318d1443634a90d8a217048427947858efe12cc3c251099cca0be2883c68d220b185c35951039dc60972880c7770d5d1e2e0af8cf08eef033c06184cd0c1613223bac7750d2a1ddc0ae80cb018642cc10147778eea057406580c306c2080a3bac51b220242fc3ba878b21fe1dda880c78b0d46440287ed0fd0d5d440686c87770eea43fe1c5831aa1fb0064011860f0c26094287dc42719fd1e0687c8780a06b18441259035068d43e6034806721ef15ec2e450f58dba1d0c212840b000e01ba364c6c904ad43ce10390f185b6095a7acc4b71eb21d5a877c4a3083543b606980c902d6080a875c6290b06170a874c4691d630f2c226470f81fe06ac0c445318a62069a144c36905460a240c3800300223ac2144c70f0e1a1c9c3748289000a022a873c52703190e4e0e582dd07253ac61658eb09daf070476b50e580ba072437a50e389c20f6433d465585a60972328c6510d56195284dc1c702ad10f621e8552927b426c30d491187f601442d2488183060db2432c88112222194090893c9223047409188e491032204488811f13c54386330833aa1bf137c29b88530a1d43762ca86590d39436e0e89056a1b30d8485950d7888a11e286ac57b0b3d434e2e990d18aea164a81cc5a10b3e015481c50cf8d5610fc23b50cd865a04c41a550cb8a8614a2864c61301460b0a863c38b0751431602780aca18730bc69e84211a7d430611e834c9cc7398c03850bf8d7e42f634a86a6a17712bc31c50b98aea199285bc6930d4d42d6258855aa1671afc35350b187ce164a857c3e709d942b630486aea157185435a50a98c42193a853c12306714296345869ca1470c8408e8338a1430c8419c509f823206f2245c48b213b187c84dc75d0de94266269812109dd425e0188fd1890e3f4284ac57b0cf5424e34186aea123150c295508f85e618f2846c21b043a19ea845c08305961bd2844c487078e104c843ceed0871421624583c70b62104a841c08509121d8a840c2d903963a1a83fc35720fb04dc1a6507b83ae0ddc0d0507981ea402a83ac4670d5d41ce07a906d83a6035a835c2df05623406107829c999f41ac0e8820303f641cc0e8839b06ca144483683850742033417682e305d20e040da81b7032a0d2c733822104ee090c119823d048a00b46808ccf0d8235de300864e999f333c6bb9075073a2c645bd85e116212c662ef85db163141d658e8b5716fe41e45c44d778d122c4c34e4d678d121a72589c5d50bb217445894ccf9ace35dc3468cce9acf2df45c38b5520f22c6a680c6970b0a1712667d0751aee333c6b38b150b9e2c7a667cccf1a0241de30b8b1e9aef2e344cb906f15d9359e2eb85d317013406667861720ee2e02667cd7719d6333c6808c6b1ace0a8c0af8870a0eb16a483a8b5d130e2b245ac861705ea175c6bb50798bba41de1f28598a0eb2c0457e8aff0baa1a72839c1d11e8541c628784d109d941be17a83a6a0db0ca41cd506b83a2145c10150698d1a1ada833c5ff0c0a1132832c0f701d2320a831c481084a41867e68410a0bf00c4229808ca0bb149c2194eb185463ac275ac05102913ac60458eb11d69416e2df82649e973d2c37350599d6e022a82bc2e901ad415630285f8a0a303f40808c6ea09f044c0d350198d961b62805c1d101ad39a602e8e689feb01540164fe5861e184c04d82c29a13123c2d5840c90b339e417c48578c6a0bea429c49b209d212e0eb8377200520f6044845e905b0e14143837a9037) (ReplayFast.packedGroup 6 0x184c3088400986309cc2d04c27876e307679191228ee701a43c48772981310b45fa483f87520bda3bbccfb085e33f23b9cbf5085a2ff2255c06900c605e461f806900c6019460e80fd173a1ddc89183bb0956440462d44aba246018c0348065183a0ebc62581c700ce30c41db8c37059a0d3c3b980e509561b3c4b4807f184e06dc60444ab80c601a45ce84a9095620fc3008d328eef15b42b7851119ee018c0348b9d0eed1dce0bf806700d2018c6188065183a032c0618f2103f607f462e83b7075e15b40e48c371896316c16680e5069e120c3b986ce908700e40d581268eef20ec35745cb8cea13da0bcc0cf0186172c6758d57099a1ddc4218179227d33a660b85229087172c421806900c633a26abc8430b9633de03480631aa633dc6284d539722316420e8c6699d7172c421806900c633ac628856d19ef316c2148c5e99d7018c675856d17223162675c56d083e10740318c6699d333dc61f4cc38d2e17225c8c4231cf51c1e20e8c5882f3018c01080190d061a045c881790291172e661842d0b9633a467587070ad601a45fe86ae8e0f33ac6748cc3085a172c06780c300d213343838bfd227d33ae661842d0856172c6754d33a03a44fa383c8430e0d33a6661842d0856172c0348cdd1b91023e153808e99bb15b43bb4cc38b96210c0348cc319a736c42178db4999f0ebc6674cc380d2210c2e58d8117ea304e06780c30ada450a608c6a50d5d1e0e30490d48b97109c2128421108636f42b685cb02ba304421384250842210c3838cdd1aa6032c0618783198634cc10183bb068a43f23c1cd53019e030c8a1470780d244e22e5c84300d244e44218421084e172c0bc8cdc8b97172c4218421084a109c60981c9091a1c1c6de877100d2019c02c8d5719d235c432385c70f063702383c8430842109421380cf01861c1c2668dbc8e0f145c89945478a8e1d7c3834c1380ca33e2608c427084a108442180cf018636f4606c56d0991210e06780c3004a0064608884307fe13d46098425084e30346734c1380c6009400c83ff09ea033c0619115182a303640d84c89087210c6c585cb18221e246698db3181a109c7468ce6981b113c246806700c6016460a8c0d183211842d78c130ede0f1c89e4db399a630444218e43084e36ca1dcc3b90d5d36ce3c480cf018636cc673513d8e7e44de3a584349c87018c3c480cf018630546d9c8371b65334e6088063084a108c60c4c1180d2018c721913719be334c608513b840e095289bc8431b17172c2a080250042006427a8d8b02f2100c0a483450b4201a4032912b8cea19bc28751218c2e0e2c7284e439c861e24746c8370ae1390e41b88430f12033c0618db3a27e1332421c789019e030c0338063108620dc2b8885b9a2a1332421c06310b636cc4218c429b67216c212911690b7018c0348c3f10b636226aac6790ce6143a674c0e1059a1d8c73486d7000601b2672c20b1cbd3386112833c924b0b4c7464837819e030c2359129099505460e381508f0716c43c1481d8c1a1aba204c2cd040e0a9c492808f08121b9c38e82568f13009400c86810cfe100a2e5c7890b9601a40318025003220dc67085610ad6311462e817918d2107c40e8c5699c320dc3c485cb00c633846728c690b961e2441b8ce119ca158c674841d00c6355462c8d8b89ea20ea6a9c02100321a0c6a94d5580c644aa6a9c681029133a6670883700c6172c3c48c6719cb018c211841f18aa319462184f51076158c0bc8d5499c320dc3c485cb00d2018c012801918b630fc62e81790ac63384214881d18a1338641b806300d2317a41bc789106e1084216842b00d233842b08dca99c301a42b28dc69087109c6cb48378b961e242b288369077009400c84030c1e0ffa41bc025003220dc212856f107605cc40ec4f5080620741ff483b8ada36ea41bc069004a00646d98d8b09ea100c1ff81790ade20763078d548f1320743ba88430f12390c41d478999c220742e58ce50eea210c06780c300d2019c03185c719d233dc0bc8523106e316420e8c670f12133267bcc47083e30f2674c84300c6449441b8c4699cb01a40128019084a451489c84f5226e100a670c5cb19c233943ba806900c6148c0bc8c3f2226354a672cce10b9601a46728ce9085e451489c4ce999ca172c3408ce10a2a44ec06780c300d233a42668ceb085636d2675c0691b9133a60348db5085645046e44ce5903a1dd4421806900c620dc62f4ce18b9633843ba806900c6449467b4ce18eea172c8928d529093197419c45cb80d2018c2e58c111092337c669c42f19c521262e5881d1091305e26b84f6909301a46708ce30ac21dd442188378bb220da2e5c81d019e030c0338849084a1084213913d19ce33746698ce90ac213342648777089e11846729121107616c42e58cea9093212428b87749093018c0338c0d182e20744248519108630642d788378bbe20ec89b88369093018c42485612291212603188492293445460a481d8ab220742ad4849819e030c264844f00c6148c81284d709ee1184609806300ce30340348c11183244842d7884910a939ee20f8c548f131ddc34085ca8f031e2434f8e430d421a143c185df0f0135be2bd85a0909317642ef88489aab008400c90930291330e0bc80cb0186019c6aa912303fa0edc0dd8d6f074a06a473d8cc2a28b))) (q (q (ReplayFast.packedGroup 6 0x439e2bd9078a1a715d42e78592a123048c26984f09e6b15d41908f34a103376c13e50798d26170a83ac6950cf541c64db838b133921a6091812110d1419e0ad850ea0c700b4198905b89c619ea82cc4d3219541260728752a08719f4821502f823e3aaa80fc4d32121404e18782c6829b19f40a64fc381a2080a7dec38915453e9e18482c69f47015423d4f73824642827acc12309dd3d061fc824d0b493cbe4a7812316b13c8e30b8e509dbb073406b4ed986221dea74ac22106793a36091833c9cff09042d24e7b87120ea23e0c0190f81390e12085a09c4f048c27948038032200a70dc4b30abd37ae0e682009b8f0c3432b4dc189de36ce33183389b27038c7ac4289859e0a22369c1c30da51b360e186cc9acf17446b34d8b81c643d26bac3e321a5215e07288569ae7017c8404d7181c6418a6adc1c91c4d35662478fbc9aaf03cc76a4b13894e2c4a067c607019d210e07f8842811f00ec0474b91884e2e426a9c1c521cd2c662e88b189a67037c7b94cfd85c641e267dc0df1f4533de2438e8099df072c73f476f80c21dba3b6c0310ed91dc60ec877099d7173c3e34cdd85de416a669c1df1e8532ee3048fea996b0d5480f476781b61d9a61ac32906f5213630190128a63076429847c385ce37aa22dc60108b6180c42687c30c0e1ed41128c34987301341284c3580fe020c15687b4986716c43644c2d833214ea412c199103314e433c8380900f02040418ea68f8b12943d6c2eb01ad116e3e187c508b63f8c40c445b8f861f1428887ad104a180c042807f08b6201a412d02f0f891eb603f80830c0e180c3d690471049206603f80830c0e180c3d8904710711f260cc87808f8b180c3e2860510311f1682486070c0a1eaa3e1c7c5010a01fc3e186010f92116e257845a8f8b18143e24c278d26436260fc6770b9130762be86030b41306e83385f8982703843644c1186520df2364cfcf0d91302e25281df0aad19561058654978701440a54b9387ce20f259cc5dd0bae17845be4b13884a3172588c9cd15f6048c499485b963a0f8c59c48558b9e21462ee85db163520ee58a8b1316211dce01887728a630454298483780c6039c70d41558e0605523c4c20705b209523c2c0e71f851e0626c85388efb161c016477b8d86194a3bac38107451dce06d905900d90fae08a8535034d010602084290b220faa3b8c49d22611a8e3028589088617da2cec6c11039102634b85c282f3076c1d04151841a0992067c2970581008e2d890f0803301940318019019e05440118b93182605e2011c4210812304c011440980ca1e245e141798f0a307a011c065084a43ea00cc151004610842128427003236f43b980cf1826053e2b686810cfa148a011c0190ee605e40678151004615b400c8cf680b306dc0534023823233a4031867d0d4a44046a9401980321e243b980cf02a205e4011815f00b2053c28984090f12019c0318c13186616bc42a85e110a244a4288913e8813057c0a780fd00c616a42ce8409106e30446308487078e144403380631866448c1d78413189a1d0c0e3834f1db916762b78c1a88131e24357414f8f1220ec35786a50ade148a02cc0631826319a011c0230a26033c01186a307ba1dcc03480650efa145c3ba854120e1008e3b98780803305442118425019e008c02c87890186018c01280191836053c20086af0c2202a4605414f8f12018c3578471181501660118151084610943c48773019e018c02c8c0b0ee211c40fa8c1c80b3033c0a88423084a1e243b98063004a00642008c0b018600643b880a903ea184460e402382a21dcc0bc80cf0072216c20485110f12009400c80232246306c1db86af0ef61674200844f0c263cbc06f8423084a019c0318059186a30e40a78c2c8b3b037c211842500ce018c02c859d186a318c61c8c2d08a6053a204cc110812033c3c486af18370eec8914c11804a00642338c0d8c061002204c0cf0ee6144442d414f840e0b3404784090dce053c76c485b8f1220ec012808710b600641ff8c0d0ade41d2606cc110a45216e253802500320ffc41d84768f1719ac333850e8ee705fc067c1790ee60574031815100ca216c60d8bc1084a033c3c5485b80c61dcc0bc815f02ba2e6460680cf819e032c0618cdd0ada451c266477380c61dcc42d8c0da22e310a42dc0630ee6019c5cc80cf018615b442d4777a03a132a3b9c151019e030c0348425084e1dcc06d91391b2e32ec2368c0c8ee705e4019806d02a2109c21280cf018601a436b87492272365c2b684c9089e11846c98487078e10d2255c0fd02a508160e4815282a301a42558151227212ac0bc806500d20544677815f17d200cc06780c31b1a10bc6c488370ada1324266844f08da32d406d806d0db21b9404681a9200208120a8c7730f1205e42558c1302a11dc606580c3003207ec0fe80a708e237f20a8c17f184e01a4033877702be03f43b88151075e448c2b28cd3085e35646b98dc71d2a07247a04cd382be01a403380591ab637246ba8dcb059a038c74a81c91f4d05463bb806900ce334c6ad8dc91aea369c16680e302a1334e0348067085e35646b98da5059a03840a8477780d201943bb4773895601a43b98c1318b930de17a83aa984f30dc3b98c26986f0edc0348cdd186e3176669842b085a372261bc0cd0186009400c9129063a) (ReplayFast.packedGroup 6 0x167a699c03d1a654b461948348a59f0754086815aa59b18242be903925754b2e1e5802ca593035414e52c78afa18242fc85fd0c464b168d9844ca5870c441634dc38912370a960c3d708994afe0c781cf022d4af6556838714f14aee2be8609109a17f410792a4a573138c08b52b7832614e295ac12f032a045c0b591f6a5671884426529f8cae4a7c3274d71806a35c294bc23b25424aca943d287252d4ace0968348a5630e2450752af806601ba956c3c92541443e06380c5073d372e6e5910f1ba54aae211842f187d4aa60cb920aa54f168433b8346a54b17f4312829ca54704b401652a186560cb4016529387e64a4a8d1d1a30d3d4a7e24c84c8a53b125c264529b85de0992949c13f25254a660e991eea52f2a1c1c78a2ca52b0e2435b5293a19a0d2c195802ca52304fc1a6528f814611da946c13506994a2e1c388b2a51329f41c78a22a50f0e2c1c48a1ca50b0e241b55283959e150c56c4b3d964212b459e51ff8212042c33d50f98192034c10141eb8d2617220f0c1eb03c13cce2be8e438c0e390a366c20b0d9939fe2738538935b1a741ce91fe9337266c1c789ac903315f430382970bf23ccc73f81991032334c1bf4e7fa1f239fa4ecc9d9095a273a87cc607052e028c12082c49e6715f430382970bf217f424f867f24fa3ccc3399283033220641bf90011f1a43e47be52839cfe19fc14b857d0c0e17f42fc849f24fa3ccc3398f412192110c8e491f121f2381273fc2970afa181c2fe85f9093e39fc2264f93872a3e4a940c19106fd49fe3038dfc9e670e041bd819103320e5406b8025089a3ccc1d990c8a4fb025c18782c288c7118c357527b8d2e171253bc6870d1629da93cc1990a7949de06380c5074149d6176827aa4e70a0c7aa827c970f174c5c35271a3461a6a4c1d005130549be17183a0a4db49341a3526b89c2438c1ed526387ce498a934c54d1ff5499e4ca8225141149961c5906ea4c70f9457b4aef87ce0f9457752619bca4014537525f882e170a92ec6970cf61df62c2877ca423161c908525b87de13da92cc1831c8d495e2ef86a0a31b1b0c8c6525589ae494e1129251867a0cdc08c8661249f48cc27b524d8466090c016524ba3062902924c60b08f5491e2708585237d491634791d48e931d24371524384860d2a920d03714ad2bd61f383e515e948fe1128cea8a57196c295523d8962157a91dd03714a948e60908dc0a46f048419e5235844a40dc44e523387ba165a099c133013e06f2782c0691e0948c61128336a45f0484670522d87ca4472915c8b9144a48a609090a0a44f034c264435786ae1e82912cde514c1488e2a181831c714886905921f809e06f290ec4ad0abd486e6b786a700aa15ec1ff83c904d217221acc38106b20df290cc2f50c75485e18f916aa42b0b7c1bd5213894e15042ad521184c21722907c6091add483630485a6a41706f407480a8a413007401583fea40f012413f5205848e169a901c68b0d12294a900c68f0d6947fe3448a068ef300643bc51fda3e20dea8fdc0f71c89468e34391a2a3f3021c22f49c9896212cc4e451f7a3de07441be51f5939617844fc51f386fa47c61978331005947be0de80e9040547b61bd85f10cf547ae33f832f0b0219ea8f4c5e10d41479e18f8336a3cb182482151e382323a528f0c661066d427e043909ea3bf15ec2d151dd854e0cf28edc543220d47661fa91d78c1e167a8eac5430d6d474e52f8acf07162db28e8ca5f2306262a8e7c04b01d602928e6c09f07ee11ea8e5c6812393182c80051c7895a156a8e2c67706f5470e2c082350b412126424869ea383160411c85a0a37f1a5c33d51bd844245cc1d351bb8a2a23e28dcc4d9236f01548dac05109ed46ce30483d8a3630bcc75251af86c20c5c13e4ed98c1a3b628d6c2f3075546ae87f8a56a3530f8c2c951a78c16410a2c7c58f0cc941168228336a34b015420151a38d121a2c53951a187c244728cfd03714bd467618f837a89e30f9c278519b81d202928ccc11f110d465e33386690b85465633f9000a32719cc33b85c2a3231d6c3a2518fa14229b2806c5a70b420fe48064e3f870a38fa8c6c317077d3aee75d86568a6b14d433d518b81a207ea8c4c2251d1943ee87d833aa30f0e141c14f0186323c027ccc2251f31461630a9114a307089481b50958d2e42528c0c6bb0c9945fe353826d0c9d45f60cc86af0cd614e2156c089055945ee044845ca2f301340535177864245aa331c663067545d618682c0a2e70bcc1605171a142299a8b7c30d22b5198e33184f0a2db0b041618657047e03b4053516b84420cda8b4c2850f0a0b1a8b3c18306254596249849f0ca5458e273819f0a71458604382c69b6736cc278515f895a11628aec67906f9456e12082c09cff0f2c73f5159949a0e2c5a15157870245561bd81d70345454e1d0837aa2a3028416150e7810201fc7f84c9780fe02046508c9721ce06e42d58c9ea29f124c266514d861209f413f835f1e1d452e06983a0a29308842cc4fff87ee3ffa8a3d141228b00648a1cde50fa9450600c88108fe700643f9513f83ae0e7a89cc029003e0522899c321067544c6253863ea25313840165117861a0b1a88ac68f22030e2c35a41e183c2035a87ac1231d510f661ec90f4a1fb401450550fb8cc613ba87ac3cb0b3d43c61c2818306f9)) (q (ReplayFast.packedGroup 6 0x4f5e30690428b970fd42e59016a7ab00a427293698a7a4da429b53d385660b8c1c081d701ad4f46016819f23e54f3e2be8029052e0cc47f6828b0702127c0cf844ca79b0a5c06782c5279703ac05353c9847a0b02192c5dd2175046e192811b06714f065d093c118014f1e24f8f629d6f3adc3b353bfa77e279a9e2c0ef1ea94ede212842b276d21d62a0901090c721d4447812310c54f0e35486ad0cad4ede9db8bfca78310945fe53bf87ce276a9decee50b894eee0398efb9df64c729dcc46501da124c26553b797f201549d34e078902381c98e53b588da3b9a7e9c0df263a114c7e953b3838e12aa9d8c0f5058d01b6071806ca5c719a435692e2a75f0bc42fc53ad928a048c5a353ab8c2a1aca9d4c0491e914e9e33f86811e914e96312864ea7471a3c1c786b6a743175447b539f910a089447c493f927e0484489539d84423a5a9cdc8ff02422812060c0e501814e66347838f0d694e5e30393958b0617e2679cd4719e60d3c6bf5173870e37741d3828722e54e4e04b82c6a1bb089486e539185260e027b4c01d1ed14e3e1128e96a71b40dc449538b81de07f2700c4a51c0130b62228c2ca5b7076496d538989be4b029c3c38106820cc40a452a980864aa29c2c38f064e0daa29ac53507014bd630892f4a58f160c96343df854e0054003871b0dca1b44047822b0aee0f7c2c953838c1e169a9c0c6211f894dfe1759072a42335ec2d78d3a95cf0b6412d4a838d2e48449a0802c94572b9c541838f145530ce2478c32a6fb036c03847178a8614ac35946eb8e2e1baa9bdc02702854de68ff8142a6ef04040c45375a11a0a720d2c1d706ee0692671cce7084a338a9b9c525034539961e7840085ef399417b5371878e121c206536f806201ba9b6c0c501a6132a9b5c08910e14d9600d9364981b00a400d860518194da60ec81a0a6cf020c0408c8e81830b440605365805210029b1c02b00520ccc7a34e5b81060b2c1508e5aa6c3181c826535f81de073c101535d839e47ba9adc0ef04054d662d690f30e461d842f253579fb210349aac00f1cbf005472f53538c12408a98ac60326294d4603e827aa69f1834160534d86be46329a5c60120454426070910900e1260e4c18980a69311fc25c534780aa09429a2c35d048a0d1c33986770d4e1aac2d05343a54200b40958348a683161420b85c8a67f176c86e533d893a113299dc60502994ce62c185c4a66f0a1c7b65165a2ca188c2fb53358612033a999c44b0a6d0e460e5839126554cc60248f0ea1531b0c18b90a8a65f0dfc0e69072a65b309c1b09080a65703942418e5aa653015496553278b6216b46c64c13859a304a992c1cd01ee39d2991c1cd03414c860728efe9d8f016c763531f839212aa98ec487078e102a10ec29d043a17da77bc4651dee029c02680cea6370ed435753198392055a98bc0f30ac24a7298ac57d0bf14c4e0708070a6230884140530f8b063fb2440c32711014c3607283aaa61710c42fb5309884236f280cd01900e14c1e193838706a14c1630686c30622193a61ac297186907ae2bd806900ce07aa981cfed052e47127f6c6071fd9362e2408d8a90af0b4442b4dc38a82370a963c601258d3efe0518fbe9e83184c7a050178c1e405a41bc1df106d023e06e808ea1af181486b51c18c2247027d7c1c31f5d122e042848a80db10ac01b806e800b1c7c36e806d000a095a735c0811cd547768ee83aa861f0c3c17f80d6a603014c7198144a5eb09046b752b380a60ffa902c32d069141ce07b8e9aa027047c2774e0185ca41ca0f0c0972025009633f8609004a380412292a70b4219dc80e912506950096304802503c2028c120911683c3182497a8025240a18248e181e107ea1f8c2d3859f044219d427b812f256600b20f0c1e10a454bfe4298fab08e54bf6273819725f7111429e52bb8912149c88f52978ce219cc08b52058c120fe490241e1804a4a5c304857d0b3e168411092bb08c210fc96692b303c14b3618286250ca146563049194a58b11140cc8f1aa52f0094304857d0b3e0fd429180250c1215f42cf83f907e2168411091c325663fae8f8802d025206542719296804b182401282411fd54aa607380a88fc715fc1f9859e851303741444025804a4b34304857d0b3e16841f983fb044208d496287e3005a13d495447e38f82006474b87e2a59b009496645bd8b7a19ea97cc38911114bde30492f58cfe4072979c1df073d154e29b853d0aa6076406b52d789261322012c6090cfe40742be859f0b4208841238235004a0fcc80092b3256b47c495a52b38f82006481b87d4804b19fc304901d0afa40e42fe884d05d6188c2cf85a1048e0ffc01292b31c664bcc96b81e125d6482c0c8820301de376c1b28282a5e71b0c18b81f1253d4a4e1fd9292a5e3074480152b59bc64ad401652ef818e3f0a976c1cd034d4bae0298148a57b4af457652e98a023ec2973c02d032a47ca972c4e107b54a5e0ac811693d7278488e89ea849f093c94b52e38c4a17e2970c54d06254b2615083a6a58f18842fc52c5a5764b1c962820f2591416e34b905aa5bf1f0c93d52dd8c12168296dc1df06f9256e1c5838912b504d609a820293570e1c4d54e7f832e39fa96cc2df05ca17e296bc57d0c1219fc357864520722132966d2cd19754b5616f829ca44f031491352d380aa) (q (ReplayFast.packedGroup 6 0x38a42d4825b18fa00dc21680710dae39b44928c750b0617cc2e2425b90a6034c0628461244e132c28886010b064fd20eec0d3018a4f8464481d3190a12342448c7f19020774216885318fa118431084ca83bb4f8464480b503a632142468c7f03ba1b5c2448c8107a201c4017803718fa118440d922683bb39b405f940d18e650742d4892504b631d40ee8c6d069e50de0e88c7a83bb07746428489286b17cc640541da83a50ce0e98c84a83b12244298c80a81b06fc12c81cd03a607446038c6f190a31ec8288081191231e41368269190e31dc63880e1059e00d4a068c83283a3b1c246848918fe32042df8852a83b10b42138c7d18fe16fc6fd540d885e5032a0dc0e1283309646034f2d85a23cb2a06c4831d8d439639b8742a0a3321c8728c7305b616b40e78c6d039a074c0e89051190a31ec1a7825b0e3e389498c50e5a1ca4f8e0e78c6ca7c3123c2488c7f26b313ec64253498a0631fa872c1d10456439404081cd18dd43966038c7b05ba06fc63c826d04d2074c63b8c8718e232140708633006a124435890e51d8e1d74213842d085e187c63f8c7d190616a46fd52bd98ee43ce1368c789e5b18cc17d4e7780d2035c82b82c905da0b8c63a8c7318ee082c73b82570e461cd47bd4f1185b611f425084950936187c6428c83190210bc0718e410a8a12ea76bc0e31d8d3a0e07a864a8e8b11fc1e284348bc709bca0c8c7684b30604115c27118f1060664380ef18e606040be8f3704b231fc76b8e171eaa31d400f802f18e24f84105822a84b33a0c6428f3718fa06046398c8701de018c2d7841f0786123420687451d0a39843ab892518ea0bac12c8c6d039e192c839849f19063204a0d8c7701ca18dc9a4425998e6321c2d78f3718fa107c1e18e83190a123420687451cc2249463a87431c4a060412c834f18f231ec13c81d11e5a31da12cc25900224c62115d0ef0b52249438d86d118f208ac13c93e28303178c0c080491e21178e644935918fa321c63985ad02fa502c63893e1257a43cc214872319061d842b685e30d3233a2a05c17d27894d66643863328394af663893e126b144ee21690db88360f2463e4ed7894603bc03190db05d631ec06b864b05b207346368c6f069e3b5c3828e6122764af2796c2eb01de018c9bf8c831e5a035a73bc5af0b5a31fc73b8c88a207322431a848501ca16a4164850318da01740e3825d18e60b9c63a940d211509760e3805d069e38bc74386cf0e3a004412e4e2f8016003488142f98c6a039416482ed05d231cc63a940b18e2249471782f8a8630b2417082e318e631ec105834f04ba1c0c76b50498c6a4122a17c73d1bce376c63f85a90822109c6434f9b9f3631e2a16cc7904d231c2a15c5ad190d4af695e8c70a853004c00a81530e06095a98bc7430e8a389473081530022095a8c8c4250ac2320a16ac08305aa3a1a777c2cd05a631dc7778c749feb3d1c7fa4e8380c603bc0be8f3703a6159463e84fb262e31fc64183c3090210746439191094a035c16482eb05de31d47418c72a62f4c5c70691a719d13cb616680e5094a127c6428c81010a12040309417263a3a1474381c9038a31b47968c6ea84f1034a12c5af190d508e0779065180e505c01a941ea8430edc63c541f81c601c28c8cf3718fa0f0c644838d0c6231dc13a9190a83b31dca0dc27918f150661c68c86a82f109420e8c071e6e31f217cc2a105f146462d58c7d27c2107c68491910bc933960418ce4a817504ca055415802a008a0c0c18118f1504e07282db084a30caa08c2a10ec9503e31985ad059a24f400682570e461cd430d493d859a017c49e540d8eba186aa05cc07257b09dc63c528b98da3e0e2848c849cc700040068e629c83021423f86ec9ab33e0c12b485782d231e21c6d28b10ae16ac21182d109020e3420687450eba35621c6c63505a203942d584230902018400784110e8a3a143ad875d0eae3a1c2f3861f09760e342a28e40a51716ac21184810e5a3a14208528798ee0b440728425186631cc6b8cd711f7b09a463c4d71990e16ac6b88c7082df05bc63c41699cce05a40868c6f038631ec1d79277199d2b860118c7e954b16c41e1848f08252a062b2850e94e7183418693c894df3ef456f4a19943228a45158d67257928ae5158aa9070e29ca514ca6f15c20e1c5524a19a50e25b46b38a17942e28a41c78a80942f0e2c1c48a1692db28ac1c583891431257628084f90cf5256e4ae895b12ce0e1c4b648c5922a4a2c462540982a20a1248ac9151139501e00e826494ff4a1c95e4a27944e0e3c53f5405959224bc09189c4a80721a447454018a1a19ea4ebc12113ad101602a8404a07f013c33f8681207d052e029814aa69311449a453ff809e4e9a99cc69325f3188499c51998702075c1bd4915a5f2222a434c869233224529fec6770be21dd29fdc30d27f3088406753f787120e2c50a41a182260682958c38b25612a5e52c8a97070e2b2a9d2c60125b24e92383c4250e0d4fd681c83fca7e700749f8c02b08054fbe26b91bea7db45ac6b753eb8112048c0d953e9861a193a9f3c6bb21794f9611082be98bb109c62e4cc38af6330a60fc673183d4f8e1508c76a7c331c42c88c7ca7bf13d42014ef98ede3be46a9500d8c1e40329eec8531f5611da9edc02b00520cca927c4d10cbe493a9ecc23d2519) (ReplayFast.packedGroup 6 0x106c2d484e3021a31b416980fb174a072424186cf010238bc6378c73022616da283c10d18da03ec014850705c20b8c16f8c7318f631d420d85a92136142e38186548a0f00840c0838381ea035a183d0f318e508ae385871d041604461a78254821b0b4c07d8ba5021a043c0888c6f010208ac183838319120b9417882eb05de31dc63d8c7518e6506c1b4805f0a0e31fc2848c85257a32046a984890e9d141e115838319120bbc63982eb18ea082c1698507284a095a283c22b070632241778c73021a31bc1788c7b05d631d41b4820b05a61d021c1c22b0a1631dc16f82e118ea31cc286871b070616a449243838a1a1c6c115850b18ee0b8463982df18ea082c570822b0a1631dc1708c73021a31bc1718c7b05be31d41b4810f0706141c6428c870d6216b4554450d821a31bc115850b18ee0b8c63d82df18ea0da41708c7304160b4c366450b8a1a31fc2858c73045603540148263083514362858c7304b2301c02d810d18de08ac1768c7b05ce31d4a0d8307018e020416980fb0302123c37a86d30e5e06a428683a51f4231e2286d41b1e5a321a285d41b09fe3214248830700be0434637808105a6397a21ac50d00450c1e0868c6f038a152a115c10d18de142c63f822b038a3e0a115c021030210d406b9065060e32247418c770c6a121406c822b18e604346378081127a0c1c644822b285631ca285c307191200840c0843501ae08ac63982d30a15143600a84128a17036412c90650873505c6198c06860f06042868c7b021a04440878ba5060e4ff433d4307886a10e4316862f03020434087850d18f6186c640802101ae036463782d301f60e8c1d08367074a0c1c63b82fb0e561c246a9850b190910e65d28181021a043c088850d18f6186c6408fb7087231fa30dc5f30ee910e60108181086a035c06c850d18f608ac639810d18de0b4c07d84870872152e27f8c848873017c04081c50de61c3478844378de61cdc2a54435886a143463d8181283a320c12c8c0701c231dc1d8940c886b215c23e822b18e6017c0868c6f01020b4c00d86f51d0e1bdc7308e850ea23a0464484350936124c63f8c830b6250540648769180e05b47874435821a31bc04082d308fa08ac639805f0dee1d447408c81191211f404082d300be1bdc3a88e871d0a1bd43ae884d086e149c64284a1092e31fc64185b1078e186c20684af086910de23e8029003610e421b83c5089e100463e4e8188fa128c252849f18fe321464085271d011d0638d86cd9d220a32286c7410a1a33bc0868c6f045631cc087811121ca017c5d2850b0cf617c4366450d8e8233bc0868c6f01020b4c0e1822b18e6017c087811121ca1bdc3a88eef0e1a03ec5d28c85280232042938d5306d231d42f8867b08720f1c2868c7ea80331bc02f85f30d9b1b3463a50e5974a4394642848d091231fc64092bd8bde5002872cba50a1231fc8728487190143962f7850b0cf53bbe3a08cef021a31bc0e1822b18e6017c0408111021e0b4c01486f31dde321487284810a1231fa872c741021a31bc0e1808105a608ac639805f19de1bcc010818108fa421e83280d69ddf2e942468c7f1f6e43ba677c02103020364a0e80d70932320a3a0c10d18de08ac6398021030232243a080d9283a035c6418495092e124c63f8c851902149c84290e519dd1d06644810d18de070c1158c7300be020416987411cbf3a1c742850318fe16c472f84128e83043c0868491091e32142838c7e845704440878027174a09941158c7f0b6f16e42e0867a84572e94088810f004e09942db8c890b52043463782d31dde08ac6038741091e50746418493092e32046428c87078e149c213908708191d061158741180d3bbe5d28111021e009c13285b7191200840c080d71dde301c2f180f319053bbe010818101ae0364088810f004e09940868c6f05a61d065d285b71912123c2d48081190e109c42b874085a70b2401081811dde322401382d304ca18a406b8c870b524af463f80bf04b2301c213841118f21d1c13486e1284631c295ec2d3257a3bbc64452bd804e3372777c2d305a24af22dec2650b6f16dc2de42d398e60b6463d82cd18ee0b4c0108cfc85a731cc16c8c7b059206041d182db1912127c64084a318fe0f1c2528c8500423bbc64182d318ea0b6463d80bf01f60d9c1bb8c6f1aa61c2c7429417284d3bbe16d8c89030212647774f119aa60d9c1d147358b5a0b6c12b87230eb21cd478854378b5216fc3b48c7ea86b099c6385433810a50d463a4e9b85ca3a6aa06c16b0e0105561a7815515cd07767308654830350640c081dd19064f8e2178c86830307746418181090650ca376c4fb18fd06060ee8c83283a4f8ca068c73037e06040e681d1180e31bc63d808105b21bb2a0ec0e328314f8ea0c85a927c631fc0df80d3283a106c42983c9190231f40429436a83b5034a0e8c72a86f00dc76353e3a86e4f8aa1dc41d1f0d50de0ee8c83090250346398181039a07446038c6f18f6038c4b45357869e1e220eec1dd2831414664085a910a5077664381dd01c231dc06980c520a232242b6825b8c8e13320eec1dd281a31cc0df825b18fe16bc2139357283b0b64a1b425ba81a31cc0e98c8503ba06fc12d8c81010a074463d8d730e3a5074a1cc50318d9507616c834f04aa0044367425b87a2503463980d310a6))))) (q (q (q (ReplayFast.packedGroup 6 0x32242d680b102a9055e0c080d9283a320ca0d8c771d3632243b580d718fe124c08683c71901045e30382c6821b109c684402181f23a6a002c00518fe045c6378021091a121c2408c851902320c2b08770804300840c08369190a04340ab8c89094a035c832800518fe0e4c63994170042055c6448369190a380463b8259180e50946094157821a0da46428021022e31bc0ab8c771e26320c0028c7f072631cc1c182d304b210e20abc00518fe0e4c6398369190a043401082591f96301ca098c82821b0e4c639800518fe043463682d3075a055c21a8c890b62097463d82e305d231dc63a82f9124a320c3918747210a2a946408df118f9055e06a839318e60da4642800518fe043463680fb01625074a0d8c8318ee152c17282df02ae322463a87050b62077221ac39318e6043463682d301f60bc41758c7b18ea071c1a78efc875b0e4c6398369190a045c637810d18da0b4c07d8533190202141d6843519120bc463d81c71db510d608b8c6f06d232142998c810a4a0e4c639800518fe16c484443ad81aa0da4642810d18da03ec058941d2836320c63b854b02ae1bfc3a5811718de001463f85250a6633dc640439384b2301c1c982e118ee506c0868c6d05da31ec0e382e718ea020c1778c89018e0da4642811718de001463f82d301f639a40ae8f21250e065c6fa8c828727045c63781150226009c5d283930b7a32221c9c393075a301c0028d7118fd0eb600285e318fd0e662ac84b687270da464280211f96320a1c1c02103020364a0e80d7092e320a1b4c36918e6043463681c9000a31fc16990f318ee31e4a0d827104d20e0c6038c71006a01c4370850d1d8e1d1c2d49126870709c46438427180d0da61c18c77000a31fc1cc8c890b620eb40868c6d03020e4c1b4861f069e3e6c63d43ad821a31b407d82df05c631d463d834f0a164c621c9c39919120e0c63b811718de043463680fb06ce06541d682e318f60d3c1c9873326310eb61c18c7701ea001463f8399191216c40868c6d0392045c63782d3004206041b4941d0c3e320c1a7932518f631e464083ad0ede07ec0ae931687330e0c63b810d18da072408b8c6f05a603ec0c082e519de10d473486cf02ba0d3c63d83b101ea0e640ca81fa886b020ca19418d8b6206321c1d41b06d3043463681c9000a31fc169822ba84a06367ec93550825045e08b8c7b045631dc0c68021030204340c1802900360e8c8f892b8822f08ac08b8c76845710d4644802103020b946778383086a32240868c6d038202040028c7f00ba0b4c23e849f09321bdc6408c830e8e0f1ca0b840a822f0634a0d811718e604346368969000a31fc01081810b690636a0d84351912045c639810d18da07040028c7f05a603ec0c082f105d631ec63a834f06d208ac283818d091a12042928c851906158474c4435822e31cc0868c6d0382001463f82d30b62123c21a870318ee506c366834f0de631ea381c435000a31fc08b8c730b62043463682df286231d221ac00518fe045c63985b1021a31b407d8021030210d406c941d2836187c06b8c8318ee0d3c24b849318f631e46428c81075a3d7c77c4435800a31fc247811718e616c40868c6d0382020402e82d30dea1bdc730874708691b360028c7f091e043463681c105a6020408b8c730b6239c230fc00518fe043463680fb0042060406c941d01ae320c24b8493190a356c6404117804e045c30f941b18ee195617082648c3f045c30f810d18da0704040800518fe0b4c32a8c8918f209c46438c070b5625da32ac117004e4a6a30fc00518fe009c247929b1911045e08b8c868a0f04346368081038203ec16986ce822f060c0028c7f021a00840c0811705de141c2dac47d0902421a283c10d000a060c08b82ef19de16a40868c6d038202040028c7f05a631e41388977180d045e94b91930b8619d408b4005821a31b402e82d3174a001428385a90d9a16d463985bf1912321c2dd8c6f0102070432a86f50e5e1d743818c7b21e631dc3198f2d0716187a381cba50a0e16d463982630b8216e4014801b0042009c0c090630745195628385b518e6098c010818101b2507406b8495190516ee08981150b6d16d60868c6d0b6a07249ac45b58052008400d810d18da00141a78c7b05a6141c2d486cd0de6060463c85b518ee0eb41cc91f10ed6320ca0e8ce518ea212c95c45b5821a31b40028c79069e31ec1d785070e0616d42dd82d30d9a16a40868c6d000a0d3c63d86f30052006c010802703022e9432a4703a8361b34644940f190d1bce17182e918ee31d4a0d8ce48d9b141c002810d18da00a400d8021004e06045d293e118f2322466e85bb0b6a31cc1a78c7b05e20ebc32ad0630731152e0868c6d004206042a545078052141c20d461b9c4a1b74039454b9f2203e463d8ee5069e31ca286c2d31bb631d40418ec68a0f00140868c6d05a603ec01380d5019211f4250849b092a09946428c81190631cc0e48085283a0d3c63d8c791cd205746674005821a31b416980fb000a11f4250849b092a32146408c8303920214a0e86ce800b50642838c770a1a320c01484e30836043463680fb03022e9427d8c850392055c712800502ba31e4832856d0e02133426483bb1f1d0016a0d85a9021a31b41698ba5000a31cc2db85bf0226322463784911cd514369ac941d0052) (ReplayFast.packedGroup 6 0xb346f38c728003000c000800b18fe055c832400b8006120483240018002000c63c83af24ed0016194834a8003000c00080f518ed000600180d904b2301c02d816f18da31ec0e380011d0e1c74739800518e60d3c0888011213500160b78c6d18f6071c12c8c0700b6000c06c80010ec61b5c0058c7d001e00bc01a8c71041a000c06380c304b2301c00282650b5200b496583c9190231fc7688c86801f05bc6368c7b038e0964603805b0006036400087630dae02d4832400198f605bc6368003018600140418085001a31d4640800118e2083c9948c7d00161b5c73681111f7a31ca005c00304b2301c16990648003002c0b78c6d18f60004639834f0f121c7c712909a8003000c83280f704b2301c0418c75001e000417980d91bb616a46438637085e01c436b86df0e7a1d6ca1b85e70ca237943ed40b584b2301c00180d927c601c2039c5a90821000e0018c7f00e602d42508155190902d605a8c7b00e606340018c7f00d206040b48c6d039232147c68209191102d6039800304ae31fa039c22b190606340018c7f00e602d463982cd04b2301ca0d80c118fa00dc2158ec71cc6021482840c1800631fc1e480c118ea08ac641800318fe01a403981810416106c82b80d718f60bac881420b84b2301c02d8073283602d463982cd000631fc24d8c810942321484187290456320c2518c890c6a0bec1d280d50302082c1d08c7a841701cc05a8c73059a506c12c8c0700b606340018c7f0936320404286f70ebe128464290830e5208ac64184a3191218d417d83a50d62152463c855902fe43e2060c22b190606340018c7f00e602d463982cd04b2301ca0d805b0302020c1058ce521163a1c2d487270eba1b6c1698c7d079243bc20d8c8901aa18d4060828d0c3a0e941c48f6118f50b4e01b842b283d08ae0c6800318fe01a403980b518e60b3412c8c072836016c0c084950456321c06b82eb18ea020c1698e8719ca1b6c2d48fc71bf631f2169c22b000631fc03484950302035c17882d28457321c1158c81010a32240018c7f092a063403980b518e60b3412c8c072836016c0c086330b5a39dc63d82d309163f5c738838b0e523cb2169cc7b04af071c0e5928a8457000c63f88530b5202d40018c7f00e632241158c7b031a31cc166941b04ba50e2115c00318fe12540c68181041339dc643418d88fa000c63f806903024f84644818d190a120c2448c83190239d442986271e49063600186ec82d34d24001c169017a000a0b4c259180e01cca0d80b518e60b34a128383190d000e0018065031a121c2468c8102d232120c6c073016a31cc166941b045505a60b48c83092e096460381811cea0634210919104ad063603980b518e60b3412c8c07283630cc6448c8705d616bc63a89250e4639b43a386d7081e001c989400382d2320c03980b518e60b3412c8c07283631b463c82090b5206346448c87084e0e0c2468c850ace000c63d8f8d075e448a001c34f15ce1c7c7368e250dae426c0019312831b01cc05a8c73059a506c0c6420980e602d463982cd28360824644818d891e0632104c169190601cc05a8c73059a09646038181190e12642d7842703723b447648c81190a159c1048c75124a39b436b8fc704af31f423084c8841320249bf416980e602d463982cd04b2301ca0d84250902509436440b5816a0b9c63a82ef191201cca0d8c870c663ef41048c70816b019c0c080b5190639d4640825702d231fa12bc0b51906019c0c08f0a82d302d46418067030205a47838c8482d302d46418067190e01cc12c8c070302035c24c8c890b560b44768815582aa31e205ac06700e60bcc0c08c8701ae02d46438169083231fa0b4c073071a18a4644415582d20724636407380e631da086c461099502ce212941e80e7321c1838073030216b42d78c8918fe0b94782407384b2301c039806500ce01a40598c7318fe109c63c827318e2081c01a80710dae1cf47368257017e1042039c2d31912060416d807318e6171c1b48eeb01ae31d40aa82e30106249463d871d09f64f846b98c8480e70b6c1698c8904b2301c00281811dca106463f8427075a320c2498c81078e04343a386e104ce31c401a839300e60be405943ada83a0e4ca1a42db85b60c1a1c9c259180e109c01a847d20c10b6e1698c8904b2301c0c082db06d23bac06b8c7502aa249473686d7072631fc247838287270964603913b04b2301c038803721b50da616d8259180e060406a847d06d20e0c63f876b0942126c6418c85190218c42178e410e6a07140e5820b18de31ec63a837720d6081c6384383884e1b221b4c259180e05bc05942f982ba056a169c259180e060401082e51906035ca0e847d0946127c2528c7f1902321476980851d0a3f4401a8c7104ce31cc0c08d7318f607761d883a082af120c9ac40b598ee18dca0d8265041a0854638820918e902ce0ee8c6d283631dca0e8c83030205543b58c7f084e02d405880b302ae3214784806718e616bca1493170819055e0ee8c6d283631dca0e8c83030205543b58c7f084e02d416981570822019c2d78c7285a7109c3a187471c4a1b84102800300e50776a0d8c77283a320c0c0815d28421c020aac15502df05bc002818102b50556a0d8c77283a320c0c08c6d18f20edc0aa815d0e010556a0d8c7705c231cc1718c7b05ca)) (q (ReplayFast.packedGroup 6 0x1aa43264caf955617745474c0d981a32e40728cae981b037406f8d688b772d9c2a18b6e8433126c9c440638792018c6ed841b10a637e406a8265043217fa031c063009209ac1e485151df1018e1378049079209ac0318f0f00fa032420d826109f60f2420d802d09c616e42df8e29274e16ec6068c1b20c60b1c3e145bb8b7614e277cc40307fe183c6b74c9980fe021464c4ef79bc613da777c3e708bd2a161c78a849ddb19ec273c4e709ca00b276dc0f507620c725e1c57d123224ea2d2cbc302961692769c209093e3fb2768c4c50ca53b26303858b052a17e2598cddb0bf12c962b084c695e70a5c78c437583ae0dd40d0492995e62c941f28b30922f031406984cc91c7245c47189289d8b36749938d469d3712148244e9197162e342e78b849d070e6c8f883589d03112429d853d1f1a19d42ff4e7981060b2c7434e7781f2133267bccf71dda4c72738c2972629137633c84db09ba49347fb4e6f88ee3b142394e6d893e3ac2735c4450005399634691d49cc7021c9f2408f811e39e47374e4ba5622a4271dc49f089925060c28ea090d321a4a018941023a27a24dac287272d24c614885fa887310e434e49198c563f1248bc8e3122d08c6118823f0059238e71d88e3126116de72583330b6d238e1c78918881b1034471812310f9221e4a585dd129d22164429005110d24fe4da893f023e04744f349b591ce219c091888493330e2c1c48998935726ac4da43938726240a72fc67724f539766a787651ac939061c38f669c770e241c389229c5f0c6c7508df58a82459a550cadd154239ec5c14de78bea19ea6b9d36509ed35c66ed826505de4c52514d32325c1285e50b8a289abb0e2474f49df81ee277a383c4230e0d356e34093ee888311049ea407581c201d26a9c1d31f4934a60768ef69a4f12149904d098c024592144c1c3051133de243911e84b703e412d4cef8d861bb2672c481287510d634b8434996305dc76a40bf81f202fa656c1cf2819328e1ad93d89913036c9b74c8780624df2642c16726bd320e34b93409903183496146e983761ba263fc6031f3931f6300938098f701fc9b34c7983aa397263bc0ed276931d60308fae8aa7137c2a94c738c024a92638c0e11fa131be308916e87a70f241e984f698db125448645478a8e12aa3d6c5f70bfa128c3d64c33a8120a0a074c0e91dcd016607480589827014471d417582ea355a603c04f079611a4200410d892604325d2c1d720ad0ece1d986ae90b3037442c808a970f072c358909c96f744646c445298ab614a4253843108e52ce61799130964f0e6c6bf4b198bae298257ac61306f245448f84ae78d860c5c203493da60a24f42834ae18cfe42b2554c6931ade09a487b4aa58c263fa2530c6170c71277e24c81548a9708d42a5498185de0a0a38dc68120391b46308830922b50c1e36183068d971dd46ed837a87bf01549f8825084b7126412d411b840e017c153803b00fe1c6c1ef86e50da21b2c78a811b045125de2a9844901ae25a62aa92b6855f0224157493d8932463407b8154927717f42fb892585d618b248ac61705cd1ca627a8728921b15b479e48c580a64f7a44fc0f50405215e9ed8fb090773a147c3421f8536087a0a4c05309ea38cc0a4478984f61dd617682648edf12c431f47698c06169a3afc4df20211d768f085948eb715cc32c90ab0bf11d460c6867525f51d3e1f284f28e8337147ba47378bba176c591473595ea2bfc1f18b268e67450c8a046418c8a1904357472f8d764fa2395c06925591ca6029913908051c9e00e802702891c8e063918a8e3f009c0159209201a100a38ec0531efd02ae07480aa8e230e1c1c78ab68e17122482e470581661204888470380a201340de46f79f9a4c72085c10b22511bce14b93cf1032455a376c60d1fd11ba607486df8096029a367c68b14811b3636090208d931a0c950867a8c8f17f4162849f21d1189e3008607063902d605a8b390c3a177c2ec8b7a8c3b2ce430e8b808c3f181489a461d8b1a2ce45c345e380560a7417586a28b8f162c0c645bd82ee355a2dac35b2519152e78685a28a93181c14b82c4881f04ec207450d8c1a08fc88b450b8c424c3a283c6c30c1a0c4432b44978c4a3e12247c5a30cee0d2a245c3f709ed10e6345868714c110d62c2925e8867184c163440f849200120a1c029003e050a206c40d127604744ef440d823e048448643af932a26342588980875b127483640c1818232c465182a119590e4e4a7811d14110e3635583be870733c466a815f18850da60e6938a860f0c441df42fb839a07f217cc60d0c26132a173c5cf0c710b6e300884d1cca17da146c6c32125096630a931484af0c848b58c1c84570f748a4420b8bbe1662104c607052e17f20c6c4451f3d06060168de324b5030e06191fb01ee4ca423b416f8d5611cc77a847882d3184c94741578906072c3b1415585e2402a088c915118a0e2c1c7889e81b3120c06f84530a4e0624388870d0ea21ba42198007011903060608d5d054a34a2060c2a70546349a05fc2e50c8e0c7205ac83b1632215458f4011809e4b2a007c62d093e17f2005c43f000718147e240018002000c07a8c77059631d41688c89059a31cc05f8259180e002ca1786d68017000c07a8c77001631fc00082cd18e6508ca16400b80020b2c63a82d11912) (ReplayFast.packedGroup 6 0x24d45808e2f1ee62742828c06903d63ef451f8a8f16460e3c34791c5161a41448ea8a8ca0a32c5482889d122621b0c30683110d5e47849ce80cca3c32c0458a926307fa2f9c914835f11a941463619050a3bb460c4bd51ad871e49120f5cfbd235a2c345918ab5151e28fc1c7868f23aa1adc583854103d60c4a8d6cfbd147e46b44e891c5126a428c46a8a8f064e147c49a90a7160147162888fbd160246b451f89d1245207bc46a51ad9c5e01a2770c60b1dc11d6e300875aa323112c2fb488191020c4a843c60d22e93ef66f29005148138be34186cc80d301a41b58a3f16462a3c7178a8d960e0c6e1c7831b0a822a347b34e2f951e0e3c3478511164347545864a8d83061e02367c35521811a7619390a680d301a41b58b23147e2a3c1c78e2e86d71a746f286ce80d301a43508b23160228fc5478b070d1e0c9c1c784d30cca15cc35a836b0c2a0a1c2fc8605210d1cde2c190548d9f3ef451c40698d9e2a348028b01162a28fc58383270d1e134c03446cf962e1cdc590469d8d3a0e743674e4b8c5218ac06b4d5187fa100c1e58d508e23392c5108e4b0e2229ea8c6c62921d6126c7e24e4b9c960e1c9588a40a3170d7c49e516f9d2e2a3a8b3c681204145968ee81b2a2b7460c4e8515789ae449a8a8c2fd0616035a705c0c71c15360e06480d303f50c3e0c8830e99ef149c67b4cb3a2a2360c22984511965360e6c18457196d454665c8d9108aa36128a4c01d0539451e97681bca28b04fc968443b887639da59ccb392259450e9b18400a2633a5c89889d083b7076c287513b850244ec13e5141850209f4024913b81e23c3a89ad2cf26b92a365468a8e93030b944c05131844a25ea894c07d057609fa577caef16093c0e18a8f029def2c046f28a328033006477b47c580321f1276ec0191db93b3600c8ecc9ddb006477644e78032139a782c0191e09304e00c8c1289bb006426e4231803208c2740c0191d013a0e00c8e828f5b00643d64977803225da4efc01913bd2e9600c8ba495eb006457a493d803224f2780c0191e011d0600c8740875b00641d6471f80321c7a085c01902151df600c877ca24f006492e46c980321b2224bc019092d39d600c8e74802300640084ff580323fd2891c0192651008600c802082ab00640aa41818032060288fc01927a5446600c93d09e1b006478650638032418a781c0191e052a0e00c8a82a22f00649bf5103803247f2187c019061d41ce00c9072a1ef00649a14e0180323802879c019265d43a600c92e69fd700647f545538032154a872c0192569436e00c92ca849f00641274f9380323e4a856c0192541427600c9292a1370064926508b803247c2844c01923e5403600c900c9dd700647754cfd803233f2180c01906013f5600c8fd49ff300647fc4fdd80323f727e5c0191f953e3600c8f8c9e270064789423b803208ea6f6c0191bd9035e00c80d6805b00640164de38032378a843cf7709d942162538eeea1070f9c463506d86520d6c1555065a06e08848d680cca0c337147f6505d963e2ad4837897aa0af10c429f50518d064082824c019014644b47df9325037914a688e83dd0a51403e0c182871d4d402e14385f89fb308943ae4fd7a06e28f27d7c355061208f47d74a8d9516176c5464fcd8d0637a27e3c61301460b127deca3d0bb628fa397c60d0e5d116621884589f5f3ebc8604fb78c6211627d7c171050936fe28d88ce9b7303b42654d199b7e36e42938d1887f300642be84451f3e0a6c7d784e707f231fa7d7c019088a15f47cf829b1f3a133c1fc83f127a13e9633b8cd30bf13e863c081df0c021a0480082990741133e00c92fb033a111430084cf09863b3424b82990bf53e7600c92fb033e4044222860106ee1d042fd8f8d09863e6e04a84769f230a5c8e2820892230fec48884f69f1f4b647c2c0eb06393e0e1ad8e229ec33d841bb92fa9efb129478e4f618c0a11140c685fb0b063df20d2d011185a19d40d24f25803206647b0900f02763c920d2c445031a069429d4f779602498c58a4f758032139c999802c9ec300141948199185a1c0c80a920a9b8b00646e24e418256377600c926c84b30a1c12c4da986264b3c86f4d518c0a11da679c6070d5d152e00c854a90270064412900f0526139a408c1cd036a07ea406c01902764a8a00cc019228e0d848a390bf003120261e183e88497092c30892a690071b0c20347d58c163fa23bcc6070bf10a36305828c8e6704fc27b41eb83063902032c52508990066032801903d60d7439941eb80ca07ac3bc83648f8318447f447798f82144c40180190faa07ac9148778900b091460e47f39b5e35442d78da88b1f0e1c9648ddc83d7019400c914506c62042066c0a30865032e058806e80d3163c2764067827e13dc33c834880cb451c06680cb07421fcc00c880d00d2019c3ea8813100a0e2c0f5880900c92036034806719e600643ea8813101a0e2c35d80650d4e1a4c404d211101133ce67980190faa20242e7806499e701a403386931eed0196033806519e53d7e30f867520213c9633c84e71e430a6c1c04f1180a6487a785c297202a0dfc33b81df1e863fb2784c67b06f24dd2783cb0d0bba2dd2383c70718ce4c246e44b138bee17f417593748e0f2c4c3838c5e9d9b12f47664f058cfe47ac8314efd8b0208342d04ef98d5a))) (q (q (ReplayFast.packedGroup 6 0x1c942e6414182820d541a18284828304c40a0851506aa0d1c62e823327dd0e8e18b83a29d5b384c1a486790ce63ab2378d0130e550e8e1aa941928361b0c1df86f11e7a07441d182f10c02194aa0dc17325a150663618355077e07448979419074548160b2920502b550661aa8e3105d9232e46588d70a862332892d1250a463dfc1a5530189ea4c02631c52718c533e64ae8706989b33e462684210856369267ccda1189210946cf4c2199f23082a0bc583281d505634b858312ba1722a09c6010cad503e82d90570059503642990ef1099502623988530e0d4d0601484028b9b19cc2e6841718164972375c13f268108be01d82a71e2a1bac1175403963e2bdc2588b0c93bf277c1df540191a6231c25888cca7fb15b43834cf999fe10ac67c4c4d989610746264e7d9a0217f473e838ca7e3404c1e5937ca7df1dd461986c5225d237e2638c3c91b7237c47784af11b54f4e9e98c2ea7d3240c2ee88f8a7cb2dec03453e3a22601a29bed0ad26f9237e25684b311bd4f8661e8068a7bf110c5c453db899a12643518b88a7b30ff420183cb0c0a1a8c01485890bfa0bac9ec4fa78c0e3e9a9ecc29d028a4b425c9cb15126a2c044bd8b9315ed363e9ec85ad0b5e363a9eccd3f0b5635229eac4c704b61a8a9e9cd3f084a350a9e8c00f0bf14f36175829c9c3f4edc702800f0b12387a9dbcdc50bf14ed63838068a72705c41a6538180a6100a3c4c34706561e229afc029003e0512955cf8b069944be06380d103f939de24a8e76972300cc01880008eeb0a0c3ba83be8e0f2e4438347898f120efa6eac4251ba930f69af912f085e10a461e512f988e10ac6c35113a5564e025bdcb7b222644bc621538b89ea4d061f79340a7130fd42635381988e365c2128d8ca6ff19dc1ed45858cee16142c3937da3d60d229b7c4ad1675444e889841d18791bc606a86f0a6cf014c462802902894d8e7158f1ea6bf365c621842d1b094c26984834ca6b30f949aac4ed0cbe164a9a8c61524312916522869aa6930c049c980d69f0709147c14e83a1d23a0c016534381c601ba9a0c92306914cce1ce88b2a65f15ec6ad424f80ce0fcc1274f0d827a04bc7864e83832a07447415329a25a436c0b45081a5ea0904308908105812ce659c80cca64f0b3c9954b2d89662cb2399c4dd0e654c96110932185820b1c6ed9350a5270fd49c145cba02e4a4c2e549238cf2248a720c3291c81496e34c836a9da31b0476852498982492276dc2e31db5354e07b8d5287e315fc1f84c998102326226dc4db24b5191e32385f881870264061501980b6406274dc2d11d35457e1f0915e92ef137c4bb4705884a1c1238fc01d0e3d097616c825c81b3071406c5319885e4eda98bc6072799093e12792c2a627361c6c6841d1b2d4c260298f8aa5cf15c423d52e1828231728a9d19922a54b6e6d38c4f0842368a2e6c6970cee17348564f7f8cf20d047bf48d987ca0f8c46c507d848641f2549c3e507c62a4a2e6c4170b994b2e26f9126a027090c029834c9eff496c4914ddda3d6426c1a6471d86521a0c7bf871d04860012491c32b23d6122c856468b873a1a6c32d868b113a2964809892297130d6c85690f7004e37723fdcb830ba22e2215cc2b90ff539061ad8e4125a141fe121907ea48b046481641d783ae3d0a286c09d0a1914fe0ce853ea4070674780853b0cf24b6a780c19d0a7928ae96d835892db25b45154a458cb61a2c3449203148a42bc53542ed862e0a14141815105de0bb492245518aa23c02964d2c3048608cc5c3506792d2137c73f9066a5870d1c1a6813b21594af6406834a970f20348568348892312445c352b985c64852855c38521554ade3068a73047a0c346ed82c704fe09f41ad807ca40f0fd49035287a50e0b02494c3e112514ad651d85d51479455e30a9352a13b15ec8ec448f848a427424745b5848a16d262ec68122ad2e4662e8b9118a210a462d52aba556310c2138d888343135c29b853d242215540d052b1870a43a438852ad828e0002953c4e7033614f2770c6c11dc12cce1f08b32a54b0d6c34183291c464b44119824302561df489851d781920c721f8c3f123ad4a8e04d8476a01b183c806448f848a123a903c60f204a4e0c0979206a543139c29b529b848e08d401652979ade470c123802c891f168c24792938afe16048f5528f8d3e401494752078fc619fc2cf86750cde481a947c65d0d120cdc503528b8c463ac27a7c1d71e9d4a1e8bc82c2a01b169c1f8900c840303240698200a4db0c34067508da11a0b0229fc4e70a7d498e18682972191497e1779272a4bb135c287524d8bb22dfa4b4c4df12d14916361838d0c9d087610e85faa43f1804310864ca4231a0426c867aa3d705048f5409588ee14dc04a84e6a40f304c27b51fd80aa481a8f9c1df01ad47c625282e501ad47ae098802ca3c304bc01651c5825e00628dfc2f51d6538c61aa92d1065238c411982430d06160c898c10b237d415e2709126a0a3041c0a24a8d813a100234ec5831ab5103e194840f202a0654830406980d23ef45918a3f151e41448988b0d0d3a46b4546469d80d23ef45918b15147e2a3c0f59051126a44c45868b0120ae274434e8b00a0af0e3c9228b070d861a3c34191c512f61adc2a08f4d09be3a849318af70306415c8bd51c5a732185498251318a22) (ReplayFast.packedGroup 6 0x368a5c9c423083e3682540ca8106524b4455cd05106b12a0654093d90c0a11ea540c1eb07fa2e4c6be8d7f085235e247bc8f727d11cae21d83a9156906860d0832925a2388c12182330556172c0958683170e05140838359282e1b34391c0d10baa30ca21dc36b156a28fc1c58b2283432e1c09585cb0d06068411e90c11f16012c391856f022e1abc1858626834304ac2e581a1069a0d24119824504860cb401685170b72159433c832d264614e4341856f0cee19cc2b687231b0607ac540872b087516e60e7920488773d34680902107362e4c6268e030b71068655c812b1b062e1c2e5843b048a37b41a38f8b261219cc00f91df0836068221dc5cb0ade1a0c7a685cb170e1a0c2b7856d20420ff409581eb07361c8c7048b93189a10ec6194ab98a2e172a549c5750b2635d41f28a9314860e1c55c48f78bc2177c47b4b93942e495c53f4b878a22172a599c6ab08f525fe0638264924703548eb47fb849201f407881168f134f9c2914585865242b42f185848eeb25b42e98a168ed7032418e8c328e4b106c877885301aa0872378d2c70b06188496f46eb8c0231cc2fb46cfa1b631cc16d45d581a2031418e41a383460d622e5c12b03fd16e620b862d0bfd161633b84412159077e3fd85d50bb62dfa0edc6730cf2077c0ed444188863e7a1abc5890bfd0d560dd847885730f9c5ac414182822e12124cf551e1e01141a6412b86aa04aca058248849f496c58f8b1b1e462c8a124d393025507e630293d0825704ac0fa8faf03f108de961823704922e1a0fcc1f9268a04ac1aa81f9049e0c0a0fcc12b06aa07e41a4813f06ad07e609581ed06aa161419583290cee07e4095835500ce4a449f882830f8639f417785fe83f307e415c844102560d541abc3570b0b42fc291444183f20ae4220455396662d32220c67302560d54859830383da148a15cc12b06aa04fc03391450692404c375840107960c0c18a832d0572154c8a343a387c60f944bf41f986aa04ac1a3867325224a34859852283430594540412b834204ac1aa81f903ee07a490283a3069219e4339832d06562a0436283552136105c3ba43a3825607e40d0805106aa07dc36281e9240a08cc08587750d2e0e8a0fcc44106aa04ac1a481f906060684196909b0ce619e40fb81e901ae481420a8a80888306841d8830302560d5412280510a2e07dc0f48511028a00a40838403182201a49fe876b18790686095835503420d1c3398679069a1b143c48165074710ec540438d932217744ca428d995e2a8a0d0c30306aa0d341a3812b03f219cc33c816503d22a0406b8419071904ae1aa90bf025504de221828a825704dc146812a8283252c5b38aa3128229b2095c12b028204dc1d1844110a60d540d08245047a08cc1218f4902de1dd2220c12b06aa105c220834d06920cb484d444182560e8c1aa843b8d060a1402883430466503c2dc8282874704ac09b83551cee0e8c1a683491d260cb4378847507a2426a1d1c137028204ac21d885306060c248e783a3048a090c7a48475122e1daa21dc12b02820d5421d83470466090c605443b8256105c0a090ad20fe148a095c137051a04aa0f3cdcd1baa31aa095c141025604dc1aa81e706920d1c02882330a462e2421d828318661b2c06a84411c423ab221dc35503ce0d1c1a480511c9e148c5c4822127aa444c92d8b1f163633ac58a41e786aa0ca4291907f1712110421d8c3301a203540f3443b8652148c83f83a3062a4f6c122835527c50e8e1aa83a30341079e2ab8eac8257050409b83551c62079c11e8233048604ac1a486770a46307c133826327be39f2095c683068604aa0f3c3551c260d320a0c141026e135c28a83550d064e2c2808ce90262079c21d8c1306863ec221dc51506aa0d1c19593ef07470c0c1c641e7882e1b3a0a0c137051a14541aa938b19d204c40a081e70466426c9f78303062a3a4c1d189171c1a056c73a925d0cde4b921d1c44308e9079e1aa938b09ae145471183470b9619dc195892300d20f6c9f7843b0e0d050609b83552716135c367858508860f6a09bc355217e0d540a08303062a04dc39283a3172608cc12181e718171a0c291895d07aa43da0f3d0ad082a035c0f3852287471c941aa8683181608cc121937d07aa0e8c194895c87471c941aa8c0b0466090c9be83c90746091426393e0981704dc0a0830317270d541c64725826e050418483030746131c1aa8725071a09141fe870724b6500c5c94725826e050418183a3098e0d5428a838d048a02d439283491506496ca018d9695074c04383472586aa0504181813707460e3412284c706524f8a1c6c34705020cac132413786aa0e3420b86cf026e08cc12190f70a4504de1aa834d068e42b409b85228d9f16146ad832d065637721c6ce310746131c1c688050b9b0ff49da438d82820d542c28d5b065a0cac6ee801f071a099c541438d86aa38c41d184c7069a13d48ef93e482830e8c26383550282384c9688cb500d20ff461e412b8216449c095852283430d5414241418746131c1aa851502820d349688cb5046601a471593ef069a090c1a490ad082e0cb433b867304661b3c96885150b9a1f0c13184350e0e448c0d08725071a3e22392cc0b0e4a49722e6c349065a19dc33992d1069a135c28a8683182e448c0d085cd071a2c4a2e6d0ad065a)) (q (ReplayFast.packedGroup 6 0x4b24121812d20ad173634185cd068e17a61198243282d173603b92c900ee019c2f488050b9917a600f86830b0a1814221857102d1173600f8417086a144428b868307fa18742f485711c2e17323bacf790a9a4b241e8851920cd1dae0cc84e5089614f239ac7350aa5019e03383290d0601dc9648589228a1e8429f85228dd703548a5453f89c241d209ac5b5049214fa03dcf6305e2452a033c0772592019c03d8077025618042c481350bee0aac42d92b6826b007c014802b0d4618042dc93b708960a7406380d1015204d2033c07b0d46019a367ca170f8e25b41f2877521a1111e50b90d112d9019e367806707aa01dc223802b00f617dc1ab8607053a4b546ed80c7050605f493946cf882e019a34dccd9181e10ac66b465b8b5a16ac6a6461d8cf24dfa033c07b0b12019c2fb860706ae1f0c01592d5003e385c1414067898e01ec2c4865b20f201dc1e5806708961bac30e823d19461fea30ec4c70d3604ac014839b2552187439186cf0232451a391c7231726367c2148da48e47369c6088daa8dd71a6c033801f005200ac09587070caa08f439186cf034e046490546cf92f2302a32dc3cb0d3601dc03384c70b9a05f4291407b80ee4b2403b807b088e00ac1ea8cdd0cb61bac11e830d04f9196e03d865b094604ac20b85b50c5a034428d82028d3709143b4465b80ee196c651807b0256105c0be853e8cb701dc03d83c900ce148a223c3d1259101ee03b807b088e196c80992c9005600a41e78d65047a4ca412d80cc8cb73efc96485890bc7178c220444780ee01ec22192c8826b04d48a343db953e2b6c1c38a6880f7111c9a2807b00ee0f6c28983fc8b6b031c064862c87b71a0c1ed83470692090c0968dc518264b22223c077088e16d43d0807b0cb60f6e33b867907b64b2232dc51507f916e62c486ea891f0b9418e444780ee4b24223823d2522148a223c447003e00a401580770a46019c1e786ce888f111c247453f93021dac316448f80ee04ac291813f09ba0d2489a86730a1e12943f5862d018e497a223c12b003e00a403b8523098e123c9488c5d03d60f5e60f820b84d6444a03dc07b0a3604ac03b807b251a08842da92c90796019c24f839b03d6042c0be8f3d1899042e50b8a7f0f8e0f94105407b80f601dc96485f314e6131c11e87fb02560f2c81a806708621854142870705e6112c085865b07ae2be458190af162d0f5e32d868f146e432c51a410b8e221ad41d38ab680f71a0c2f78077259201ec1e580670a460f2c609407b80f601dc96483cb00ce1e243b892c90256112c94c8e991c5a0d0c2ea8249050901ee339807725920f5c2dc850e80ef01dc03d906d16f6111c720810b07921a0c83e816f1e9904e658e8b230ba22c5a085c0770a322dec03d80771c8204ac83e8b4b0cde4b941ee86950d0a1a0c968802b021600a4194912709fa04e429b81a2827304ac03d80771c8200ac5bd92d102323e0c09c907d0a7e2cd434d84f315de2bf46b38afa966b13cc59a4b898d6a1acc8e992830a8644545334b35968e2cd45a0854316b92dee223807720fa4f7a5a5d2d10056042c19486830b1219ea577c5d90bbe2d2a223c0770a322e249f3807700f63904194868325d201ec03b92d102ee01ec03b8e4100560ca45c492a50d963e0c09c92d11c460884836907d0d060a0c18c844692f3162427784f31d5613441ed844b15dd111e2c4860105e60ff408c802925ca112c22384c90c821c1c5bd93b7050e13bc15484d312f12dee1fe8b7b1ded2e2603b851b1711304e34a926a98172bf457f8b03155e44845194b89898e01ec03b8e4100560ca45c4813920fa4b447c1812b07fa093c0bb8c0b0e0d093e21d824e971301dc952807a966b2b248d58b5c952f313c6d584251b4d01ee03b851b00f5291605a8dae80f701dc28c807a90b70f448c9407b80f601dc522885b20fa4f7c63e92b68e9f285c3a787c6952732d459a8b4e948b01ec11e860710b60c348b4485b80f6181c09586c721251f1e54b928907120e2c508407b80ee146403d4655850a1954140461d8e22285c4b6877515250d362cc87c710b501ee03d851b00ed01ee30e834d048608cc03b8c73069a090c11980771b9a29140958c13069a09141fe861d0de229fc0f5824304660e6c03b86830dd6214c5c4844700f605f46264c73a7be37343754a458c3a1bc48d1407b89921924063807b1865187603b812b18260d341198245048607ac5228dd71b9a131c1fe812b14fe0e6c03b86831baa0d34122812b14fe304c121839b00ee19e41968c73028236845c48cb504d6320c30e8da2948b0d3403b8a451baf090c11993df1aca37362c490f69acb18147cf93cd0bed2916609812b069a08841228d6503d60ff42638dcd0b0602d45224dcd82560e6c03b86831b9a37561a4895d02ee31326e6c34d0256090c1cd80770cf20cb4639817d1b43090c119812b189a380c1008e0b17120a741ab84170c5935960f58a170bbe4cfc53bca770d352cd61f083e5166932d61f183e5165131ce9b4844b171131ae6eb9402869b01dc0b9834c9827145403b494996ca2d348178948970f15bc84941df83be3a42540c5cf1205172e6b28d6d054633020d0cd010bf901de0d0824900ee2e1c955823d03420924062812b00ee2e1c9558245046603cc93b807d0b96145c5404c11883a) (q (ReplayFast.packedGroup 6 0x2a0c0f3837b12b61e820fcc51126be1c9c20d80d504c905060338341068a0d7404880b506b604ac13f8141239e012c89482b305fa4f2c8a981f903d616242c591eb26ce4bfc2a9414180ce0d74048834504fe0d040ba835b02561a6c341824f0282068e27a936682830d340a08a830ae203e47dd86268283050406492e908350506429848f063a035416f8357083502460ba8067012209dc138814109960d2c0f281f31c96397a0a0c067012209c413b827906b605d41ae812b00fa045c2c18683099600141a586790ce60cac1968e5f183e18ac9ba81410092436c1e48f9f0801050603e85a903d60e6c2888135082a05048188249068e352a0a0c1eb0e3a0502048c5e3047a068c391834b0ce605d40488607231a17a406681e522a117a628883fc8bc705d4288809107fa1c8c0d185830bd6178c2f4924308051c8e04881a300ce1a0c1a28341027e04ec38f94168bd30cb419586771aca11143fd409182ea1a6c04845858ae233e205fc0f91f66485418e40918346019c1ae812b0d0610ec05f85e9012216141198243067e505a2c2c34b09c219cc24a90ea8123160c095868319f21c1c33c867306560cfc20b86c900ae02442c2827f091e397a2c2c419082e160c13187c319ba25dc60d44e1869613842c28f1689c3015c04f8db8817f019c0d1872306820d142c1812b0d061a5c33d84e1017e098440640bf84fe02fc93d472380ce0d04095835d0e9e10ee92d843a8557098413f41a382ea14440d14141910e0aac0a0436b804e4da2146c6050ae1068e0d1856d02e9068e3e3812b00ce0d741ad836b034605d4341828d0d37181c5c3428d8e5604d41cd828d071b1c8c1fe428d8f421a6c281828d11921c941c648c99842057c627428d91ee0a346d147c78256068c033835d06b60dac0ba868306821cac09a93670b0615aa392c725170241bc56f41a38bd2019c1ad812b26ce1f1c19481750d06160c39386972262416c33d804b09be068c1a6936c8f8f019c1ad832926ce04ac1ae836b0e561d3e341858319f11c962ee872486d705d4288836b07fa05d434187238ade3d3238ec8f70bc2177c4a445eb8d2e1c721b5c5eb0256019c1ae836b02ea0d6c34185e9026a1c8c33c832b065a0cfc095839b00ce0d6c09a87a1082e1a5c2c1874f04da49ec17287c70c4e2e1a3e3c0eb00ae1b223a7c7a1082e106434b858304fe337436480570e9e1f0c15b8b868e9f28a460d472387361e842c1895c8bd31a0c19485e9000917ae03383410d3a019c1a081190256160c1ae836b02ea0d6c341936719f21c8c1c2874f06f615c434b895d0bd6170a391c68300ce0d741ad812b06d6160c1a0936702ea15ae67c856b12ba3d340f387a089970d04341941486db160c93d434d8c0a4b9a146c8f907ca239a0f3d2770dd6132a0bac06706b60d74095828d03ce09dc05a8523069a05d429184d70d8e1a0c1a590cd0ce619dc19584f700923c3c86d86af018e16d42ff860726e905d60f5839b0d0601141a08175026213d46e2895d0f8e1c8a1a6c5230d8e0ca400290cd008a3c3c93b837b1fd213d419486831b8a0a6c2f6895d25ca47aa0f3c06706ba0a3405a812b0d8e0d6c34188e30a4604fc39983dd03ce0e6c0f58f4d098e111c1b641e780ce0d7414680b50d0604ac36388e306b6148c09f873306523d3400291f7098e3da49b28221048606448728ff5049e0f2434284fd1b961a7c10192770b6a0db40f386b1069a2e121b6ca970a062462146c06706ba0d6c146827704e2148c866836d069619e41958c83005a012427b436d8a464334022834118b90a36033835d02560d6c42d88c911c61ccc26e8697027e44d40f586c70d063d3434e86af098e4d9418f833f0c0e48840c187fb12d225044948a7f06da0a324a0c39b1232256c0db8203018e03d49ba80c0925317842ef8aa0923336ac6278cdb19ea057c46d47fb8ff6013c8a348e38256019c1ad81fe91930ca434e885b80ce0d741ad85228e4b0ea457445b990a61c9401585b88f431e8496d47c7a4e229fa30ecf5504ea18723d0c7a11892109c6cf47a1885a107c62547659192420c467468b95262bbc2ec89288c3b131432b45cda5b20c722e5d0e30059154e1cd81190e9e1c8c2de92da882b172c72e413591c61f1c09a874e8693285c1f287c6868f216c3b28d6084932a4c12485530bc21a2a124c3e30bbe429412442ab8bbe32bc2ee8b8d14ea25045b541a18b0624640d042498d422922122d14f08f104d608f811080ef214c39283d5082a24ea033c68300ce1b3403b410b89ce14e203bc34900ee042c968812d1c46090c6e283290f4204ac033824505564b248a285cd0a2e093c05a81350d460d1c12492771afd0d1e711824507fa0ca411986cb05064ae41a3434982160ca41c2837b053201dc968812d1c46090c6e292c90b9a1e840958067048a0aac8a286830a2e093c05a81350d460ff41a38d5712ba4c4a1a3c2ab02561a0c619831d01f233e2085c0670a2e01dc30e8347069204ac09f824504420e6c2e680b503d6042c6bf485b9ac234bc1528cbc8eeb23fc30b89068c3b01dc964801f0ce6019c3ba885b251a01dc2e692c9003e0cac30e485b868608f43fdc32d228e161490580a9018a069a30ec655227625fc12441358b9a04ac09a443b887641722e6c0770d0617341948e2325a2) (ReplayFast.packedGroup 6 0x1a8622087648d0b1a143504765866208c23a7c297019e152422080a12116440c37584e08d9f0c7c11086ce887b0a5c22093031fce0dfc3208af48137111430284df087a3c6c80881d90e9e11dc04d80d7092e24c23a7c6050c8624c47664741852e454a399c29b22051cb630984451e9a19ac33485370a7a187c0ec8625092e1cae76692a28e4f11141048f910cea0692392c2971fce3b4c7f28f928e470a5c987862b22a51c767b493468b6f0cbc2db471b88620a1c2fe46cf9fce38fc06746cb937243744b8469b8a4a380a342c5df1f79191e1c291d48bd715d42f54627a3f23e9a2f5c2250b29178e30090a88b97237447283e1119d16e646c876482731a6409c85df249914fe33e853e8b6f162c10f458580364a9a2a5c01d0a95154e3018552888316242204571800a16da2b5c0051eb50dde1bb8fa089230b74248456386e63e920d2cf9d1ec206922a9c0d51785151e0648e80881b06a420644e181d6447a0f0c607019e15240f0809d061e3e4c76986771b8a065480a413b852e4c5c19f813b0036007c81684e10cee455480a44e184123b4c22644dd8d0249fa187c2971f220dfc981849f061d132e3619166888f0f9c1f18b0288771b0c8104415a1b64a82207d0bb1e760f6e30a930a87ab15f430185fd25164c521d1c28105c238221c6c6751e1a13da1b5c01b027a451a1aed40f005a19e420b850e86b70c248404357853643921a6c0f1058d0d2e14b8646868f3adc7cb43419af635f42128c3a867f4c5c0278548865b1a5c831432b8cee15fc2c092bc859b07242a342b9a62a213414e80d51d610a36381920a849f18349a442498cea17da121cb4707ce2cba11ec5dd26b105be2e5816e84670bcc8b0422f895e2cb2114c7751205081e5498f7683d729bc5c241e785722cea0d1cdc509ae35ca0bac0b50b2905066f7864c82774c5c0258548826b236ca0040b3806a02ca096c02d08961d0208dcdc5232200b206ec5750b6501ee252893a80ef185c90c406786d63592002c80500ce38bc002406780ce0d74095807700f602fe53f8a170d42177c0f5407b80ce0d7403b80bf000a01ec539828702560ea45168aed270a2a1a05fc12b0752401405f407b80ce0d74095807701ba01ec08d83db27ee289a08dca7f200a02fc08d8387149648740f5411b94fe40146f28a1e817f3794517407b80ce0d7403d812b00ee0014378811b16f22a745338ad916de2dcc4c685750d1e1ad4983858f017d046e1d48a2d15da2a1c34791d5159e1adc2a0888081bb019c00280770256238c1ae807b14fe1bc430081eb0b72037408d85d3154e2b9473d8b8a82372e1456f8e7b15450376095807700ce0d740f5839b06b6216c09f873309ba3dfc26d912504ee426c54b92bf0e0102fe2d685948123137c43a402380462e2a03dd1a3000a1bc403bc0910256019c1ad8329000a0d74341860100ee407403d8ff7027e1ccc8fb823304863a0c1e78f47079606540c086850bee185434f8b8916462de490e8b3e815b338c60c40918256019c002807b06b6180438d81fe80f7001434186cd10b50016402800480ef0ca40cc8a2b1e49008e57290c714e1003e7fc86c6800b05d401181a900ce0d7404880b506b604ac19a800f00fa09e413b8271022e05c412781bd000a0d2c0f281f30736413c78780490e66435c3678d311b4635b46a78cc1054e081c1d1822e801f05d4341800f0a220e32007c1750d36008c3998175001e04ac033835d0122093c05a868300ee08cc121833f00f63a0c1cd86cf0f423eac0a0407b8b1215b467c4077849e02d4002839b0d9e1e840a0849509c1003e011806706ba02440958345027e04ec096800f00ee4e0438f83fd079e110c30286a31f3e24ec2da8ddb093209fc994848e801f07ac21d840f019e0a5c6e2860705ca003a03bc023025a04ec033834102ea1a0c03b86071b8a161203bc023027e019c1a0835d012202d40ba812b0d0601dc1cd86cf0f4205047d583d50ad501de096813b027e019c1a0834506b604ac3418dc519f202fc13f8ddb0d960dec9c3802b00f61bac0cc8c1a8047019c1ae8091016a05d41ad812b066a02b412781a300fa09e413b8271000a0e6c08b80dd07ba012403b84471e1e369c6988cc11ada353c2da82070236008c52240dd873604d46988cdb198235b46a78da3007e0a9c06e8207059a08a438a872d107d068e095806706ba0244056824f016a05d434181a303ce08f4303800506960e6c33b81f9143215c454b41f990a637e42fb41e78256019c1ae8091015a068c0ba835b03ce090c0fc81750bd21a0c14641f983f2079c19f83dd049e02d4341832b0492301c86280a50c0a3d3406280c90ac60d6449d92cf22550cae1cd8447152d09262888d5083f314447a441e787ba093c05a80050736111c03b856d152d01de28880770c0a0ff20d1c09100ce0d74095824f00ce0d74048817506b604ac2b680b50d06068c194870719f216246c1841a83470e6c0a081358a2204d20a0cc4f1b4610ac6d540ad80ce0d74048817506b604ac1a080ad008a3c3c06280c9049e068c05a81410a222ae42a94141883614449af40ad80ce0d041a2835d012205d41ad812b028209b46ed81e7009607e412780a5015a3bd42da86052812301c2fd41f98c0e4f220f3cddb016a1a0c78c80c1049e068c6ed834d03f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20961f8929b20191e860af8346897f3cbc504439782d23c4c29b4233875608cc0d94395850e4672193cf0b10490c6e3558097276105d674b8221074e3db41798287269d008e011899306362a9c0ba83110c1a0c9c3d08ed9072a2dcc76884bf1f250e560ba831b154e0c9c1ca839713261e8476c8ecd166e487458d47a1864e29c45c5868f215513761888507260a12647c980ed15e50fe63d08f92864f264c0ba9305064e264c0ba831b154e0a5c31290f2864f05d4283899282eb0c6c553899302ea0c9c7f3829726063e44220837f093e381457a432793260c6c553817505fe181c14b93031f22127c2da8e05250d0bfe0ba831b154e264c193828f05fe0dfc0db8f18864f05d418d8aa71326181c7f382970cee4f420bac31b154e264c1ca817516fa184414b8ae482eb0c6c55383951326181c14b8c3927a215cc2c68174825b067c096431b932629c418d8b69000a281419388ff171646b45b984dd24522d52193cb8b06362da453891ad03ee2dca18dc32716aa2e2c18d8a70864f30b45c5894d066a0c9c0f6939a864f29c419383f9132525362748a71064e264c4a68b8b07f30cec61e938480cf15f422284df07f2019a577c67f15dd0f6e2a1905907b61aca4c9c993000a28145388c41000a281412b8a70988b185480593849883460c5be4c3d850e30e611083091ea530b60028a0497231a1450b42ef85de376c9e84b1f8d221a3453c4aff9242048c52b4ae184424902554d07113a528f6299933c8e930f1422a870b0e9202324e7c4f525d5097e4fc85cf13e9085e12f821722a524f600e937a91ef07c406b407b80f614da0b7c02d1e8e05ba469c6c31aed1c969928cea86970d2c58f925b183a00144e782211fad04de2be8f41052e3fb410481372206422c9e387250e450d2e47b851b11a50cfe308857d10320a5c3b4834b031a0cfa47bca3d000a273c914851315fd20b627d8aa8900741dc58d4651844230722aac3611279154633e843a889b41bc41682a8880f1aec32743d58d1e0d42158c99d044a257a100c609033615441ec8407089a31fc60e80c901a6127c1ea8a2f0ca20ac402886c30401101e2a8819b0aaa101c35d80251006194430485ef20721dc628a81fe8c8b2e440374555983a15542a887710c120f6432291632535191660e906b0cfe190498a45558c1215f42d0857d0aaa19143048fe92071155630483d90afa31fc2fc8055211241aa2a8c19b0c121b04203864d1d76127c2f7877f0b423ac402a88f70aa214e411a84e683371824249857d18fe30742aa8eb107962b8436084c527ea4e943c08e7503364a6a611d06b0c9d2b862498f3c928319ec70e8113224515562be855512821b049d28fdc9283124c63f8eb1079614cc5a58c7f183a01542be86090cfe390c81090890c8634042fc4555892631fc2aa8eb08ff7018404284871d0d05066208c450a4e308a028c7fb0d8230b45708c21003e0154028804d204e49240f981e50d8218043668141092e3fba3fdd053041e00144a0829d018e034406a92cd0992009461093471872006c3fd87029283414c012820f000a30e44a090271842011c00f9053268e0a6462482210e0607346258c3d0c4243bc383928f160e2c8c8198b0c987b083c6108047000a1804143865120460bcc1399347044230f4154896f12be3a944be4c4b8c0237bc79e90731f9617dc24a90230cea19bc876850e9893414c6248ecd004a06443818c209893182c47180251841050630085f3028130b6107829d20d618946bb4c21841e00141284c1ba02a19dc1044c1983321abc33683809827135c1f983fb1e0930462be8e71052e3d04220910321160bc43a04343844a00144d4423ba3fe3ad411d83430a7d11fe23f84511d71303e0198fd08ea7039472c8753053e113c954428d857a0a32605d0f90b6a3f0c3164bc385220b125c9cb17088e2be257ecafd03792e2600d9340970f438c2264b7ba1f23c7a5a5c0c71f292cd60de81cd26b52cb624c862c96334e7c4384b13804e006c128448d9a7e12346a24b05893a155a57ec1cd113d2bc611784b115e12bbe3018dfc92db137c4b64ae58afa4f424b6c67f0afa25b2294c4d30a512ae62598b18954315f430f4a9f8a86156a54bc49b0f592a0e1e4929a94e709449a391b494df2c5c2a18b049497436c23b4a45a5b2387a098c13125c128be30084970c9925365aa8123129928ae4c381231211091612284c6945316240ca8dc5046202742a44a27921204744384a1f878e1c1250cc13d1e2213da4c0cfff21c925fe04d872c92f325f411289d292db11145894969967e0f9c5ae448f8b6a123a4adcc6b16ea4dbc58f49498c0a4044222807a9283014412849319c964152494d3b70bfa127c0aa4887852a221a48cc5f30ca123de07a8edc87df18141f7844308e523962c590548273401409c48e3813e3e8a46ec2951f8d236e0ca838080f701ec2fb48d9888600b241fc195276d201641f8675100923267df8443046d221e73f8f74910343842ca48758c0a10fc24c847288d711ac6fe485b90b63c3a187c30f15e5216e0798e44907f111493c4805888a187c616819924063df23fdd0d7034d00467b4936500211cce39990e88f8f4b3c0ad833106f91e8614b927c830b061480f474f9b4e16c46a746a1852e1d3c35087228eeb28843b2d18312dd) (ReplayFast.packedGroup 6 0x1e24307814d16f502ce00a8d430ada02c46178bd719a2057c6768cad01663cf48e48f1e816702c46178009194a00c406d80151a8612542498d3f1a8229c437b40b1802a350c0ae8bd71be616f4039c56d19d215b40398b7b098e1afc7a640738f1238f433884f6808315b40fe81ff122e46bc674400982ba002403e8c2e801300546a1807308ca3504237844f008206dc68281bb19a203fc0d48bd702be33b465681dd09fe4c6c7d68d451a7634e42448527059e0384004407380e601040dd8cd1002a350c5aa8bd71e4e30bc0198c6d1a7e13242638493093219246a08d491a8e34e42d58c7080e70054038c56d1a85010600a8d4302ba2d54020856d03f901067938c2f00b600546a18c771a7a05740df81cd03a607440e78d051a8a34ec676808102be33447dc86e91a72113c23280e1059e35041e284890dde1c2a00ac071008234fc2408015094e05745aa8bd700e6156410181fb011603ec9e980b1038605745aa807100e6080c0fd80fb016202ec36283a517ae005404580411a7e0a7c6ff82bd057634e417b80b2840700540ae807d039e33b4038801502ba30bc0af856f19a21ba47298fcd0a22051a07dc0730ab201c40208d3f09020054253815d16aa2f5c0f4808b185e4f4c07180fb038702ac8cd844f009e12dc69e883b0ead03ee5eb8b5502ba0054038807303d2022c61780e30d8a0e940208d3f0902018415e8dff1a4a0adc15d80fa81171e14795871880e701c40208d3f00c200540ae8b5503fa07fc0df81cd03a607441d28d051a8a34ec04080730e32395c14f93271a7101ce0208d3f16aa057403881fd039e33b40e68d050102074469d81bf1c5607fc897848100c200542538c2f27a6038c0af8cd10dd2394c7da844f060e34e474d82cf1a923a1c3168e8500e501c60208d3f0902018400a84a702ba2d540dd81b719a234140458c2f27a6057c0198ced039e01c410181dd038634f41e180330e0907760e284ff1a89070e1d28c2f01c602045eb81c326363eb469d8d39059e3b5a0e1c04f16aa3d142388d251d12202c15b80fb9a72396c69b4071802a022c61780e3036e34140208d3f090201845aa8bd70aca15bc6a286af038a01c469e804f1e8a11c440580a9016634e415b86db1cf234da038c015036e34140dd8cd1011630bc2b28d45038a15640af8ced039e00cc02084a727a603fc0408d3f0786038c24080711d8e364c80c86e1059211447e787591faa350425d849f0c323522045cf270029012e6a383a51a7e12040308d3901ca18dc0258d491b1e3cb439887610bca1a142f3404b9a7206dc6828081037618dc02583b51a76070c1678752809709f469c80e519a2341407f81a917ae0efc1468837089e35140e282ca808300540ae807d002a129c0ae8bd7185e01040458cd10dd206ec0258e530c2603ec42986970d5e15bc0ff858302564de207dce531e521ba2045c08b185d036667e8282808300540208cd10117057c023c50319d901061e4815d0376394c27a93810496051a00ac15d17ae005469e804719da022c06981dd185e057c668805309ea01041e493811c52106c27c857b0d9247fc4e74041994a022c0e68d0503a6351469f81dd094e4f4c0238ced01f635040e88d3b008208b402e80df00fe351c06c8d3b1a0a17cc63a8d3683bb005469e815d16aa4cc207dc45319ed03666a48d8f0c621242045c0151a7a01040238ced00ba329406f815d16aa2f5c5b98c2f02be33440458d3b01f607ec44f8811035215942b78d050d5e351408080d881f72d540ae80151a7a011c6768b73185e057c66884f501f607d43a440fb80820ef40238ced17ae2d540ae80151a7a2dcc617815f19a2022c69d81c700ba329406f81fd035206d43578d05020203ec6a280d9890603643698d410bda34da07dc0df00fe2d5427d8d3f09021b4c69b82df0f8a0eb46a48d4105ba3a2c82f408b85c60772023c503194a073c0ae810519a200e49678d05035601040ad822d0036037c2538b551a7e01840238d411fa63c3c9e94047839e05740828cd100724b3c68281ab02b603ec014801b004e011469d81c30da634dc16f9089011501161d886eb19f901060ae8b5524e5005600a803d8852351a00acca5002a01041798c2f00b6115c01e80df02ba08b41698d930db21b8436d85590dca1d646998767097206a414f862f1dd23b6c0df8d3b05aa4c441544041802a30bc69c8ca5166e115c373874d0eae1d9c69382a31a9234dc2f987451a8100566528485008e01146928cd11a8e164422b803d02ba2d54939822d0eaa1c5439c8041002a0fb23aac45701be057437387571a6612dc0d481ab0ab20da4682448582ba2d54787422d890a120c6a48e011a89005600a812104590b2e0408d471a7209f431b875309720b3c16587551a7634dc384820f056a3d7471b4b73809244ec13a92728e9300140a3429d8e923502045c07f053a17cc14f8d4901160b747454b699d0a33925aac0ef01ea0a0a059cc2f0166349259bc6db190d2c6e6a18d3f15eb108c6a34ae59a7a2a9e2168d4694e3109c6a34a0589fe33b2195c32b25b919be5df86ae872f028c86b92fd088a184c30f8ec90bf619d433b86690cde0a4497d83971fea045a4f1c3ad1f9605a24c9d00f03790c9e0cc8297064d253600289e291ff0e1c1d448878c0e0b1c7a9809d110d)) (q (ReplayFast.packedGroup 6 0x18dc3188d3923e23522008c013194a00442498465121900460088d4280db03446a18c2f01c6016c5aa80d91a76071c141822d1dd60b5469b4011802234f400481270dae01b4617817d0179049e0088d3d0e7a1bf46728d3f09f600546a240bd802601c603e8ca48027004469e800719a201c40be80131a7e02f46a1803901be115c6728481083a06a40d58e851a0a1d5c1cc8368817b05f4249856d1e3e010660b87888027004c06f81271a85004e0388b5502fa3d542818ced09f6351424d8011000e334400981a90356010468281291a8501c604380111a7a002461780db00e213ec6a280151c4a1b740a54071985e004469e800719a2002469f90c30c8a1b5c39e86fd1f0e02f424684ab1409004e01c800719a2004469e803f18da13ec2278d4500e20232008c01100263292052c01b066240540524129890603ea093c3d1093638a4429856d25f23c7a086cefb00dd02ce15382d10c66216201ccd4301be001c66880390012043461780b31a823d2c82f40b3802602ca086cf370167350c69e800919f630bc08680b31a7d04366998b690dcd02ce06f800719a200e400484fb0a063514676801501fa1bfc37286f91a6602340938d3d089e13a40248f6a80e31b9c7398015800e3344004850300e100465aa8469009e3b9c1e58009103640ec00885150a2600949dc81288027001c66880090026005427d85031a8a33b40e484ab1c4a1b7464480608027004c6a1849308c22432009c01300c33cdc617401381be02cc69f8481000e334401c83cb0012362c03786fb0e1a1b5c36c86e10e7a1b943ac840b0026043467684ff1a8a018468281c50356210c387808d0eda061c2748525089e0a7c1b3920907fa39b415c4061879634fc05980df0012001c668803900de1b843ac84810dae1cf42058013021a33b40ea84ff1a8a018403f8b550292127c06b81550592055c69d41499a7e1204004800719a200e406f806f0dae1cf420881459b1e351a086c0091b163894240800719a22d547a893b3040a341469d8d45075a28f47c682e3089e352477f8d388167129c79b93d2802b13ec42983cb000e33440048b551a8a043468280b3002a113c230846708d201246a18ca51e1e00e40d580df0a2a023420186e7252e39cc0ac8148821b0f2c24d8e2910a62d545eb81451c0608642928583128205346a1810d0992483c2f4414d800e33440048b550906140c67682cd096a03ec65281b71dcd051624d846108d2350c65280df0906011c07dc07f000e33440048b5501fa072473482c91db9005661784fb000e334401980091a0a02cc227846108d2350c07d8ca501be33b40d58015011902ce1898e0281631aec85b4071a63e33b2029c5270e1d00de0368ec308fd001e00380370a3214443a44037806e06ec6524037816201c469e80530352001c0da8d05016600da07dc50327a502ce00481c10166159c6a28f510dfe1c249bb85250a4e37c46a040b3820207040048f3f1a8630bc01880db0dc6417c0468d41089e0f2c40d40b180e234f45aa80b280e3001c0d4800916aa32c46178cfb00e100de0b28cec802b3f247a8400780122d540038d3d196230bc0b980151a8601b436b873d0dfa339469f850319da3d4468281b505f500560a2801502e6001c69e8b55196230bc01b8bd7029a34fc07d86d70e7a3e1c98e847d091a350426480b108c503ee00480fa829b12543c484cc828b2d54658814482971c846a34145985e001c5724135a1422742003c173002a2d54059800725660f3c1fe814b00122f5c98092eb0a461a5411d832b098e04a609a8d42816705dc5b94007825234fc0048c2f000e350c2368461194a350453880b2800f00240948d3f1b16389407184250902052c029801502e6001c0a2874703761b846448ca4800f113c0a581291a7e014c00a800916aa4c742058d410782001c81d846721b64e040378ca50b021b640a686e51a0a02347a881a91c2233b20a9d1370dfd052e00a8b891c262d545eb851b0d2a3b548ff859b050104a6029801517ae3d24094814b0212054c2bd905a82a70f24a06414b800a052a094c01500a63d241e483ff0c1e2d545eb81530252166c8ff8e2901a62a5a094cb5502523b541404153802a014c7a483c9005a2a0c38f414d820e06d46f5812b0b4905267a88cec817702ec9d088f8817717445404015802a350c0a4844f0a26145405d41498a2a00546a184f51a7a0524274800916aa233476a8c2f006e01b436b86d90dfa1c4c40483e91a7e004c27d88d70a0635142a2815319d905265aa842b196230ba05dc4f51a7a04640048b5508ae329403e86df185e04fc21588771092235200ac00916aa005405d81491ede4a746a28ffd0b7a430c28a88ca829300545aa92d6817700545aa8053244e2d2c26384c91cea126416d4015802a113c27480090b7a13d46178d3d006e145405d8d3f2186202439d86e101f732240378ca501c23ee469c40bb892a1f5478f401582e60052059c3c7090e4444644401589ea0052058cd530d863ce200acd570d562f5c00a8d151e3d005624983551c5500265aa815d002a350c2b6800903fa07fc5eb92272392245a004c1a9002a350c2b680b102ba2f5c05981b51a0a02ec69e8d15001232940588c2f0062036c00a8d4316aa38342668d4509260a7205dc0050ada13d439481491c26) (ReplayFast.packedGroup 6 0x27ea0bbc1772676059a0bbc06702ee3ccc4fa417793aa019c3038177139606ae8d483e30ae6103a0cdc3090da2090499641778b1a18bc0b3825f184e27da0b9c15f19fd059e0b389f7134627f44de806702e60a1c14b817682e746149cb416782ce05cc4fa85d3139505ce799806682cf16a40b389ad13f5059e4fe89bd02ce05cc4fc4167937a27f44d18067230a1cba033c067137a059c0d54173a242268a033c06713f60d8403390bf13f5059e0b981670afa019c4fd86010d7607040cd8c3127cd066e63f857d0c02195c6848461099249dc0cd41c1934605cc4de81670afa27f430091850bed05ce033855113f5059e0b389f7139627d42e9857500ce27ec2c983e50a26004a0b3c06713f6059c0b981af8d261aec99c860122fd05ce0b989bd035727f44ab89f924ca268a0b3c1730c2a059c4de41898c06160c06f86930cfa4c542e28435065a1f0a0b9c067184e27ea033c17313ee1a240338ea313e9019e0338c7e82e705cc34289f4830f40144fe417382e647d485289a282e71e0c033c3dd12ae180c2be8187121e019c4ea8c1d044205ba033c18707ba27f41fa817300ce27aa0c3c9fd0d3200940b9c17313f105de9c2815682e71a1c72689ca82df0ab438d917a82cf27f488a89a28083010419f41598ada2dea0abc15702b22a740028de1135d056628d8159002622a400289af245228520abc221183a055a0acc513153a379450a4157953605645448a9b0a26055a0b2c3910c7505663428a9c82af004c1f2851b1152001488589ae82a72ff42108bf8829b21c44ac8121130d052e49f868510c905264f889432146297a039c07312c9051608e8944825b1b0c7f44129800a00fa093d037007f221428988850a2e00fa08fce63035d04366f98f550b4d03f62d3859f0afe4a6a07dc4d9079903a600289d081bf4b4c2d040d995fe26a204ac8e126d6219a045c60118464c52038c07109be133a038c72700e21b0440286a90116025414d80d9009e139c97d819f06f213f40b740d98c161114045920308ee0a6476640cb9b1e3b1204ac0710c1611140458f5f24060a6c3218095092d02f633f909480e301c404540a98d5e19b41bd408b8c1611143a885c70bf604b40ce8625092e3b347cd4073868629b2038c4450c161abc305866b1e0214dc0388477097a130c77587c50c9d01c633585371e0201c425e84c31dd61f14305864e80e319ac93c87270c163b3c737406f800a269a036ce4b261d0186715890c80a724fc956404b862e3b82023c11f023a267a021d30d0abd01062be8209047209349e7844b005900fe43f887b008200fc43c4041910a469c441887f1c3621da01fc87707c23bcc8af91c7223a134421885410a6e21f201ecfbf088623241a288dd101900e605189931f8d00de015801f04a1008604e82c2802b1a4c90d90d48027004c00a8a4f218e2d22009cb4700261a145a2401380263ccc4c24015a21a2b02009c00513c2293c8c18257168900463448b1e8013031c17293bc800f00dc61780111a7a2a9c0108d45000e334401b8c2f0066004c004861b0029008627d8012802300dc6178013002235040038cd116aa2f5c01c8d43092a0084676803d194a036c27d8d450912072400a80fb0dfe34143848052807b11b402780bc8043004c6fd8495000e334401b8c2f006600446a0808500122d540e785090c9635141648489007a34ec0e5836d004234e40708e54807b004c24a803701b100e60098047001200dc6178d47085e001c668803301c601bc36b86fd0db6129c0098b5509563d440e48d051a8a12840368edc806f00dc6a18011001205f479b807d1a7a32cc23a803d118d00de00980070ada05f479b80411bed004e0038bd7007e004c01b81671be601ca01bcd3f185e29c40038cd1006600446a08d3f00124eea009cd3f002235040038cd10012350c58d931d0e8e1b840098c2f00664d0a009cb1b006e004c0f781a9007201c2009c037035200e46528d43007e004c0718e8f185d004e0088d411a7e4c743a386e1006e06a401c8ca5036e350c01f800719a200245aa92af185e1b546428013089e02a4184804a802700fc0088d411a7e4c7401b81a90072329474287570e7e1d2c0db8d051a86073c24392bb097235140098d46806f00fc69f80111a82001c66880090086350c01b8e19185e4f4c01980e3021900de0218d43007e073c69f80111a822d545eb8559006e059c0458ca501be114c57a8e06806f010c6a180111a8234fc2438c2f27a600da021c56d007e073c5aa816b03f900de0088d41000e3344004803301c600dc0378d3d0dc21d6425b844f08a603a4652403f807e00446a08d3f078e121c0a980111a8234fc676803f00860f1c2438413000e334407e800916aa08149d98d451a763e340a24043802235041e38487227900fe0038cd119da00446a08d3f090e00240308d43024e34f422a8ca5008630bc861803f1f0e1d0c3a38e250dc2032c255404380863852093cced00c2350c2278bd71e6e15b468a84c680c3113c0088d4116aa114c2288ca51a7a013c0748e8900b206a4682812701c60182093c1c1000e334407e8d3f0022350409386ff1ce61c243fd81890592149c6a281d31faa12946a482d105ae34e41598d36824f07040038cd1001212aa05ec495017a1ddc7b740bd88de0be481e401396aa))) (q (q (ReplayFast.packedGroup 6 0x26c0de80a30d0233cc1dd860709ae13dc50c81a3056a17f41ad8c06827f371416b82ca815b04bc26b809b14321454056813f19de0b2c2c48209052e405478583d106fe3af46aa413f815a1444097851309ae026c50c868119e6371414b8ed30d8e0dfc0f88f92815b02b409f839a815b02b409fccef013607c427a851109ae28640b8813f025e144c34086071b8a0604263859f00d2057c0ec87070a06140427d885721be0af4016415f8a2213d40f88cef0c0e060434081710772057a0ecc4d70d021a5c6ad8333042242320c0c0a3048a44b20afc51111bd02b627a85110a2a05c42898681045a33cc363802500d202fc6bc8c3b085a35fa04dc1b50136132c26b84f703020f3c1e483f309b6007c04d812b0a221454967868102be02b40c0801f013607c40db8309057e376c8a640ad89ae13dc0c083cf07920fcc26d801f013604ac28985110a2a4b3c0ec93c50159076628a92cf0d02057e34b925d03b2356c8a181991d32464a056c4c7016a08640569271098e256c6338cff02be2384478923d120508660bb834b24b62c8c401895b05ce0bfa0c0c4d709ee0b040c08f33080106060c082188583026c184809b09ae3ffc70b80a30c260b54016811321922a941dd82910d3a30ca0c0c09b09ae1a040ca82c10c263ffc05181811f5a0b52160c81905b9039e28985110f820094363409b8a26145411684d709ee1444340860719e61b1c012809b05ba007c1e583c9079e0b6c10482c100d2444c15d8f5501ce2cd216ec4d709ee10041648219236e152204dc5130a221a0467986c7004a181c28a822d0136028c57e8b3525de07343808af30742413c23b80bf00d21a74429834085af0f2c10442d59d7e0b1a169c02b057b181c2c5829505790b365368b6f16ce2e148d68aa2859700b4845939085932a3427b42c18c86131a15ec5f91c7617f210cc6071fd202741b591b9063608644bb42bb80fa0d34787409b81361b1a15ccbbb0d5d0abe5138958855b45c4033429d9f260df2146c0c71d81013e1fe8403009e10ca023c863008e2474090890a84bf173c2e9834a849f00140fe424d89b240b4603853c817702ec47e885111e9092e35d860d1b8d08f600289b683af06542208dc50c0a440c0eb85f88117092c455808b033608f40d788ae847b066c2898129047a2292045c08b114622b412688af0c16410c0cd408b915a0934457819b049e1854094808b1aea22aa045c6bb0115093e45988ad0d1a406c0cd85130252113c456824d115e093c6ba88ab0c1215f481c424f8336144c452812923423f04453424d849a055c4598ab90251093628b819a8357181c0d5424b800a00fc12b8888845b00141b2419b911208b44558005033508ce045884d0d860e6c100422d916208b499988b0845b177c094c88d000a04a40bb819b983a08840934129846604a434288d48253066c45a81290aaa0d2a0cdc005007e08b40cd88d5074a235c094834b0442001401f822510de49b439781110c2a4804446419b84961a642c6812906961744446806911a2142c002886f230600fa094c1290336235412681770bb6092a126cc1d044208b2125c39d11ad066e446824b06c2309c468824d10de181c0cd83090e4a05da126c24b184e2344095803f247e095c0bb424b916a223446b824b22422342125c8b5000a00fc44688d704ae05dc8c1886f1d4a0bcc1259177019d092e2d488b5000a00fc44688d707163a9419088a1206e4a14a0883d484770e9c74b82f304424cdc16042398a861ae2119c005007e21bc112822da06e223210fc221049d06be31081ae8433181c5e14205804e1612101c0270a9507f687e8a08801718a400541fb8d2e0d720eec5c10ae1068e2be81a283ab1b0430e41c5850e37620c3c221046505be0bb8187069606240b78a0f273a30720b7c91b0c1230742be8c7f044209041ee895f02de28c403891d9146a42445194189a0a600920c3c177038a061c0c48a3107e2209479980270036257c99d8a2105ea4ac41d3418982ee07142898177038a113c60e857d18fe0884123833707fe0c7c29f4187838a062460e891b030e28c4317822104823b7c746833d12be28cc08e82af011214744468637098e0d8c65c41c5831228fc60e8235048e18bc95a82210cfe15f419b831f281d06265208189073a28fa0c4d10d1e66257c51082f5148248641d386170e22062451d858704c208d4197821e8313257c90c86150c2e062451d41879236061c519902523c64a4a0c3c1231d1a36cc11083dd270505de0bb8afb030e2ac409589cd14720c8419c9229162207b4467417782ee2ac40c3c187147105de2658176838713747f341c18b3a0a5c33692e30e81061e8638b1682ef28e40c381c3038a05dc55881c3038224cc0c385410256273458b87c90f022a2c0c1838f1d3d07165378511161507060bb8ab1025607044e641c382ee2ac409589cd15f6496c58a851b2452233a0c3c18702ee2ac409589cd1266070692d8b15214636fa0c3c187161605dc0fa8ab0830f15640bb8ab124b62c5435f867d06963d34578855a82ef061c585925b162a2c5c51c8177000a070449990ff0a823fec53741c1939a06a485085131621061e92d8517162905de5458e7b162d022e0458c1c82cf15f4104912318224f3a033c18702ce05dc4fc855500cd05de0bb8187830e) (ReplayFast.packedGroup 6 0x1f6a05bc00d0ff202dc3fb92c50fea001422d90431fc61ff205bc7f9010202142968800801b0034057808500fe020c1cd82e5016e1ea43f887d10716358c65f90530fda0bd46b582df1f09003604080b9001a1f8475087d2801b001405c800d0a82063c3de82190f75063e00685410172201c87f87d0816f02dc040808306dd02de0c780b8801b00340db80b7017201fc041818f073632a20c7c18f07160e3c3f0418f8fa60e243e840b98fe2020404182d706dd02de0068695015e17d433e851b039a4bbc1f58f08801b063c2f9818f015e020403f85ed0bea003464e8d23016e34748c08f8f1a1e18d415e40b78bea410405b86bb274a4522006c18f0bda02bc3e1808100fe064c00692d505be03e400e831d035e06e415b80b788ca40f2006c00d080e4102006c00d017202dc040807f191a328464f8c911ef616b46ac4193831e17d42f680af010201fc0c98c9b1a42460415e8f8f05da34320c9c18f0bea17b4057819705ba064c32682bc832f1aec16e82bd032712c40c9902910021fd42a1861f0fed064e3d587b90c3e150c3d7418f831e19f400281d8831f020404186a51a0d02be0cb82b3031e326403f8085010632ac11b80af197e443c5d240af810a063c03f82b3015e332c0c98237058a331c35882be815f065c0c982370566063c64c8c79058a021403f8f4f197e1a54057850f09c64bb2057c08500fe326463c8c8b010632ac05793d7124902be05780b9010a01fc2d485bf04ba329a0cbc193046e0acc0c78c99058a034c0d381971e663efc2898b88832f01fc04280831956035464c80d3034e0454827867d227e32fc0cb85f120e9065e042807f198e332c35888471046487440a418f858a08dc0c9818f01aa034c24f839f05b610fc164418f858a08dc0c982b3032e31ec1738fc7219245440c782e285cf0b2463d42e3888608c20cbc695046e064c2f9867d032e400c16d904f07d6379a16dc2c5046e0acc040807f193a328464986b105af20043f883870fbd065e16282370be60acc040807f1d920b5c35192f1039a327465081bd19261ac4406819685af0b1411b81930cfa380c7588b87059208dc159808100fe325c64a808100fe144c0ed8c9306921c42162c1d3032608dc1598b050d2a19f464c904f0a6219ec2ab807f010a12942508583199633140dc85ab199108de1598237052e3b4c5148c7a846f2bcc14b8c7b032245420c9c3270325065e3f888070f9d064e0cb82b3046e064c309808500fe020c222839708ee445c6554237888a32620cbd3d70566020403f808305ca0b140cb8c8f25e2324c11b8fe305f108de42f83890fd9065e11b8196858b020404182db108d08de29982b30cfa33cc042807f0d4a32da0cbc607032e144c1598fc108960b144bb82910a3608da162cfc1089619f4679819704620c6a11bc2c505862bf475a8345046d0b4e7ed8828857f0b4c42342b3a7ae028c040808305660afc16b82e305a60b6c3fc42d785ae211a171c1b7012e027480a8607052e19dc198892906fd0afe04080851082217c296882e856706dc05182e305ce0acc3fe881f10be0d2c25682bf07161f6a15fc2e7012e027404080850106346c6858d1305d20afc409849d23e50ace051808101060c9c17282f705f6342c68982b505660ba4979888685f7020404184b1104640ac3f242f781460bdc25882f990460e243f242f7810202140418d1b1a160acc2f98d0d1a420bb63198d1e85cf410478d42e58102020c3f08ea7000a1efa171c32705bb211c3fc808101060b6e815815685af3f8c41142d58102020c81542bd8102020c15e42d38102020c16987f7106a40ac3f442d381020214041852d0a5e0dc43f842c998f2380c33e86951aaa143c5c380d307d50b0604b809d01460c9c0c88195052e033c03682d31b8a291215fc08101063f8c15ec7fd10be40ac3f642b7991a32842d68c9e84331a3c94a40eb81d6145c0ea833508b608646fe80ea84331ab4340882704321e9407586c5010201fc7f890930f990a76769827d8c0e0fe210cc1f501d5068e40381d481d7068c0758219049b20c480488608433001435f867d03b3116c35741a381d60606422882b01db144c803801281d7443400281810f4a21140d192c51042116c0758fe310b903ae0cc8081010a01fc04186c3200245f43368bc717922e9c24e829d0be603ac076877a834700140d187cc830306040eac0050f990606040807f03aa1edc7f888270362060492241d5a1ce209c422808500fe33bc42e8fe11042020404187271d4e1fba0d1c8070fdd06061ee808500fe020c823884f22f60fd4410415f82ba057c2f18601062e1b0ca0988d305da075426286251e1e501c13e415f82ba42fc2f183170d86504c1768df30b7a33a20adc6810a4504fe04d85110ee104d651f8ab521fe2c8a073c135147d02b628a822c8137135c28a809b015a144427b81bd014604fc34b815b226a4a6428780e707920b220adc15f06b6026c05681e3027e1a5c0de80a30a2a135c27b851105924d9412683d302b6497474c843482bf04ac09f8697013602b40de80970146135c27b8a190a2a1a0466783bb25ea3fa48a182b706fd04fe04d80ad037a028c28a84d7143213dc79b85110a26181c0d181f902be08b407391ef26ca489c09f93e282bf181c3408cf30a2a3eb41dd9321015a)) (q (ReplayFast.packedGroup 6 0x276554906e812b005c2c680051bca05ba00bc017156a2c8c8638a3e80d3405c1fa8247046a471494d4017802e24d409589d100d22c04091812b01cd01a600b89350256274451f8039a142047428a804a802f01a40bb8039151e005c1a5812b13a228fc8ee829703c2181c93e8221012a33ac0114069825602744e840398256274401c8069013b095c51f406980d225ea01cc12b13a20c8c00b81f506120ce474b8119044200e47d38f5315ee256c043809d052a307422f83dd0032081a074c27d0b063b4a020d0f123a9005e0748041147e2c8c3478017160e0c840b38e9d1601010609a812502ee01042ba850b0045059e0b386c30dda04d20b3ca3f16462ad41c5868f002e2c1c59081350382010209aca3f024a05dc4bd800522b5049651f8125002e2c1c97b8b0d16461a3c2a191570d65049697b8b0d002e2c1c5918543026903fe8ca91c1067e059c63f4069a71e05da020ca8f002e2c1c51f806925ee2c348d68b22802f03a4020897b0a4a0cd40c781a9032e05dc11282c506ce01c40cc92690ed60afc128801709b2286426590e4802f05dc4078b01040e0ff42cb86631a0615e42bb80ff024a062c3868016858b01044bd819702ee08948b74197804a063e1628934808303a4020818f004a01a20c7c041126a2a3c19190a716462c0473d8cef156901064bf860d052e010455a86c3062230648b6404192fe01040bb83a5064e24d40cb818f16010b1651f90a31ee6012c28a8b0084a31c0c12842bf865e3c8215ec8e304a105160a28066856f2a8c11289b282e705cc63342a58af6330c7b5859e809f469402741a7834e1fca151c67f0af61a4c776425da2c610520b7c16f13390936308857d052e40e414541a78cb61d3a072c0e50906069a114c24d158e2abc1148ac90bc20972114caaf049a2b1c28b8228849b0a8c564824d158a2b2c346869e854709345628acb0d1a0a8c15293ab0e5d0a960028a23054a08844dc8971044a32ec56142a3849a2b2c15180130a82150c55f851b0d2a36a2159c6bb0c1a0c341258ecb253d0a9681b89b885470a941518ac8854b19f42ce92f7054a145c56442a5800a2b0c1268ac50ba21b2a151d2f715862abc2ef825d873a2b2a126c0050c024b1c63e8583035e2b24126829b0d0a2b0c33f91b301be0cb2126ca7d13722b243428ac3273a483a11bc517002508a670d80128433001457089e6801b00347b841d9801a12420eac00d1ca9070e006932a802f003400b41b9801a1d8a0d3c00d0de9068e4e489d88337185c0c2d395004506065428aea82cb42dc3558d6e82c32d047b98a5e80872c24021922502c9010e021922516d9010e476800d0d2a00144f9883321b2145c5688b610a262d0c090816107560ea4021855f0aba072416784a9086d059628d8b6c825f04bc15282a717b504be5e582a31799043e0878e66824f140c6c440bb810e3bba025c04b037223e2025c907000a00fc02586070b1a2c640974095852e160c036829d2501012e44d800d0096240c2c681a3000a00fc3c380950b06008c05d8229220e3c8c53085eb02c9025604a808b188a4e6204ac0050b1a068c461812704424cd458c404b800a00fc04a88710096060204ac1a70346230c002803f012a19dc74b81c3033502560d188c3034e1b0c002803f0a0e4e949828e9703360a5c26e90f28097012c478818511c204a4256857d030a2384721877f004a0f7404a845e834f088460e82210c02068c46186c3000a23e458c8c81010e069c7f488e6834f068c461818511c242142834185809623c40d188c30d8600140d3822103722c64188872d019e03343ea88eb120e022c433818511cd06e632881a79136049e00281268097068c461804b25ee23e40d188c311c2178c0118d750251068e48390c7113506060c088f8832f429c3678e8c8327046401c418f89b24fec9284181844a04be81b889a81db160c0c640eb93b6244c0448958816f041c4e7400d816e003480287de816f379400640af825e422c790802c810b181421f88750bed020e33c831f0672046426d848b2115020602086f280ff095c0b7400d9fbe00343c8800d000a1e3c03f878d206e08841128c1d0f3d01fe040808300fe0602041d361015d020603f800d010202147ef87a70a5a1e6a03fcfdf00fe00343d3407f9fbe02dc006808500fe020c393879901d63f843d140eb801a1c9c3cc80410f3e142c0dc8d750f2d02de30380af0cfa03ac05b904b0ff102de30380af001a02dc3938041209a205c41c879d0102021403f845d03620f741f38119205a004a05bc607015e003416a879302ae1af484987bd010201fc7f8851d0fcd020e00680eb0102020c3c9902b0f2902be0068fdf0f49003600680b70f6e02bc07587ff00fe020c7f9885d25ee213c82381d4816f03b40758327001a02dc41840ed801a1fbc00681a2816f02bc0068081010a3f6c2888826815f00343ee800d03aa003442280af0f6e003440387ef01d60c9c12640af801a40dc8c18221183a213a006c0eb0a2e003405b819301da02bc05b800d000a064c0408085031e116c35d8fe920120b4a0c9c7d7218e20d20c7c07f010640243dc8ff310bd02e60908012801b001400680af258a02dc22d90430172211c3d8884124ca1f6205cc45b208602e43d58fe30f6902e622d904300fe020c7f9885f218e) (q (ReplayFast.packedGroup 6 0x1d40a9814f0c6618dc60185bf00ea03c45fd414f82a601d433f868100be0144213842f17f62fdc7a485bf07fa4ffc02a8c03089e2ecc0a78bd282a701d433f8681173e18dc02f805108462e6c5ce83fd27fe3d242df844f171e01545d18b95029f0b44047414b8cd21ab41778b30825f00240978bad17520a845d541298cfa1a042b6814b02d6148a03ac075001219f434081290509052e07b8f390ada133424a878a81c3002407080db175904e6004827e826b3aa4551412982fe04a2054c17f029d01d603a867d0d0202a41af81298ada148a054c17f02b101d609480090cfe1ab43418b9917ce015409a820d17de4d1c9d38be9084e01d42d58bf1015240fc2f982c281532e640048bdd01c219a43568beb0bfa0ad45d780310ded01d65f38055274e2fa4213800917ba038433f86a90d021ab434180a9080a0f2c5f58c0f26e20ae43a391390dc2057403a40a980122f740708be708c202a484b8bea826b0024141412997322fbc092c42d00bd039600486a913bd02a65f3846d175d02560358153012a30245ce4095883e109c5cd4079976a2ec42138b8e80a310b42148b9e806f017c33f86810d5a30045d0841d17f20ff45c4871f0092292a004c009006e025418a807900a209b40728ee5015204940f48e76824b01441368bef00f22e645f480f1884e017a054c0a900bd039633386ad2319014601b86690cce01440048f0300be01e404a800901ca0d7c28c89170151039633e86810a4607a400440798012025401b86690cce19f413782790b922fbc20c8f0300f202740fa815a80f3017c33f86810a3201e448b8f4917da10a45f3409d8cfe1aa433e86810d5a1a0c0a3809c812b0c5c004c0370cce002404a826d25f1025601b80090cfe199c354868117de31f497c921f00be09bc5cc842d17ce11841fe4009812a00dc2ea80091c1102a65f78bed085e2e62004c6690cce002204ac09503a20bf41d04095812a05fc7ab4095806e2f9433f866d012a3f9c5c840958cfa2f94336872314fd002606a800880a310642e44037806e19a4356809517de039413c8ba1006a4b640288e05165a128c24f8c0117fa287c5ff40518cd200dc35680a9012a4b649e88bef04da2f6433e8023180a17dc028867d0152008c01b86690d5a381460285b117fa214c49d40bf8856017a054d271012b00dc33f867d0169014624d8bfd0b62376c5ec403780a200dc07886690d521ab41828497145e39d42fb4051806e09e404a8050813b052c15c409597de19fc09c4051813a00dc13c827501a619f4011830d0cfe19f45e7800717de16bc5f480730a062f041a78cfd17c900de04e867d017e0c5c1868051045a00da028c681063219f4186867f0d521ab43418ef9045a125c1408b131d6a0ae40a5805103a202a404a40e597aa09cc5f740bf862e02fc04e830d02fe00de02f867f0d021a0c1408bef173200dc21684271f5646946c040bf8cfa039401180111df21854092805f0ba602fa092c67f0cfa2b7c53691011709039677c867f00be04e405fd3c1174230046fc842b17f10276137826d00be2e645f7842d085e109c5f38bed1bf62fa204ac0bf17c901fe14892d91e31017e02f8517002d01de1c4823a80bf005c02f8c27002e146c03b807f1256288409490a3047901fe03b805f002e1a4c04e8005136e01fc114809502ee43546b7857b04423a5c6098a7a812b01dc03f8229000a26dc510809b0ec901fe03b8005136e288400b92290a3604a203bc005002e01fc1a591e502ee01dc4e98a410642025419b8221056625e204ad1a7002d01fe03b89d314820c8419b807713a601fc49b80e5012a05dc520906512f1039603b89d3161e01fc49b809502ee18bc5208321002e2be426384b1066e25e404d8b93024a0ff46c283630251025603b8a410642017c04e93ec80ff29041908017214e4284581811d0a4204a203bd0c7012a04a403f8a33247201da03fc12900fe026c48d8005013a267408e80dd830e0cf203fc07f069630dc4af40958a36005a03bc0051339017e02f8a3b012a2acc8638b1c80bf017c520805f000a274c1908095156e1a4406e817700ee03941a590d3217242841ee84eb09a2046427b8b0281cb00144e9809d206e0884936917315210376799807680bf017c04a807f069600144db91211339017e03f813504be0d2c30b868d00ee0a7c6758a610d6a1acc11181cb01ba18ec02f82d9031603948638e6104a904d603b8f3302ed01fe00b86bb013a3d9400b4077802e04d403b91e5069601fc346861722021634002816e80ff01dc2c6800500fe274a03bc17700ee063c0b38135218e257a0b3c17700ee04d411281670756005c35d9037013a0bcc32b84a7032e157c51b41978cfa407203bc135000a274c4aa81970696097c03b4197800a274c1d2809d002e1aec554899d1ca218548d8864e826b025409a418b8c2e1a3435a86390d66072c06e863b05b2070a0b3c25f0bd504d64b7816702ee001409a89b682cf08f42c6807e81cf173c03b409d831600140738167136e181c04e895482cf059c301817682cf181c0b3818fa49625f20b3c167031718041a5416781ce0cd43038167218e257c158906f1bb20cdc1c283950e21059e30380e70ee904d68c18a20824b2c0c223910a81cf005c1b086ab217a005a04ad10d002f02540bb8685002d) (ReplayFast.packedGroup 6 0x692021c0010afa180c07d903918fa154c145853d0d2e3c2201ec603209a15f430180df2386139c8f2803d129201ec2899038807b15f430180df23863ccc8f28c7f183a1a4c1518513001e0fc4845896c801f017c15284c71ed6082a004c00900aa00f445c800f0086144c1148005137604843d98c7e8087003c28d805500122b34021805f00aa002411483e51172001488589ba80ab003c34a90d9001d0026002808f0012268201bc6130d423b4c7f6807f0c59002601e8055001200dc9178225206e2934021c513001d00de02190c70012003c61b80368273175c02f40098272002404d8043218e293491c80548273010c8638962825f0e240ba40558086431c448403d8a36003e0219005007a017c09c805516ce2dac2ee800f165606ac0974139801e2cac02a8b6707c60884097860d061a0b1c043845f094e12b432b86c116bd04be00289f1001e2cac02a8b67131604a6112811f866e198403a859681830894822407587c6017a007c0751532297c00788ff159d003e000800f08762daa03ac00f16d600240128b6724c6047a007c00f16ce0156328803da33e0302007c00f0073177402f400f8086002400780750c262ce48968221094e18e407282912092046401e888113e1003e0078a9900aa00e44c54055801e2a64004822b000a03844f8400f80120154094800f0146262c1ee911b018300144f8400f825204bc05a80090c5e04e486780c10532035c0f1800e8183010c05a86ab0a92262c072863b05e6030209cc0b50c5e00240f881f30d8d04be02184a71be218e448a86150006008a094c0091672047e4c58a5f000a460c4f840e58c2a066a02ac0b50d56002402180e5003a006c471809f0e06015425380c3032211e431c8e750c2a185c14c818481cb02d435580090b1a010c0728c2108821ccc8458385070206549db86150d6a1a3c52f40e5816a1aac00480a3052e2bcc22082f3211618ec80a8615107d03860c98ea8816b00047a640a9895e017a04ac3e500bd00de52d91e514b900260028009006e038402140378012010c05a8037012a02a4448851324722932054c037012a00148508513081900de0218009016a0254004803702460ea42909158806f002485081ad03060ea47548339070a00da004c095001202a40728521117103960048a25125a001485189ba815302a428d80948153002400289bb245608a204ac00901522b3c0048094815302a400491d30751038686389a0816b431c48f40a9a00a010a04ec37b06fe0c7c0c1811f066d02566f28a24811f431c021406b800237a201cc005271e27c2004d10d001201ac52f8943000a00e44f84075800a27c47ec898a80d70024886800500d627c2018c651067500260218031221a01d40048b6b0d0a2d92035c1611285002603a806b0d0a10e42f1800916c501ae03a806b221a2d9c0478005221a05248c5804a811f44348e8407580d6465412b8a5c80d7001488689ef13e21a148ca89ec806f0c7c1be8a12806b162c013829b065e0afc0c6915480633abc02f40098bb2017a000c00100121aa4356864f006a0004018806b0cfe19f40b6807d0a06465c05a8bfd17de09dc0948036806b00d4000803100121aa435680750c9e023c000919700121ab4354864f006219fc33e805f016a30045fe841d1e6e2fe2047c0f31c1d01d627d80358002002435686a90c9e04a400080310cd2199c33e86810f1600d42e2841902fa148c13182711ff2027201ac07500be000400486a90d5a194c33f867d0d0202d44298c0517c630045fc84730c6a1cd2000c05f011e00d4018806b001219fc334867d0d021ab434180ef02f609dc0b88f0f00fa01241638001029a24fc09786d505d617cc0e687ad08f2125c7259073152602d401b8bf480031ab400482c70cfe1aa433e866f176e2ee45de80010b220a9c4c8408f806a00c40bd90050d0200c4035867f0d061a145a888fb140201e60908162806b00d433e815b02fa00c203ac0310cfe1a049d44035806219fc340803517da017c5f7842908462f9c9d48be8806b04a433f867d0d0201d4260805f17de0ff45f386210d1500c609c803109f602a2018c03100be19fc34083fd012900c602f8095089e02a4004867f0cfa1a04341803117be023c2b0846d0a462ec40ae8347053e0a9c1ef8bd0806302a42b2808f0cfa1a04356805f084e148c0ae80a909fe00d400486a90986118423680e10c9e2f8c03c8bc517fe3e34018848717e60b3c0e381d48153023c0548035011e052c65680090d521ab4072864e8297017c09c814b085a2fba0a5c78b0272002433f86a90d021ab45e08bdd17ce4ffc1e483fd234a2ebc9c0844f179e0ae415387a08273023c0548b98811f00d403ac009278500d601a805e80a324140908b5a806b00d4004827f0cfe1a04028808f173601d45cf91a507922e742118ba0811f01d40288b9f08522e82028c075011e04e45fb8051180104e603a808f02722fec2138c00827319fc3408035001247f47a4408fa63204e401ac14b02ce053c03a816f02d616fc6008c05006a2f541348bee806b18d4168867f0d0200d42158bf907fa4ffc227808f176900d601a867d0d0618d40fe82d10cfe44241128a77170105ae03a814f02d505be0a78ba082d74f0402f4167829e00245f1414f8012053c5cb807517c2054e217805e829f))))) (q (q (q (ReplayFast.packedGroup 6 0xe5602f92070bba020a1c9c8550ede019a1c8d0a105f10e369298082838b089490c8615038a4e521bbcfc500450436079810c86e301dc12a436f80e230d21b6c29505a60e3c13a436ba3060ae21b4c323064209e21a4c23d214209b2126c2f9044a260a121c575004501c6038813b841e04fa052d1790275006601a80a108d200b400c8107014901c614b860d00e245d2118c4ad00bd01c6038829702f60e1412692c70046020c2ba822104620d242cb423181064b1c011868d0aea08842cb86b70d6a090c2a086151cca3fb4004858922c608c21b0c33704e50d76009820b05290d6e19888da80e30a5c0388c6f010501c602f80710012083c1c2858d010648b41d4822886ab3f64041405580aa4eb2041c0550105078602a81e081cb0154072421980aa086215bc055056d051602a8144833701540cd40eb80aa03aa157c055055d036602a80d88097015402542ad80aa0ab2039c05500e5014e02a8052869b015457f434b80aa12fa011c05500450d2602a8968868f0154933434580aa289a1a1c05514550d0602a8f2e867701549df424380aa090a196c05512b5079e02a81e6840f0154103432b80aa3c1a193c055127d0c6e02a8392863301541d7431580aa29fa189c05528090c4602a87ca860f0154543430580aa2b6217fc05515d10bf602a8b2885f7015452442f980aa276a17bc05515790bbe02a8b3a85db015459742eb80aa24e2173c05512890b9602a894e85c7015448442df80aa271216ec05513650b6e02a89a885af01544f342d580aa28b2169c05514ad0b4602a8986859b01544ca42c980aa2632163c05512e90b1602a8996858701545ba42b980aa299a15ac05515d90ace02a8b8c8563015459f42a580aa2ab2151c05516f10a8602a8a78852b01545ae429180aa25aa140c055155509e602a8a1c84eb015454a427380aa2832136c05512c9097e02a8a7484bb0154497425580aa249a11fc05512a108f602a895884670154489422f80aa2482115c05516b1088e2e9805e840b39fc004420189b20022068c583018e034414c893082c7021476982092582082414b816283f71d7c00441f98a7600220f8c441046107ae29b800883d31e04004413587c2017a057c6590b2d020e04181eb0106080409a8adf015e00240fc85192132012a09ac94b03f207a428880838106080456f813503f207c40fd804a83e308144a5851503e10816041820115be04d605782cc8107020c002813483f707ec4a54083800a27fc111804b010629b491481ea810700144ff82230096080456f8b8516de16ec10284cb1702441c011869d00be020c117855a84470014111820103da2b7a111c009129614545a784d3169e3d644ff420184022e120f8c00503d227fa09ac135129627fc0f8804b03f704748c741f1826a252c4ff81e902ba46ea0f5c511169d04d60578adf170a04d40f583a8826b02bc56f926903f502be05783a5044502be09a81ed015d04d600281ed009627fc04d8b4f024207c409a420f8d860532057c04b040a13641078aa3100a066450c920b0ed602ba107c20f16dd088e0fa8ade841f2e14536868f071e15641b38ea1059a37d435b420d8b1e3a5a0fdca6d000a1a3c0fd8b6f23aa07ec1d2800921fe137c2a0853916de2b7c4ff8183041600240cc8d5d1545082e2a1852b23a908165a78005247227fa0f8c199052e0c9c1bf81f10a8e3e4a100d0c714d907ee1c58a6c83f300144ff41e9969e048c8c741e1a47228320eec57d0109056e9c089cf0afa056a0eacc250a4e314a0e3c0a3052e15245798441047e0bf48458740832708840c940018002450a0e0c001087906ae000846a834b000467941a1800207ea0cfc0010875065e000832c831f0004a0b418d8002503a0c5c001248d061e00092ca830b000482d417d800215aa0bdc0010b3905de0008f0882eb00040ee416f80020eca0b6c001224d05ae000864082cf00044ae4163800214d20b0c0012039056e00091fe829f00048e4414d800220720a5c0011c3903ee00086ae810b000433d405581f6015411080050d32017c6f091e903f901a61fa838d010a183c03484431275015660e805481f7015460e80fb2345052630492f720462b9c08dc4991e79042e0008dfc81f7000411a8241048e180c2be8c7d0de20f64196408f9d660a84942407f800246dc2b5407b80021b3202ac68524c1010e000927e807b180c77e8d7080530024021860323860004301805501f600a401e857d01be31fc86d8f7502360a2c29e807b004a4da483d837909fa47b2014c60300aa15f463f80df0052206c301805501f615f403f853718fe14e406f802704ba39fc71981f90a2a023c36182011e9e08ca047c05f098e0da4889407f804e35c42be860301be31fc02a8e3301f6023c03f87eb0b6a0a0c28a8f0e80ff01543618cd3040201fa047cf3318fe015471980270c0615f42fc85f70a9a023c10083771c6d023e301857d183a31fc71981f900be131c28a93c5222501fe2be853d022613f490840558afa180c06f8c1d07e21114550818d05d6083c273802d25f64044102819f094a1f146b2872b1275010e00492f50afa180c02a80430fc6037c07d8c7f183a470c03f81a10de2000402f8697281e250408584fb164a0f5a03fc0010afa0cb202ac57d0c06037c60e83f1088a06848e1911909ce) (ReplayFast.packedGroup 6 0x78c0f982d1052a48c42a18e4683e7008407d86c7004a020c06b81f3203e0b120f9c2251c72150c81b82a083c70b2400981e1844a025482241df81ee077c15c80132452078a0efc00503be0a540f081e383da012a0efc14f0306035c10580d70a86060c0ef82d30d1e1acc29686150c2e10c41bb41dfa446035a07bc00501ae09cc16b806701ee03ec3638191a446034a06bc19901ad03de002806705ae09cc07b8183203e066207bc0250106001416b80d709a603dc19d84ec81ef001403382730a8614a416b40f58d6a0aca069c0f501f603dc06983b503da0df43e386790ce619dc1f08ef10bed03de069849b093a0ed40f6837d0f8e355207ac0f502dd035e07d80d701ee064433c837d07020ba47fc41918ad2002207bc2d90771035e07d80f501ae0c940e08399094a092207ac29907020dfc33b93ae81af05bc36380d70382074c78e40d782de035c07a80f7018a0e8448c837e81af035c1d681d122ba00220b7c1e311ed055610c83110731030e16382ff247e0b7a035c2c3059248fc03340598c260a4c147819906fa1c0c19880c313c60162010c021008601ac0c8819502aa212c303926f1e8605ba0aac1551fcd05ee14a8229218e0b4a0aac0210652070c18f806b008605ec8b5860705821522035c06b043d025e1b2927480d7008402181f300d60d64375867706e605543bc406b83ca008202cc2050012086416540218042066414b8c1b034a0dfc192807104fa1b1a010c0970042016414b901506fe19dc1c280711fda0b0c30a823880b3025c0108607052e40541bf80e50cee0e1414e823907c500860ef830900d6181c14b8af3004201620efc1df07c5082e2a18e390455077e04b818303be4c0c30a871683bf025c0c18385041503a600281c2812f025c0ef8607052e40541bf831f06520e140748361237a0ad204bc1df03220a5c2c1806d1da6025c8a88f18843f0a5c1bf41df852e077c1b780711fce4c0c1bf831f0c4618940c8821f06c1077e40c806b05620a8c15983e903be0a5c1ad86070c721dbc30a82f302df0084830406b852e181c05180b500d64324363816f061d0fae2a182c287d30acc25882a2834f069c6c843e5827218ea0e0c19903f101ae03586bb00e207021f1c2a3060a431c15c43e181a6032454b43df8a320f121e9c2b3056a0c54837408984da022417d4369867a4fe41b44233846603ac0d943c5800a145c28883c103ee0f4c17c83c505ad0f4e28883c10a2e012c1e982fb05a604d488543d7a1420a821eac09501050da61b4833887a707dc85043c5826a13ca1d2d0a104bd0d26162923f0565086e10d85ca83ef07d4002851103ee145c193434584e6048c11f40a983fa02a417c411d85f20474175432b98d2318c61542a7997235a41538d2c855704748c1822e84b700e41a341a79b2a149c6884149846a0aaa056c511015a4e240a480ad098e135c9c480830072118419584a703d62a7c15941498106484c19540ad829202b428885150bc607fa0a4c0ad0292007c1fb813d0a1a069c1e286f1033248820d3cc7d015905260568189029210042308c7c8293188421a411b907a08ca079c23d068a0d22056c5130a2202b49c483cc815b0014056851304e6008c1ee811b0312020c2ba809b01e60b1208dc0ad0a260f3411f84a707ba0fd479982b1107a0b12056c5130a2202b41e683f527123ccc1e683dd034e046c0a482c6834f0f340a482f682370094253883d04ba046c9a940f3844a165a056c0ad0a260f341fa82fb0a260f342889389004a3ccc05683dd094e08bc41e826c815b0e2c1d28513004614446fd83cd07ea4e245a592270c120e848e18265034e126412d84c901e602b414143cf800a27021e6c0230446020a1e3c3a71b2d0f16249806487870be47ec898287670f6c82c868d086231f401141ad8a32144411982d7064e13bc75581ad09a20eca1e0c60502150826139820907510ef610b81ea8773085c00443b38306002202fc41d00bd0ec6211805e875f108402f43a7884a017a1cfc42900bd0e7620f805e801314e400443998a7a00221cbc44500110c962248008833b067400443118896002216cc54f001106660cc800884331394004421789be002210ac215042d02ce8f28218807700ec0594017a812005a0d0c77d0341003602e800c843716342dc41cb8966017a0e1c1c303fa072c30a821b00e24c0a10dc273038607f410782df1cf60b72104c38b05b5072e0e181fd041e0b6416f41c38386181c13981cb04360b741cb81cb0386086c18841cb84e608240e5872706490e5e0728287072d0c4616e831104e50826139860704120394143829705ba0e5e9c282da85b30e5c139420985b2019c288800904e60b5c2698209064b0b74188d39905b50b6600482730a86441c01182d90c2a0e6216cc273261e0e7416e41cb84e6185430b8e6b0045070e1398f3301060a7c188802310aa1a342ba861714c216cc79191070c760b640e583970385086e17c8f330106086c192805e8437185498740ed80ce03b40c3c5410a8607ea076c1fd00ce0246724805e803b0b7400e839d0011007614f801d00460244883401d888a160c0768d65003a009c10d8186873b46b416d42098c0e0a5c0728209086214bc0c1837f070a480416d420984123e442c183851e46008a1ccc6b30d1e0b6a1cbd11505b5)) (q (ReplayFast.packedGroup 6 0x34e10482de81a331842938c6481870b246708066815f072c2af40a985860cb42af4097a71e020a00ec1fd047a09cc00e91bf05bd007611e836704e607f41e0801d00cd01ee9c29399050e0392015c0270c0600aa035c255024609d2034c57d02c6485c19f402b805601a408580fb008201a4085832d004e15f406b802b0266034c0c18fdb1c7210c4145884d05360de430a806b07d60aca035c6390272037c0c6802280d3009c2be80d7005604cc034806b05aa1a3c1ed8305000a0b7c91481ef009501ae034804100d6431c12f406b804e15f40c882f5183a0884123823505520a1c1ad85fd21b631fa034c0270542001412b827280830094013402b804e062403480270056034c06b857d032a135c48887e3038100ae7f4802703121444363402783220084041807b01a2025c013804101ae00140158fe90d8e01ac054925500cd02a609e9255249e09cc17c85432196156c218845118fa090c2cb406b81060894126827300ce150c118855a8057001402080d700f60644041813301da01ac0158597044a03da015c66103c600aa035c0410266001404b80d101060cec1f3821905ed010600281910106034404b80210c020104041820700d619842cb825b0b25010626b80a8804f01ec04b80410b06009c0578733070a06340c2816d0d3a0afc268821703060d7410384ec815f009c0c58040804f034418f80050042009c30080970322020c035c23902c200ae139822506c1009e01080d1000a01ec0208583012e064404180d7004e0c7c339908b047201ac3638fe9026603dc01580ed07ce089405783da80d7160c63e862107a2170a013c09701ae009c0c780418082088404180230aea088c2ca40418046025c041800500d6180406b8027018604cc269802b0d1a42e4076901f063e0102076c07b010606440f08066805703440418273043e0ad2013c0270056162c0e040c380f6020c0c880ed0186019a076cde324a5030e06880d704e60554732406b81a201ac10a85b680d700840688005004601ec04b8191010604646f180c300d6047c67580ed0499047e92981fc823300140108083004615d404b8119068e079c2cb411981a2008c03d80970106064442a85eb05be0be417a839281db0bd442a876e812f01ec04b80d100f602d430286c709ae03b432181d681db3ffc351898106ae2392068c07b000a03440a7809709ae0464076827282330e340c840d1800a064404180d100ea0bec8c182f881a3046403d811f09960014010806705f207f406882730a8642d208fc1ed00f6148a08cc0830182064204bc60501f501ee1ef8005012e181408c807b00420644041811f02c304a412481fc82ab0b6c1c582de823f0be4126903705f5046600282730106064411280970c0a047c15840e780721d7204bc191010600840b0810b012e0ad415980e70562001413981e1052a0e540e283490045039e04b800502a9025e00280e7012e0462073c005010605840c881e501ce04cc0f0820103f9039e0b081e50106064407382512306097a128c395243207140cdc6170045039e0c881fd072a039c90c80231bbe18540cd8583094e1a8c14d91cd032d0796085808303220b7c8c182d482330584085802103ca06440418119044a0d1c124c2df04030bd475282da8233042c0b08191023207f416f81f585ea113208cc10b02c2064467083370232198408f82ef05ee0864099923309ee19d401c93510bed05560c8808304e608941009044812f19dc0f2809706f217f204bc021021601ec04b808302aa19e418f832903ea04cc26990af047107d6054819083cb0084085807b012e0644041843103ca055433c831f065207d4054813283eb134c0fa823985f2093419b41f587ce13c484f845c83cb10c404b818303ca3f6c09941e5800a042c0c1843100f6025c0c880830a5e134405441c1805a0a6c9db85fd093e0192054d25303fa0b7c05482f5007218fa0aac38106fa0ba40fa81e50741025e0cc80d7012e0df41c082e90bda070416c8ff8812f066415f815501ae01ec010867906520cc4004839904a20b642f6802d06fe1b540fa81ef1ff23b6c04b420187ce144409941f3800a0b7a0c8c02104da008416280210016431c163416f983a020a005c3df00420804162816f00160b440f9819105910806010800b02de18144c1860301060b441f3911c82df008406b86030106002c168860513060f9c0f9819f0632066410b84590731002e01081f309960b24005831901a22a7c16240d18332080450c819902aa0afc8f0920a801700840f984cb059a0b2430280d7058a476c01180d1001605ba034d09d00d1087e10c813283af47341f790e506ae075c15f41f380420b1c01081f2843300840f081f383e60b120f1c5730cb20f6a0efc3e7208904ce01082d1000a0b5c0998083044a077a099c1330046001416b8d6f0442077e81b82d28267077c11582950d1a04cc085822922420b4a0efc02105a2001416b829501ae058401280130106150c0f19259246104ce00980d7052a150c88240fb83be034c1f1802101f61b1c012808303be03dc0f1813304170b1416381f3a18e09b2099c0fb0d8e0094041813323060a82099c0250106035c917804b02660afc1d985891fd5078e01080d705a20a54918831f0cba191c1be41df81f603dc01080d70306077c36380250106) (q (ReplayFast.packedGroup 6 0x1cc33b83310bfa01fc1bf807500320206062809326e60c448454075852e19dc3bc8ed3006f152457982671c0a0c2c01b8677052e181c2fe806d00ea067203fc29700e619dc3bc8ed30c0e17f493b83750ac63d8c0f480190a922bcc133803700eb1a6c60f401980320292039c2970c0e1d047f39199018e49bc178928715e617ec00cc443003101a607f8005038604dc040867300d1018e09183d6800700ac001402783320022001c003004e0004031807300ea4654041807f011204a4168408987ce077c112834309e501fe19a8053072101d6001814f00c501ce11782d300e6053c17d4073a7d609b2031c001004e0cd403180d9045e0b548b2826c80c7009c000832100c60d0c91882570105018e850802680c3134c0f186648007000c12f8001004e0d0485040038006082c01383350002018402583d680c3000401383350006012403180d905aa01cc03080891fe606c41438183067241bc18f918680e7000416991890105018619a80d91d2a0b5417a806080c70cd400090c706264282030c60f1ade008c30b83e4809308fc11790c704b9000e0248003004e00a619e8221044a05ba001c02700020d0c00081f700aa0cd419380d900961a3c00186b30d6a150c1c2802880a70bf409182ea80530d7c0e586390c7a0bcc1df80290072020a001c0010c2a185c0118053010600e4041822522361654103865f000610c4865839680a7160c301884d01be0f648e1819680970d1414a404984da000401383432141009e002802701a6012430a934a809309cc16d868f0d661ad41c28541004e09cc0698001035a019c0c380eb01564d34029402781a6009c36281f7016a08ca013c067015e07f2000c51300ea012401391cb01a6145428980750092012c8e5822d00c200041e6832902624b42025c0490a2a1444025809b19de07fa025c0490a26018400083cd0bc601d4289851500c200041e686970106135c116839b062a01fc69585911af20fdc05680d702a60ec461d8d7b00c644ea013c04900ea144c28a806100020f3434b808309ae012c04d8027239608b41cd831500fe34ac11283a9058d012e02485130a2a018404184d70216494c10780728093144c030804b09ae020c0008039000a0122025c0010a260184041803904be00140fe85150096026c07640758a2614440308083000200e4054851300c2000409d83cd0d2e1a742c186f10c424b1c3008c7d231a102421a837900ca13ec0f44073800a03ca024c11f05990006289804900e604ac0e18001044201843ae808280e7145403940498a22145428980750092067c116407580c2144c025804902be030c0ff4049800a1454289800100c2020c26b804914e6084c108807507ba305c49e80d5025a04742f5869d004503561ee80010266365c13b8c6702ce0ebc6e4407580020184289822101a9012603085130002020c263832d0e3a012428980610786020a000c00501f6043c2898127013600140e1807500021454025813d06360e9209ec1cb028a428415c41278a26000403a800501f6043c093812d859a072c164412780c20014289800100ea03ec0878355023b019c0e581fc821f147c1e240fb8a2a04fc085851300c201d40008083004e144407d81cb068e07f474b828080eb145403a40d58b32020a03ac00500e61b0c00084a7062e01d4305865680e70184289810f0a260472000c0050a2a049c03980010a222dea039c0d5024e01cc00084c10ee1049e28a807301aa000428891cb26c5035603980010a26018404d8515004e049c0968605026606ac2308f1f01aa126410e41338c0a144460b91fb03760912096c5150a2608b403080c3804e030a093c0270c1604b408ec22d01870c54593407380021444263807300eb144c030813b0106030c03a83c28187020c86885e3004501ce289806100021444263813b0106047428a8073018504769138b4b0742144c0308515004e08b418a8d7e823701d486840018a2a000406b8d97077602d208cc30906d1035e289806101ae043e013810b8a2207fa06bc513045a035a07dc06706d60b22061c55f018501ce025811d055e01d4155811a809301d46de40018a2a012400f8d350a2601840418d97045a04ac07d80751b7a01cc04d8027033e00041a3869721a6008a039c51300c2020c69a80fb00ea36f46cb822d0256050c673810b218a01cc1578ccd230603aa085c51300c2020c03a862681f7144c0258d97045a04ac0308083049a026c08e814319cd012628980610106144428a804b1b2e08b409580491b7a01d42af82ec80931ca49b2840119ce0124733817280c3145403040f79a3e374c2938dd080c303ec03082771839018607b8511204a0184289832d01f608b4095810b0abe0ab2085c10f0a2603ec11680f70a224094030832d0096042c27d83b702560464011932f02924bd40938c1724420fec08981a0824f157c0a2410f8a2603ec07b8511204a018419684c7021e0464011932f183e09a460e411981ee14448128061098e144c196804b021605cc09c855f0585042e07d84d70a0a042a087cc1519ce03c466f410b821e077207dc513009603dc288902500c20cb42638d9701f60e0c62180f1024d03ee28980f70a2203bc9988ce880c3144c01280f7204a144428a8061004a2b9c0ff40f789ea31fa076d0a305c9035e1cd83151af9) (ReplayFast.packedGroup 6 0xeac508838505e60a5c04e4047800a012c01580030452431c4cf89610a36011c8b2404b8abe000c253824a809302fc03c4043812a434a020c5410a86009a018c71f040500b62a1821680574434001402980061a542a085430a1e214c0f540258172019a011c125073a316a00ec01d02a60e7c1d88c50803b007462c805f18bd00866e483af18cd007e00f80210046009409280d1185100966db85271a2d008e0a9839f03a900860108153073e315a010cc65024a36ea00fc32b1a3202fc07b401d817e0e9c6da4011808a00446c6401990d6089444a4017802e00640094017802e088c00c8b4d183a088491d401980f2048409284f2802f2d4c03c81530abd00460a98d88801706d40ff40038002001400b800300320044005862f002e000c16e82d7003a018a00cc00500220b7400582730c0601ec16d401781d200460118019003e0a44008801704aa01ac01282211f4e021c0d9401f8042005c00f801305ce3dcc15c401f802e000c19a800b0c5e0a5c303802900960d34072868f0d661ad40c3838500a6007c258908f15e500a600881190005008e14f80030045009600c8275002e3a3412a40238032005c024402187be004200cc32300320ce400b801103ee015200cc017066a00641938ea88033005c19a801900963aa200cc55906ce00641b6806d05a601cc74f40198016005c00c90f505c608bc347838f0052020403280528033006401180830c26002c02680208047184c00b800b06460cd497a8023039604e40108a61068a00c200cc01106120d7c00b80190c2209048b44019802e0d9c03480830016006402682fc8033002c0088309010612c430381170176008200bc0170022010c18140178022005c57780170ca20062010c00b052a01ec16940199d2e002c015801702ae0a940e5855b153e150410b81eb0c0615f41cb9038802f005c00580e70105005e041822500160134168400b8016067c008400b8022001411581fd002e010c1618607053e0acc12f83210d1e018410b80190502002c01082210059006675080712745005e00281fd00060a04191801701060d1c19b401780060a0412f82b30d1e0e3c9c2825901e900460128017049e00640208025002e0d047548011050100660128041002e093c1a08ea900060a0200bc077066a010400c801700ea01dc020807f1d1a08fa03fc041002e01dc863834d0679005e03a804100ee088400b800304420cd403f90f51c4e0a441ee8769056d01fe11f8255237e0b8a00bc0770082005c303807f06e208fa03fc07700ea048c6d983dd0ed20f5203ac075004a004461b82d080eb09d403a829480ef07cc0028208809b025402640759cf608a2020c02b02f60c540128075008201fc044808f00ee097a047c025008201d418a807f0112023c837826c811f0c5404490c707a60b12044c2ff05aa0ad4163868f01020bdc032c68f00ca066c35a40818d6a185430b8f6d00460a1c2c193150bfe020c21883e71f6e446a03fc315004a01d4020807f05fe0b5415a868f0d6a185430b8f6d136a008a03fc315075101de10682cc80eb01dc1834041808200ac00282dc8083001402040658d1e1ad430a9385050e1cda020c1c305be0b6c01281fd070e41bc11e4025800a0194104802506ce0c541d48064804b0194012804100ed009603a8003004a01fc13a407580ca005c03a807680ff389c12a4077854a431c13c407580ca005c30683150475019603a92f70106001416f8065060e0ad401283151eda0a1c03b875b0b2d01de97b80830442089484382c680eb0b5415a8065060e0c141c791ad1ece01ce9d1821700e3060c2a0800880cb005c0014025804a0194163807304510196012800505be0f740328041060e01c474b4065800a009416f829f0452097487a8003060d00961ee800500ca0104012827505ae01dc03a82d080ef04bc14a407584ea025c30480b30b4d00960328095004a020a039cf3307a901c61108225241a020a032c07100e60f74002820904160254041920d044243ec0018123047e09540328323011d01ce03882951cf6000c13a4071802e00140e1860d00e201ac06e825480e300140e18ea9000a070c3068077009501b614a82d3235a004a034c22100cb3a5c035833c80c7020c103804d80724d52024c27904aa3dcc13a4045808a03c41d88c42808b0f1c623403780be02fc61f40359b3a366c0ec8d7e805b097c1a5913280434cd400b40198626428416a4017802201c4010829726063f9c1988017003203140f8860d061a4a1a00cd3030c46125c180807315e5005e14b816b1ea5004614b8607004200dc3759277008a005c00880230e46160c9cb862b00da19e4198832f06ea158c2fe817903b606841e880a100ca002200bc045006e49dc010806900320a5c30380830092033c9438221009a00d4220908b005a40543a08723020e0bc401185fb1a5211a400b92d1038633ac172825f1ee608aa00bc60704ee005a024c045006e1bac1c2802100320a5c00284e1038619dc3bc861500921ad40318294808b00dc0228af2806f008414b8f9126060dec1bf85ef093e00dc00fc29706f60cbc19893031f22127c1bf807300ea067400f80a111b1007e053801f00c901d614b837b06624c0c7c8849f06fe181c03693731c0a0e5c9434073852e0dec198837f01023e4200cc2970c0e)))) (q (q (ReplayFast.packedGroup 6 0x5c00d802d000a0384355857b0b3e0f7407e80390086072c5ad8a0b00be0144279404380aa157c01c402d81fa4274034401b8036000402f806d0442001400b805501fa00b444b8a53246e2692016c005206e019c042855e803700b400b80fd00aa0004059805f004601dc03486ab07e2209400d804300da01ec02e80f502a1017614180dd00ba106c065407b80fa3c3c13593dd0b6a032a036c017016601dc35580010046017c2d391410caa099406393308087005c12082bb0ca900b634680b300be01dc355802d007b005c07e8617027236742da8f330afa00f406d9272805b005c07e8055005a010c532402d871600b4002806d00cd00b607e805f000243fc0148013245223ba00bc05f002e02cc06c8097005a015403d807f0112023c04681cb122901ee05980d9002e025c00090c7112a223c0268898802f015405980d90002005c03d810b002501ee04b802d008700a42ae4017802e025c016868f0716010c036c0290d6d010e00280550002026200bc0b301b20154000802d014e005c054809b008601b200bc001014e015404b80b301b200b405880290222024400b807b013a3f642ba80712162028c05240b1800a043c04381870121026603380252141025e02a8039022e025c0578b82812f015408b8069012e02c40ae80990002018c05180e512ce296404a8f9881cb460c91489888147000405140698072131c0348006814700b402a80050c26028c07480f5020e11dc9f98b890e523cdc891826501e609ea058c0e50162045e05980d881cb017c47d40b180be027e4828001009a23a204cc097000a28041118575000a00044f480950b25025e04b802d00be240204bc02d000a2dfc503800116ae013e04a910a805b00b402a80b1009e131c0038231039600c405290c7148d013e0008115015a01dc35580b100aa001408b84a7009e017c04b80c70132391439480e501ae046204bc05f094e02c4002809727e64d1c99891410232098c06b409780be129c056807701622ccc03e809f0232007404b82e109f205f489d4119815a01dc355800505060a1413082bc809f028c89681690796013c462805f01e5045e02a80b1000e017c07440f981f2025a08ac0550223017c029410f800a131c0d18006805b017c016410b94ca0134531402d8002015401c800502160094016410b802600146e08066805b02248638892805300b401441078c2611ea080c223012a4342078c07b039602a205dcd81266230fa042c0670396280a01dc0bb0075020608a8113010900be01789ab010100c60348038804708d4018402181e2008c01040f198aa36f40788db0805700ac1e740ff8056071a001c1af000503f68f2800281f7059400140f78056060207ac02b25dd03ce0158afc81df092c00140ed80560562058c0b10005005600a800281d720b400140e980562dea073c02b181503960158b3481c342dc00140dd8056123a06dc02b0b99036671e800281af00ac70440d5a7ae000a069c72f000503468298002819f00ac50b40c980560442061c02b190902fe015935a817b00ac9ae40bb805649da05cc02b21f102de015929881671a5400140ad8d26000a055c6bb000502a60158ad4814f00ac11440a580562aea050c02b073502760158adc813700ac569409780560c72049c02b116d023e01588bc811b00ac4604089805622ea043c02b1385020e01589be810300ac4e3407f805622fa03dc02b15c501e6015888a80ef1a9c00140758056254a039c02b10d901c6015897280db00ac56b406b80562b6a030c6a5000501760158922808f011c48e40338abe00ca005c02b001500ee0158f308067001402a8066805f00ac4cc899a800f000c28d802b0006018401780031b0a00040038d97024a310c03e93c51c2e006c019821b166642f2019c00301fa168c3558fa8805f000401d8cd51e6e310c0198f37188606a4003801109f60f2402e8cb9207606dc017405d800600ac06d8f970ee61b6414f86e5011a113c1fe8f8123ca0e8c142403b8002000c6cb803b000e00140a3805d0d261a9c35584f900d6361486a81250436310c599809f10b501ae4e78729021202f202ecd970076001427d885300ba03246588c43024a0ef46c280b7034d017620d8001227100ee6c48171008900be0d381f8800f000c003802f07060014000815d22721a546218d97024a056c6c2402f800e310c2818010800f000c28b815d00fa05740778007005e3c3a003c02b19723214678805d02ba4d6c0e88d7d03a6365487c80ef25de3b7468881bf03fe06a4035800704d609bc6cb8d2d1ad230341538f1500760b3c14488590dc636646af862f0372302c2df85f31b8501ae0158c8519e205749ad81d11afa43e407792ef1dba344408081bf00d63d54696406b869e3b8c9ab406983962cf201cc003007247945b8800500ce1aec5349183029a263a032c013004a13ca01cc005000200e4799898f00562ddc61b8ada8073000c015801300ca019c5bb8b71012a00e4885859911e60884112898f06c6361c1fe80e1038e055a032c067128e000402381231b81018e001802b00c3145c0ff405f8a36000a02ac5170005012e001894d23ca00144f24047800608dc00180470a3600144f4886921422962023c005008e00ac11490c70095014e01581fe809700ac1148a55133e30dc73d83a912c2) (ReplayFast.packedGroup 5 0x3a400a8a0b010e280c8348e7b005226c40e787c6802b072c6d68dab0c62157a007c005001e005400ec05500ce072c0194015800a003c5058087218e01ba007c001001e3704053400f801e007473d801500aa42840ae8a1b0aba007e81982170082014a00ec01500aa428453240158002015400a8dc10025005600790a11cf60046000923d07560ea461b82f3070a48e45088961008e290c06690c920660162007c0012142370452c400d8092157a005d1e703e90026004861701a201bc02f88992472000452a4009800a431c004861701a2021a004d0c7001e002c30b8615001a004400080a7002e0022006d0c7002a002c190868d06a63cd41298321206e089c0068338802f000404a80a6801b41a408181c90002029c09084d5001900561908e35001e002c19086170d1a185400080a7012a0024008835080130cd402f80d3001213ca008c38500e24c0c07b400fa306002e12b90c700be023c0009229014d002603a812100e5001e003817f00c601540038061016a001c0bf800301da160c05c80f5002a02b400083fd0012170c6e7827100210026003800102fe000c076858301ea001400a8061015a13e427d841702ce002c0078205001206941998175039a035c0a580bf04fd003e0008005001e157c00b855c801700ec0058732801f004c88e800f1d55002e1fe800501ea0694013869b003a060c00581cd036e05dc05f85ff00ae1854110801f0026019c81b810a803f1c5c018855e803b1b5400f401580aa001c2bd858d00c200040118603183a31fc075801501be063c11083dd03f60c7c88e80130abe0cdc0e5804a8037269c043838b1415005e2a1803080230074010400f8436025409a89d6800f045c007850300be01540088017018a245c0034017801e017c02a92cf020a02f40884011801e01540614007808a001c01b80110175003e00b800f01f601b2007c017016601dc355805f01fa0154120801b001e001c146810d01f230ca007c01b002e003c05980770d56017c07e805501e200b401a803d039601aa01ac0170442003c00080a701fa001491b80868037005c00780b300ee1aac00080a700aa017c07e800521aa0f7400d8007005a01940e5910b010d00b604481cb0119006e07e80e8801f0004016801b006a005c07086ab0af6167c1ee80fb0442037c056805501fa001402f800f104a020427180430396001c2308a9f0731010e0338065271900d600b801b01f608d407086ab0af6167c06f92f5015a16a407e805500be0444007818d104a19e419881090226028479b80b7037a03d407680d7040a143c2348007050605042df805b02a6038c01a402d80aa)) (q (ReplayFast.packedGroup 4 0x29c00a8b508013000c090800900aa00e400684f28013003c00b801500aa026c004869100be3944359801f019d005e000800f002e000c528805f2472225200bc00b0202000411180ab023602d4521401580124452008d2390007002c055805500ce000c05a89dd0462157a001c115000601540338011042e0054020802f0751005602a855d00cd004602a903300cd000e0078083002e0004053800f0106002c9aa8223000600aa007c0fd0017017c0078011001e00140058015007e095c44e4015802a003c00c90c7186e21aa00ccf33001500560078005001600fc12b80788017003c002803f0016023c00a8073044a40dc03c4015801e002c00e8063000a00fc03c8015011642840c98e968017003c00580c90751002e005801580c603fc00e400b802a003c002803f0042022c011800b246a23ea005d0c70032002a011c873218e21aa010c03f1d2e0064863820d10e50076007801d013e23ea00ec001001e005400e90c7111e013444a401d8126015491e8088803703040394015801e00464828899218e0232007c0050002003c00a801100aa0094000800f024202bc5ad40118002004400a800f02420ea40534011800200540078121014e0e2c1c48a5500aa000409080a70022009200ac015003a006a00ac05502ba019c003803b01ce) (q (ReplayFast.packedGroup 2 0x17c001800916fe013c48040018002294a006c00116ad002e00580d500020034053809500be000405380032216006a006c00d00be023a006c0010022029a004c009002e000c0068001014e460c0058015131201540778013094e157a006c1010013002400b800f00be23ec00a808e8013000400b800f0012) (ReplayFast.packedGroup 1 0x5001e001c0018009001a002c86380008007017c0018009002223d49148a6a8023017c0018009012a0044885889680230044863800a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31479 : (runProg 6 (evenMask 217) (s31479,get4 s31479 0) p31479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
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
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4467 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z808 80),(R Z5407 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1761 u100 100),(R Z6682 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4793,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5515,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4897 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5670 u100 100),Z1212,Z1212⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7292 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3425⟩,⟨⟨(R u108 Z592 108),Z5266,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5860,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7741 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5431 u91 91) u100 100),Z864,Z864⟩,⟨Z1822,(R Z6762 u116 116),Z1822,Z1822⟩,(R u117 Z2852 117)⟩,⟨⟨Z292,(R Z4814 u100 100),Z292,Z292⟩,⟨Z1077,Z5574,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z6931,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z456,(R Z4964 u91 91),Z456,Z456⟩,⟨(R u57 Z1239 57),(R (R Z5706 u100 100) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2284 108),Z7391,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3505⟩,⟨⟨(R Z646 u69 69),(R Z5319 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6022 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2608 u116 116),Z7771,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5453 u91 91) u100 100) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,(R Z6842 u28 28),Z1902,Z1902⟩,Z2908⟩,⟨⟨(R u7 Z317 7),Z4835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5610,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2070,(R Z7007 u116 116),Z2070,Z2070⟩,(R u126 Z3304 126)⟩,⟨⟨Z486,(R Z5020 u127 127),Z486,Z486⟩,⟨Z1317,Z5766,Z1317,Z1317⟩,⟨Z2401,(R Z7591 u28 28),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5347,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z6194 u28 28),Z1659,Z1659⟩,⟨Z2659,(R Z7817 u116 116),Z2659,Z2659⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5487 u91 91) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,Z6869,Z1951,Z1951⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),Z4857,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5642 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7155,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3359⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z5212 u91 91),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1438 84),(R Z5822 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2485 108),Z7652,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3799⟩,⟨⟨(R u80 Z785 80),Z5375,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1723,Z6514,Z1723,Z1723⟩,Z2683,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4494 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z5415,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z6724,Z1771,Z1771⟩,(R u126 Z2809 126)⟩,⟨⟨Z267,(R Z4799 u91 91),Z267,Z267⟩,⟨Z1044,(R Z5525 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6900,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R (R Z5686 u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2233 107),Z7337,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3443⟩,⟨⟨Z621,(R Z5276 u127 127),Z621,Z621⟩,⟨Z1557,(R Z5867 u127 127),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7749 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4587 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5437 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1830,Z6774,Z1830,Z1830⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z296 u69 69),Z4819,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5580 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2035,Z6973,Z2035,Z2035⟩,(R u126 Z3200 126)⟩,⟨⟨Z467,(R Z4978 u127 127),Z467,Z467⟩,⟨(R u121 Z1268 121),Z5715,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7520 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3545⟩,⟨⟨Z652,(R Z5325 u91 91),Z652,Z652⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6046,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7781,Z2613,Z2613⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z5462 u91 91),Z907,Z907⟩,⟨(R u117 Z1911 117),Z6848,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2920⟩,⟨⟨(R u71 Z322 71),(R Z4839 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5615,Z1129,Z1129⟩,⟨(R Z2078 u100 100),(R Z7025 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3318⟩,⟨⟨Z490,Z5044,Z490,Z490⟩,⟨(R Z1337 u94 94),(R Z5773 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2426 u43 43),(R Z7596 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3661⟩,⟨⟨(R u7 Z723 7),(R Z5352 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),(R Z7825 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4750 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5493 u91 91) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,(R Z6881 u116 116),Z1957,Z1957⟩,(R u121 Z2951 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4867 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),Z5650,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z7170 u116 116),Z2136,Z2136⟩,Z3376⟩,⟨⟨(R u80 Z578 80),Z5222,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1461,Z5830,Z1461,Z1461⟩,⟨(R u80 Z2490 80),(R Z7692 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3825⟩,⟨⟨(R u80 Z794 80),(R Z5381 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1734,(R Z6542 u28 28),Z1734,Z1734⟩,(R u117 Z2748 117),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4506 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5421 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z6741,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z2816 126)⟩,⟨⟨Z284,(R Z4805 u91 91),Z284,Z284⟩,⟨(R u117 Z1053 117),(R (R Z5531 u100 100) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),Z6921,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R Z5693 u100 100),Z1223,Z1223⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7357 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3449⟩,⟨⟨Z628,Z5301,Z628,Z628⟩,⟨Z1571,Z5958,Z1571,Z1571⟩,⟨Z2576,(R Z7754 u28 28),Z2576,Z2576⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4643,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R Z5443 u91 91) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,Z2884⟩,⟨⟨(R u7 Z304 7),Z4824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5592 u100 100),Z1103,Z1103⟩,⟨Z2044,(R Z6990 u116 116),Z2044,Z2044⟩,Z3231⟩,⟨⟨Z476,(R Z4990 u127 127),Z476,Z476⟩,⟨(R u121 Z1280 121),Z5738,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z7537 u116 116),Z2334,Z2334⟩,Z3551⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5337,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1640 80),Z6074,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4698,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5467 u91 91),Z915,Z915⟩,⟨Z1925,Z6856,Z1925,Z1925⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z330 71),(R Z4844 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5631 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z7097 u28 28),Z2083,Z2083⟩,Z3323⟩,⟨⟨Z514,(R Z5056 u127 127),Z514,Z514⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5778 u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2431,Z7604,Z2431,Z2431⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5361 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z7835 u116 116),Z2668,Z2668⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4782,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5501 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),Z4887,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5657 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7252 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u80 Z583 80),Z5237,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5842 u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u80 Z2500 80),(R Z7710 u116 116),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3895⟩,⟨⟨(R u80 Z798 80),Z5395,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1744,(R Z6566 u28 28),Z1744,Z1744⟩,(R u117 Z2758 117),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5426 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R Z6746 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2832⟩,⟨⟨Z288,(R Z4810 u91 91),Z288,Z288⟩,⟨(R u117 Z1064 117),Z5564,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2013 71),Z6926,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨Z440,(R Z4953 u91 91),Z440,Z440⟩,⟨(R u84 Z1227 84),(R Z5699 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7375 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3498⟩,⟨⟨Z635,(R Z5313 u91 91),Z635,Z635⟩,⟨(R Z1600 u91 91),(R Z5990 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7762 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R (R Z5448 u91 91) u100 100),Z897,Z897⟩,⟨(R Z1897 u53 53),(R Z6837 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z310 7),Z4830,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,Z5598,Z1114,Z1114⟩,⟨Z2053,(R Z6996 u28 28),Z2053,Z2053⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z482,Z5010,Z482,Z482⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5746 u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7578 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3635⟩,⟨⟨Z683,Z5342,Z683,Z683⟩,⟨Z1650,Z6126,Z1650,Z1650⟩,⟨Z2655,(R Z7806 u116 116),Z2655,Z2655⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4707 u127 127),Z88,Z88⟩,⟨(R Z941 u20 20),(R (R Z5472 u91 91) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6861 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,Z4849,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5636,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z7140,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨(R u107 Z523 107),Z5206,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1433,Z5786,Z1433,Z1433⟩,⟨Z2454,Z7613,Z2454,Z2454⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z5370,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z6442 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2674,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4788,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1013 84),(R (R Z5508 u91 91) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1975 u110 110),(R Z6891 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),Z4892,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R (R Z5662 u100 100) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7270 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3413⟩,⟨⟨(R u108 Z588 108),(R Z5250 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1490,(R Z5852 u127 127),Z1490,Z1490⟩,⟨(R u57 Z2516 57),(R Z7733 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u80 Z804 80),Z5400,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1757,(R Z6622 u116 116),Z1757,Z1757⟩,(R (R u117 Z2767 117) u125 125),Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4474 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z809 80),Z5409,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1762 u100 100),Z6686,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4796,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5516,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z402 1),Z4901,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),(R (R Z5671 u100 100) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7312,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3427⟩,⟨⟨Z599,(R Z5267 u127 127),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5861 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7742 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4551 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5433 u91 91),Z873,Z873⟩,⟨Z1824,(R Z6769 u28 28),Z1824,Z1824⟩,(R u117 Z2854 117)⟩,⟨⟨Z293,Z4815,Z293,Z293⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z6957 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u108 Z3107 108)⟩,⟨⟨Z459,(R (R Z4965 u91 91) u127 127),Z459,Z459⟩,⟨(R u57 Z1242 57),(R (R Z5707 u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7396,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3506⟩,⟨⟨(R Z647 u69 69),(R Z5320 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6026,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2610 u116 116),(R Z7774 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4111⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z5454 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1903 117),(R Z6843 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2912⟩,⟨⟨(R u71 Z319 71),Z4836,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),Z5611,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z7011,Z2072,Z2072⟩,(R u126 Z3305 126)⟩,⟨⟨Z487,Z5034,Z487,Z487⟩,⟨Z1322,(R Z5767 u127 127),Z1322,Z1322⟩,⟨Z2404,(R Z7592 u28 28),Z2404,Z2404⟩,Z3647⟩,⟨⟨(R u7 Z719 7),Z5349,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z6202,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z7818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4736 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5488 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1953,(R Z6872 u116 116),Z1953,Z1953⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),Z4860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5644,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7156 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3372⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z5214 u91 91),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1440 84),Z5823,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2486 108),Z7654,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3800⟩,⟨⟨(R u80 Z787 80),Z5376,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1724,(R Z6526 u116 116),Z1724,Z1724⟩,(R Z2688 u20 20),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4495 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5416 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z6729 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z2812 126)⟩,⟨⟨Z268,(R Z4800 u91 91),Z268,Z268⟩,⟨(R Z1046 u53 53),(R Z5526 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R Z4937 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5687 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2234 107),Z7338,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3445⟩,⟨⟨Z624,Z5290,Z624,Z624⟩,⟨Z1560,(R Z5868 u127 127),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7751 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4623,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5438 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z6777 u116 116),Z1831,Z1831⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z297 u69 69),Z4820,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2036,Z6976,Z2036,Z2036⟩,(R u126 Z3201 126)⟩,⟨⟨Z469,(R Z4979 u100 100),Z469,Z469⟩,⟨(R u121 Z1270 121),Z5730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7522 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨Z657,(R (R Z5326 u91 91) u127 127),Z657,Z657⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6054,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R Z7789 u116 116),Z2619,Z2619⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R Z5463 u91 91) u127 127),Z908,Z908⟩,⟨(R u117 Z1914 117),Z6849,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2924⟩,⟨⟨(R u71 Z327 71),(R Z4841 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5616 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z7026,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3319⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨(R Z1339 u94 94),Z5774,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2427 u43 43),Z7597,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R Z5356 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),(R Z7830 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4305⟩⟩,⟨⟨⟨Z141,(R Z4769 u91 91),Z141,Z141⟩,⟨(R u84 Z999 84),(R Z5494 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1962,(R Z6883 u116 116),Z1962,Z1962⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z363 71),Z4881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5651 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z7172 u116 116),Z2145,Z2145⟩,Z3378⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z5233,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5835,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u108 Z2497 108),Z7699,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3854⟩,⟨⟨(R u80 Z795 80),Z5390,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1735,(R Z6546 u28 28),Z1735,Z1735⟩,(R u117 Z2749 117),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4510 u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5423 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z6742,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 Z2818 126)⟩,⟨⟨Z285,(R Z4806 u91 91),Z285,Z285⟩,⟨Z1054,Z5532,Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z6923,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z430 65),Z4950,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5695 u100 100),Z1224,Z1224⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7365,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3489⟩,⟨⟨Z629,Z5305,Z629,Z629⟩,⟨Z1579,Z5962,Z1579,Z1579⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7757 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4067⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4645 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z5444 u91 91) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,Z6813,Z1893,Z1893⟩,Z2885⟩,⟨⟨(R u7 Z305 7),(R Z4825 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5593 u100 100),Z1105,Z1105⟩,⟨Z2047,(R Z6993 u28 28),Z2047,Z2047⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z477,(R Z4996 u100 100),Z477,Z477⟩,⟨(R Z1282 u91 91),Z5740,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,Z7541,Z2336,Z2336⟩,Z3609⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5338,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1641,Z6082,Z1641,Z1641⟩,⟨(R Z2635 u179 179),Z7800,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4699,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R Z5468 u91 91),Z932,Z932⟩,⟨Z1928,Z6857,Z1928,Z1928⟩,Z2928⟩,⟨⟨(R u71 Z331 71),(R Z4846 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7105 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3324⟩,⟨⟨(R Z515 u43 43),Z5195,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5780,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2438 107),Z7605,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5362 u100 100) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1700 65),Z6382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z7846 u116 116),Z2669,Z2669⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4783 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5502 u91 91) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u110 110),Z6888,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),(R Z4888 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5658 u100 100),Z1182,Z1182⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5244,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1484,Z5845,Z1484,Z1484⟩,⟨Z2507,Z7713,Z2507,Z2507⟩,(R Z3915 u91 91)⟩,⟨⟨(R u80 Z799 80),(R Z5396 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1746,(R Z6594 u116 116),Z1746,Z1746⟩,(R u117 Z2761 117),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4535,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5428 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),(R Z6754 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2848 u53 53)⟩,⟨⟨Z289,(R Z4811 u91 91),Z289,Z289⟩,⟨(R u117 Z1067 117),Z5566,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2016 71),Z6927,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,(R (R Z4954 u91 91) u100 100),Z446,Z446⟩,⟨Z1228,(R Z5700 u100 100),Z1228,Z1228⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7383,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3500⟩,⟨⟨Z638,(R Z5314 u91 91),Z638,Z638⟩,⟨(R (R Z1601 u91 91) u127 127),Z5998,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2596,(R (R Z7766 u28 28) u116 116),Z2596,Z2596⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,(R (R Z5449 u91 91) u100 100),Z899,Z899⟩,⟨Z1898,(R Z6839 u28 28),Z1898,Z1898⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z314 7),Z4831,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5605,Z1118,Z1118⟩,⟨Z2055,(R (R Z6999 u28 28) u116 116),Z2055,Z2055⟩,(R u126 Z3301 126)⟩,⟨⟨Z483,Z5013,Z483,Z483⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5750,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7588 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3641⟩,⟨⟨(R u80 Z689 80),Z5344,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1651 80),(R Z6130 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,Z7809,Z2656,Z2656⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z5482 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6864,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z335 7),Z4852,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5637 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z7143 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨(R Z540 u91 91),(R Z5208 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1434 84),(R Z5787 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7616 u116 116),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3754⟩,⟨⟨(R u71 Z748 71),Z5371,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6450,Z1706,Z1706⟩,Z2677,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4789,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R Z5509 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u110 110),Z6892,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z387,(R Z4893 u127 127),Z387,Z387⟩,⟨(R Z1207 u20 20),(R Z5666 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7273,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3417⟩,⟨⟨(R u80 Z589 80),(R Z5256 u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5854,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7734 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4006⟩,⟨⟨(R u80 Z805 80),Z5401,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1758,Z6634,Z1758,Z1758⟩,(R (R u117 Z2769 117) u125 125),Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4490 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z810 80),Z5410,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1763,(R Z6710 u116 116),Z1763,Z1763⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4797,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5518,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6898,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018⟩,⟨⟨(R u65 Z415 65),(R Z4902 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R Z5681 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7322 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3428⟩,⟨⟨Z609,Z5270,Z609,Z609⟩,⟨Z1553,(R Z5862 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7743 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4567,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5435 u91 91),Z882,Z882⟩,⟨Z1825,Z6771,Z1825,Z1825⟩,(R u117 Z2855 117)⟩,⟨⟨(R Z294 u69 69),Z4816,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,(R Z5576 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3116 108)⟩,⟨⟨Z460,Z4966,Z460,Z460⟩,⟨(R u57 Z1245 57),Z5712,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z7491 u28 28),Z2295,Z2295⟩,Z3519⟩,⟨⟨(R Z649 u69 69),(R Z5322 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨Z2611,Z7777,Z2611,Z2611⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4667,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z5459 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1905 117),(R Z6845 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2913⟩,⟨⟨(R u71 Z320 71),(R Z4837 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z5612,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z7016,Z2076,Z2076⟩,(R u126 Z3306 126)⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨Z1328,Z5768,Z1328,Z1328⟩,⟨Z2411,(R Z7594 u28 28),Z2411,Z2411⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5350,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z6226 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z7820,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4745,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u91 91),(R Z5491 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,Z6875,Z1954,Z1954⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5645,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z7161 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u80 Z573 80),(R Z5220 u91 91),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1443 u91 91),Z5825,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7658 u116 116),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3823⟩,⟨⟨(R u80 Z788 80),Z5379,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1726,(R Z6534 u28 28),Z1726,Z1726⟩,(R Z2689 u20 20),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4502 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5417 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6735,Z1788,Z1788⟩,(R u126 Z2813 126)⟩,⟨⟨Z269,(R (R Z4801 u91 91) u100 100),Z269,Z269⟩,⟨(R Z1049 u53 53),(R Z5529 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),Z6919,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),Z4944,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R Z5691 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2235 107),Z7348,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3446⟩,⟨⟨Z625,Z5296,Z625,Z625⟩,⟨Z1563,(R Z5872 u127 127),Z1563,Z1563⟩,⟨Z2560,(R (R Z7752 u28 28) u116 116),Z2560,Z2560⟩,Z4055⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4631,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),(R Z5441 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1834,(R Z6804 u116 116),Z1834,Z1834⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4821,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5586 u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2041,(R Z6980 u116 116),Z2041,Z2041⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,Z4983,Z472,Z472⟩,⟨(R u121 Z1271 121),Z5732,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7526 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5327,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6058,Z1637,Z1637⟩,⟨Z2620,Z7790,Z2620,Z2620⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5465 u91 91),Z909,Z909⟩,⟨(R Z1919 u69 69),Z6851,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z328 71),(R Z4842 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),(R Z7029 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3320⟩,⟨⟨Z492,Z5049,Z492,Z492⟩,⟨(R Z1340 u94 94),Z5776,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2428 107),Z7598,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3665⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5357 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7832 u116 116),Z2665,Z2665⟩,Z4307⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4771,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5497 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z6884,Z1963,Z1963⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z364 71),(R Z4882 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5652 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7217 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u108 Z581 108),(R Z5234 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5837 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7703 u116 116),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3866⟩,⟨⟨(R u80 Z796 80),Z5391,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1738,(R Z6550 u28 28),Z1738,Z1738⟩,(R u117 Z2755 117),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4511 u100 100) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5424 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1802 107),Z6743,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2825⟩,⟨⟨Z286,(R Z4807 u91 91),Z286,Z286⟩,⟨(R u117 Z1056 117),Z5549,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),Z6924,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z431 65),(R Z4951 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5696 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7370,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3491⟩,⟨⟨Z631,Z5310,Z631,Z631⟩,⟨Z1581,Z5974,Z1581,Z1581⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7760 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4647 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R (R Z5446 u91 91) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1894 u53 53),(R Z6816 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2888⟩,⟨⟨(R u7 Z306 7),(R Z4826 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5596 u100 100),Z1108,Z1108⟩,⟨Z2048,(R Z6994 u28 28),Z2048,Z2048⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z478,(R Z5000 u100 100),Z478,Z478⟩,⟨Z1288,Z5741,Z1288,Z1288⟩,⟨Z2339,(R Z7559 u116 116),Z2339,Z2339⟩,Z3613⟩,⟨⟨(R u80 Z679 80),(R Z5339 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1642 80),(R Z6094 u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2651,(R Z7801 u116 116),Z2651,Z2651⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4702,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z5470 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6858,Z1931,Z1931⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z332 71),(R Z4847 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R Z7132 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3326⟩,⟨⟨(R Z518 u43 43),(R Z5196 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1431 84),Z5781,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2440 107),Z7607,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),Z5366,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z6394 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R Z7848 u116 116),Z2671,Z2671⟩,(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4784 u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5506 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u110 110),Z6889,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4889,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1197,(R Z5660 u100 100),Z1197,Z1197⟩,⟨(R u108 Z2177 108),(R Z7263 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3388⟩,⟨⟨Z586,Z5245,Z586,Z586⟩,⟨Z1485,Z5850,Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z7716 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3990 u91 91)⟩,⟨⟨(R u80 Z800 80),Z5397,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1755,Z6602,Z1755,Z1755⟩,(R u117 Z2764 117),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4542,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5429 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z6757,Z1819,Z1819⟩,(R Z2849 u53 53)⟩,⟨⟨Z290,(R (R Z4812 u91 91) u127 127),Z290,Z290⟩,⟨(R Z1070 u69 69),Z5570,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),Z6929,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z452,(R Z4956 u91 91),Z452,Z452⟩,⟨Z1232,(R (R Z5701 u100 100) u127 127),Z1232,Z1232⟩,⟨(R u108 Z2280 108),Z7389,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3501⟩,⟨⟨Z641,(R (R Z5315 u91 91) u100 100),Z641,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),Z6002,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2605,(R (R Z7768 u28 28) u116 116),Z2605,Z2605⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R (R Z5451 u91 91) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z6840 u28 28),Z1899,Z1899⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4832,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5606,Z1121,Z1121⟩,⟨Z2059,Z7001,Z2059,Z2059⟩,(R u126 Z3302 126)⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5751 u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7589 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5345,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u80 Z1652 80),Z6138,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2657,(R Z7810 u116 116),Z2657,Z2657⟩,Z4259⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4723,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5485 u91 91),Z943,Z943⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6866,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z337 7),Z4853,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5640,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z7150 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨Z546,(R Z5209 u91 91),Z546,Z546⟩,⟨(R u84 Z1435 84),(R Z5788 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7641 u116 116),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R Z5372 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z6494 u28 28),Z1712,Z1712⟩,Z2678,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4791,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5511,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z389 1),Z4895,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z5667 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7276 u116 116),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3422⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R (R Z5257 u100 100) u127 127),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5855,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7736 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4010⟩,⟨⟨(R u80 Z806 80),(R Z5402 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1759 u100 100),(R Z6646 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R u117 Z2770 117) u125 125),Z4459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4491 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z5411 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),Z6713,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z247,(R Z4798 u127 127),Z247,Z247⟩,⟨Z1023,Z5519,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6899 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z418 65),(R Z4903 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,(R Z5685 u100 100),Z1217,Z1217⟩,⟨(R u107 Z2226 107),(R Z7333 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3430⟩,⟨⟨Z620,Z5275,Z620,Z620⟩,⟨Z1554,Z5866,Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R Z5436 u91 91),Z884,Z884⟩,⟨Z1828,Z6772,Z1828,Z1828⟩,Z2858⟩,⟨⟨(R Z295 u69 69),Z4818,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,⟨Z2030,Z6965,Z2030,Z2030⟩,(R Z3119 u116 116)⟩,⟨⟨Z462,Z4977,Z462,Z462⟩,⟨(R u57 Z1248 57),Z5714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z7510 u116 116),Z2310,Z2310⟩,Z3524⟩,⟨⟨(R Z651 u69 69),(R Z5324 u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6038,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),(R Z7780 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4671 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z5461 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1909 117),(R (R Z6846 u28 28) u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2914⟩,⟨⟨(R u71 Z321 71),(R Z4838 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5614,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u100 100),Z7024,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3315 u127 127)⟩,⟨⟨Z489,(R Z5041 u127 127),Z489,Z489⟩,⟨(R Z1336 u94 94),Z5772,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u43 43),(R (R Z7595 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R Z5351 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6246,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z7824,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4295⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4749,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),(R Z5492 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1956,(R Z6876 u116 116),Z1956,Z1956⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z361 71),Z4866,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5646 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z7165 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u80 Z577 80),(R (R Z5221 u91 91) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R u80 Z2489 80),(R Z7687 u116 116),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3824⟩,⟨⟨(R u80 Z790 80),Z5380,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1729,(R Z6538 u28 28),Z1729,Z1729⟩,(R Z2691 u20 20),Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4505 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5419 u91 91) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z6739,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u126 Z2815 126)⟩,⟨⟨Z270,(R Z4803 u91 91),Z270,Z270⟩,⟨Z1051,(R Z5530 u100 100),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z427 65),Z4945,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5692 u100 100) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2241 107),Z7350,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3447⟩,⟨⟨Z626,(R Z5297 u127 127),Z626,Z626⟩,⟨Z1566,Z5954,Z1566,Z1566⟩,⟨Z2563,(R Z7753 u28 28),Z2563,Z2563⟩,Z4059⟩⟩,⟨⟨⟨Z35,Z4639,Z35,Z35⟩,⟨Z889,(R (R Z5442 u91 91) u127 127),Z889,Z889⟩,⟨Z1837,(R Z6808 u28 28),Z1837,Z1837⟩,Z2878⟩,⟨⟨(R u7 Z302 7),Z4823,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5588 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2042,(R Z6982 u28 28),Z2042,Z2042⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z473,Z4989,Z473,Z473⟩,⟨(R u121 Z1279 121),Z5736,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7531,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5333,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1638 80),(R Z6062 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2623,(R Z7796 u116 116),Z2623,Z2623⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4687,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5466 u91 91),Z910,Z910⟩,⟨Z1924,(R Z6854 u116 116),Z1924,Z1924⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z329 71),(R Z4843 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u100 100),(R Z7036 u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3322⟩,⟨⟨Z499,Z5054,Z499,Z499⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨Z2429,(R Z7603 u116 116),Z2429,Z2429⟩,Z3666⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5360 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),(R Z6362 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,Z7834,Z2667,Z2667⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4772 u100 100),Z163,Z163⟩,⟨(R u84 Z1002 84),(R (R Z5498 u91 91) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1966,Z6885,Z1966,Z1966⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4886,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5655 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7250 u28 28),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u108 Z582 108),(R Z5235 u100 100),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5841,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7707,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3868⟩,⟨⟨(R u80 Z797 80),Z5394,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1743,(R (R Z6562 u28 28) u116 116),Z1743,Z1743⟩,(R u117 Z2757 117),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5425 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z6745,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2830⟩,⟨⟨Z287,(R Z4808 u91 91),Z287,Z287⟩,⟨(R u117 Z1058 117),(R Z5550 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),Z6925,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z436,(R Z4952 u91 91),Z436,Z436⟩,⟨(R u84 Z1226 84),(R (R Z5697 u100 100) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7372,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3495⟩,⟨⟨Z632,(R Z5312 u127 127),Z632,Z632⟩,⟨Z1582,Z5986,Z1582,Z1582⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7761 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4650,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,(R (R Z5447 u91 91) u100 100),Z895,Z895⟩,⟨(R Z1895 u53 53),Z6832,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2897⟩,⟨⟨(R u7 Z309 7),Z4827,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R (R Z5597 u100 100) u127 127),Z1112,Z1112⟩,⟨Z2052,(R Z6995 u28 28),Z2052,Z2052⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z480,(R (R Z5001 u100 100) u127 127),Z480,Z480⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5745,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7568 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R u80 Z680 80),(R Z5340 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),Z6114,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,Z7803,Z2652,Z2652⟩,Z4247⟩⟩,⟨⟨⟨Z87,Z4703,Z87,Z87⟩,⟨(R Z940 u20 20),(R Z5471 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6860,Z1937,Z1937⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4848 u100 100) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5635,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7137,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3351⟩,⟨⟨(R Z519 u43 43),Z5201,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1432,(R Z5782 u127 127),Z1432,Z1432⟩,⟨(R Z2451 u127 127),(R Z7610 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),Z5367,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6410 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2672,(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4787 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R (R Z5507 u91 91) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u110 110),Z6890,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4891,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1203 u20 20),(R Z5661 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2187 u110 110),Z7265,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390⟩,⟨⟨(R u108 Z587 108),(R Z5246 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1487,(R Z5851 u127 127),Z1487,Z1487⟩,⟨(R u57 Z2515 57),(R Z7732 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3998⟩,⟨⟨(R u80 Z803 80),Z5398,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1756,Z6610,Z1756,Z1756⟩,(R (R u117 Z2766 117) u125 125),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4543,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5430 u91 91) u127 127),Z859,Z859⟩,⟨Z1821,Z6759,Z1821,Z1821⟩,Z2850⟩,⟨⟨Z291,Z4813,Z291,Z291⟩,⟨Z1076,(R Z5571 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6930 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z453,(R Z4958 u91 91),Z453,Z453⟩,⟨Z1235,(R Z5705 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2281 108),(R Z7390 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3503⟩,⟨⟨Z644,(R Z5317 u91 91),Z644,Z644⟩,⟨(R Z1603 u127 127),Z6010,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2607 u116 116),Z7769,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4662,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R (R Z5452 u91 91) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1900 117),(R Z6841 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5609,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2064,Z7003,Z2064,Z2064⟩,(R u126 Z3303 126)⟩,⟨⟨Z485,Z5019,Z485,Z485⟩,⟨Z1316,(R Z5752 u127 127),Z1316,Z1316⟩,⟨(R Z2347 u125 125),(R Z7590 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3644⟩,⟨⟨Z705,Z5346,Z705,Z705⟩,⟨(R Z1654 u94 94),(R Z6162 u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2658,(R Z7815 u116 116),Z2658,Z2658⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4727 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R Z5486 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6867 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z338 7),Z4856,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5641,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7153,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357⟩,⟨⟨Z548,(R (R Z5210 u91 91) u100 100),Z548,Z548⟩,⟨(R u84 Z1437 84),Z5821,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z7647 u28 28),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5374,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,Z6506,Z1718,Z1718⟩,Z2680,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4792,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5514,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5669 u100 100),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7285 u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3424⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z5258,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5856 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4022⟩,⟨⟨(R u80 Z807 80),Z5406,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1760 u100 100),(R Z6666 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u117 Z2771 117) u125 125),Z4463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31479 ok31479)
