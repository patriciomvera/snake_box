import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s33492 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008898684568207400) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 136355146301546) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 8781388844198808289288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207851638955)) (node (node (lf 614411) (lf 1035933476472012864) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1008918473428697164) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 7969759128750899150860) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320616) (lf 1117019159478976612) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 136904298930389) (lf 1044931881579446308) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 10537312397) (lf 105565330604086) (lf 10537312397) (lf 10537312397)) (node (lf 864796144030826654) (lf 1103500667102363686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305049) (lf 7674737355146901635140) (lf 15101305049) (lf 15101305049)) (lf 3473751))) (node (node (node (lf 1335431) (lf 12886040640) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 100062269718582) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (lf 7449960551)) (node (node (lf 112711552835717) (lf 126452897726550) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 8855446078252865290324) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 7969885233938512265236) (lf 132506252353681) (lf 132506252353681)) (lf 16712130791)) (node (node (lf 10537312403) (lf 8265060171711282511912) (lf 10537312403) (lf 10537312403)) (node (lf 4228309031) (lf 1103490769484300296) (lf 4228309031) (lf 4228309031)) (node (lf 999920078253867210) (lf 7969849215037097885734) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559)) (node (node (lf 12819095703) (lf 12885721152) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1103490773108179006) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 8191327255104513048646) (lf 195719848542276) (lf 195719848542276)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 1106020) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 8634031095177303195712) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 8191291192222633558024) (lf 130306155323589) (lf 130306155323589)) (lf 1974385)) (node (node (lf 1187975) (lf 1080992560946429963) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1035951066443415638) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 1044931880639922198) (lf 981901281160872082) (lf 981901281160872082)) (lf 210014640652382)) (node (node (lf 12282224791) (lf 1080956277062664232) (lf 12282224791) (lf 12282224791)) (node (lf 4362526761) (lf 1103503963892465676) (lf 4362526761) (lf 4362526761)) (node (lf 1826911) (lf 1044957170481479718) (lf 1826911) (lf 1826911)) (lf 3227961)) (node (node (lf 1843393) (lf 123159530176596) (lf 1843393) (lf 1843393)) (node (lf 116561924366530) (lf 1103496271471706186) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805324288167) (lf 1071984269159415896) (lf 135805324288167) (lf 135805324288167)) (lf 3408241))) (node (node (node (lf 319495) (lf 100064618528822) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 8634112159970596012096) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (lf 1085498367919587504)) (node (node (lf 3288473613) (lf 9150404801462079504412) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 1053962166686482522) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 1044926383350136858) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 10537361555) (lf 131952938975276) (lf 10537361555) (lf 10537361555)) (node (lf 104465551409306) (lf 1103490770692259866) (lf 104465551409306) (lf 104465551409306)) (node (lf 123160269373598) (lf 1044953872617635888) (lf 123160269373598) (lf 123160269373598)) (lf 3293515)) (node (node (lf 8338730055520019054755) (lf 128657491050586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973270597) (lf 7305577260705321746440) (lf 5973270597) (lf 5973270597)) (lf 1117024664621465768) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 1053934681110429736) (lf 155659) (lf 155659)) (node (lf 127004935774371) (lf 8633941017687197483062) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (lf 1062978719843958954)) (node (node (lf 1663115) (lf 981896874993221643) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1080976068271964236) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 7674737324360576057356) (lf 5436448785) (lf 5436448785)) (lf 2007253)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827363070096) (lf 9150639029324633423974) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136354476007636) (lf 7969885242734605287460) (lf 136354476007636) (lf 136354476007636)) (lf 3326231)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 1103489672254357546) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 8781541999571487998020) (lf 1859683) (lf 1859683)) (lf 3440987))) (node (node (node (lf 1597579) (lf 14228185172) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1008906378800791606) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104516) (lf 7674728314962298044424) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192090855)) (node (node (lf 7527046280383705464964) (lf 1053962166686400523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8634112170965712289876) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 1044953870738587668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 206716307161176)) (node (node (lf 14295408773) (lf 8855392010868080934952) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1103503963624030216) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 7674728331454972461094) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247)) (node (node (lf 15100797085) (lf 136352327729216) (lf 15100797085) (lf 15100797085)) (node (lf 8338874188302428700867) (lf 1103490773510832196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1071984267951456326) (lf 1892455) (lf 1892455)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 15436177510) (lf 10000343173) (lf 10000343173)) (node (lf 792726454291169416) (lf 105559827857472) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132676) (lf 1044957168468213768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792661942320)) (node (node (lf 1302667) (lf 105563585773596) (lf 1302667) (lf 1302667)) (node (lf 62125695688745) (lf 126450683117654) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 8191210135125922136086) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3187075)) (node (node (lf 1237129) (lf 8855491090059883266088) (lf 1237129) (lf 1237129)) (node (lf 171528109342760) (lf 1103490770289606676) (lf 171528109342760) (lf 171528109342760)) (node (lf 6510338135) (lf 8191291210914331230250) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 134705745363024) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941351) (lf 3506545))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 15771984035) (lf 8486457149184428113996) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 5436219409) (lf 981870487385358364) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 9150639022727563657306) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 7674737332057157451802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 14698111123) (lf 9150404810258172526636) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1103478676735262756) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1071984266475061296) (lf 1843297) (lf 1843297)) (lf 3440973)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973270537) (lf 7305586267904576503816) (lf 5973270537) (lf 5973270537)) (lf 136355549880488) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 8855355989767643299894) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 7231916385199915925512) (lf 129207314800843) (lf 129207314800843)) (lf 15906726061)) (node (node (lf 81000833945388945089052676) (lf 1080976068271767563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9150639015030982262860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965201) (lf 8191264172823892541452) (lf 7583965201) (lf 7583965201)) (lf 8121147479)) (node (node (lf 14161207443) (lf 819747496929968168) (lf 14161207443) (lf 14161207443)) (node (lf 1378131176212152338) (lf 1103463281693196296) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1558297154224275482) (lf 1044949473765752868) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277083)) (node (node (lf 6375858207) (lf 128655075131446) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 134705745051690) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1044949475913236548) (lf 6778806307) (lf 6778806307)) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 704523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 1080963973644058678) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 7674737322161552801800) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058031)) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 9150666041026793046100) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 6494001593950499291158) (lf 5839167571) (lf 5839167571)) (lf 136905708437720)) (node (node (lf 47832446984211) (lf 92365688324136) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642742935) (lf 1103466580496564236) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 7969885243834116915238) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 1286289) (lf 123158993305676) (lf 1286289) (lf 1286289)) (node (lf 5704884293) (lf 1103503967650562116) (lf 5704884293) (lf 5704884293)) (node (lf 13208400238163494748198) (lf 1071984268219891786) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 16107044875) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915941000) (lf 8486484164185122619456) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107185)) (node (node (lf 1433735) (lf 119857237147676) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 1080990361923141718) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 7969876227838769135638) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 1777813) (lf 112161729380396) (lf 1777813) (lf 1777813)) (node (lf 12819259563) (lf 1103486372377247766) (lf 12819259563) (lf 12819259563)) (node (lf 6376087631) (lf 7969876242132420296752) (lf 6376087631) (lf 6376087631)) (lf 3342663)) (node (node (lf 11476967587) (lf 819286) (lf 11476967587) (lf 11476967587)) (node (lf 6912925767) (lf 1103512765085892696) (lf 6912925767) (lf 6912925767)) (lf 9076870068535266394278) (lf 3473779))) (node (node (node (lf 9740061023700435124228) (lf 1116992772475125814) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703019) (lf 1008918473160179788) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 7453178237092054122508) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 14026940557) (lf 9150666010240467468316) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 1080987063388242016) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1044953871141240858) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 1946378261) (lf 8633995055385167888428) (lf 1946378261) (lf 1946378261)) (node (lf 11732417495893667069982) (lf 1103500666968145956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 193520556818512) (lf 7969885257028256448574) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 92370051022980) (lf 15435874404) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973352457) (lf 1044917586049024008) (lf 5973352457) (lf 5973352457)) (lf 1630363545429098570) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 12214951990) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8486457137089800208438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478226456714) (lf 1044931879700398088) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1957999)) (node (node (lf 112710479126669) (lf 1053958868151468043) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 116554944135252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 1071984264059142156) (lf 132506252353743) (lf 132506252353743)) (lf 974903)) (node (node (lf 1220629) (lf 9150404808059149271080) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1103475376321282056) (lf 1466531) (lf 1466531)) (node (lf 121510733439131) (lf 7231916401692590342182) (lf 121510733439131) (lf 121510733439131)) (lf 3195173)) (node (node (lf 1826975) (lf 116561118134336) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 1103496269726875696) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 7969903275824812474438) (lf 15504007331) (lf 15504007331)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 8043699256020504772672) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 8781541966586139164680) (lf 130305886871749) (lf 130305886871749)) (lf 1080995317913796782)) (node (node (lf 647199) (lf 126452897726564) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1053962166686400598) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8191102048734865047574) (lf 14295916739) (lf 14295916739)) (lf 2007261)) (node (node (lf 10256777044239291965446) (lf 8486511172588747358248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220161190) (lf 1103489670241091596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 1044949473899970598) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 15100780689) (lf 131955086458956) (lf 15100780689) (lf 15100780689)) (node (lf 55531042086981) (lf 1103500669249847366) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 1044957173300052048) (lf 135805726957799) (lf 135805726957799)) (lf 3506539))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 8486511185782886891584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (lf 132507057856721)) (node (node (lf 1695919) (lf 128653330300956) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 8486511200076538052698) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 8191291199919214952470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 123156845821996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752142506) (lf 1103500666028621846) (lf 12752142506) (lf 12752142506)) (node (lf 105784551419033653416149022) (lf 8781541988576371720240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 12013854883) (lf 16643981398) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 7305541231908302716936) (lf 126457193447558) (lf 126457193447558)) (lf 132506789404841) (lf 3408249))) (node (node (node (lf 1138699) (lf 105562176667712) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 8265123241897275113548) (lf 3020251149) (lf 3020251149)) (node (lf 14966972615) (lf 8191093036038052151308) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 1450129) (lf 105564391079976) (lf 1450129) (lf 1450129)) (node (lf 132504104607913) (lf 9150639026026098540640) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 1044926384021225508) (lf 6510288981) (lf 6510288981)) (lf 3195157)) (node (node (lf 10537361549) (lf 1116987273641639980) (lf 10537361549) (lf 10537361549)) (node (lf 106115691372719) (lf 1103486373450989606) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321437) (lf 8191291221909447508030) (lf 15101321437) (lf 15101321437)) (lf 3490133)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477229061658411016) (lf 6125057697579801018376) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 131407546245347) (lf 11275427880))))) (node (node (node (node (node (lf 155653) (lf 92368037249064) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 136355548954736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 6494001586253917896712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071986469458690250)) (node (node (lf 1155211) (lf 1053947873035026443) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 9150593979034708475980) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965263) (lf 7969786150348663422988) (lf 7583965263) (lf 7583965263)) (lf 1728691)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 1080992560946430052) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101272277) (lf 7969876235535350530084) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 990878240020267148) (lf 112162400469046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1103503965637296166) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 7969885260326791331908) (lf 15101305041) (lf 15101305041)) (lf 3490135))) (node (node (node (lf 1597575) (lf 13690830855) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1080963973643943990) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 7969849198544423469064) (lf 44535388921869) (lf 44535388921869)) (lf 61030076833839)) (node (node (lf 112711552966797) (lf 128649974693899) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 9150593983432754987092) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 8191291198819703324692) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712130743)) (node (node (lf 14295408787) (lf 918826689671823400) (lf 14295408787) (lf 14295408787)) (node (lf 4228309015) (lf 1103492968507588616) (lf 4228309015) (lf 4228309015)) (node (lf 999920078253867162) (lf 8191210143922015158310) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103500668712976446) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 1044953874094030918) (lf 195719848542244) (lf 195719848542244)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 819211) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 8855392024062220468288) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 1044949471886704648) (lf 114912724033677) (lf 114912724033677)) (lf 62129856716849)) (node (node (lf 1302673) (lf 92369446043676) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1053965465221333078) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8781442895090918227990) (lf 1744981) (lf 1744981)) (lf 210014640652350)) (node (node (lf 819742003734659206) (lf 1116985074618499112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120705079) (lf 134705744805900) (lf 8120705079) (lf 8120705079)) (node (lf 53332690034775) (lf 1071984265803972646) (lf 53332690034775) (lf 53332690034775)) (lf 3277113)) (node (node (lf 15101075601) (lf 14227898452) (lf 15101075601) (lf 15101075601)) (node (lf 954875284410613892) (lf 134705745313866) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 1071984269562069086) (lf 128108608413863) (lf 128108608413863)) (lf 3441009))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 581639) (lf 581639)) (node (lf 15772000427) (lf 8855473088855513284672) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (lf 1085498367919390896)) (node (node (lf 5435957261) (lf 9150503880653881835548) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1080983764853358682) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 7674611231267590848538) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 532525) (lf 1103500666297057306) (lf 532525) (lf 532525)) (node (lf 1008928926708908190) (lf 8781623053369664536624) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 1351717) (lf 131956025983066) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 6124994647185017716744) (lf 4765294601) (lf 4765294601)) (lf 131957033582760) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 1080956278606266408) (lf 286731) (lf 286731)) (node (lf 100617059377319) (lf 8855301946572114755638) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243971) (lf 7969741112153366380552) (lf 129206375243971) (lf 129206375243971)) (lf 1071985919098699946)) (node (node (lf 1155085) (lf 1008918473160097803) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 1117004865827799116) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 7969885229540465754124) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150666050922397696102) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8191246171619522560036) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 532529) (lf 1103490771766001706) (lf 532529) (lf 532529)) (node (lf 6913040483) (lf 7969903274725300846660) (lf 6913040483) (lf 6913040483)) (lf 3473755))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 8486511180285328752694) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 7969876220142187741192) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507192090831)) (node (node (lf 7527046286980976582794) (lf 1080983764853276683) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8855473099850629562452) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 1071984264596013076) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136905775456473)) (node (node (lf 117108525670533) (lf 9150539916047970631720) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 134705744773128) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 7969876236634862157862) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 1581215) (lf 116561923440716) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 1103492972534120516) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8191291228506517274698) (lf 61029808136231) (lf 61029808136231)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 15704580202) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957412) (lf 1080969471202082880) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 1071984263790706696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657386792661942320)) (node (node (lf 1433739) (lf 112160655638556) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 128649974808662) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531270608053633044) (lf 1044939577221431318) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 1777815) (lf 9150638995239772962856) (lf 1777815) (lf 1777815)) (node (lf 171531867521078) (lf 1103496267847827476) (lf 171531867521078) (lf 171531867521078)) (node (lf 53332690001951) (lf 1044957170749915178) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366468) (lf 1103512764549021776) (lf 116561924366468) (lf 116561924366468)) (lf 131407143297191) (lf 3359091))) (node (node (node (lf 1630343) (lf 1053942375476805643) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 8855392030659290234956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (lf 974931)) (node (node (lf 9731940489) (lf 9150593952646429409308) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766697) (lf 9150666044325327929434) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777753) (lf 7969885237237047148570) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 8043492070650799079562) (lf 7822338316140471222316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592311) (lf 1103489671851704356) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 7305793463174249873470) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 95119098552453) (lf 128657893703776) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352517) (lf 7674521149379438624776) (lf 5973352517) (lf 5973352517)) (lf 1925227) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328825388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 9150503894947532996662) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 7305703361494888349704) (lf 129207314768067) (lf 129207314768067)) (lf 16175177933)) (node (node (lf 81000834017446539126980612) (lf 116554004594699) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 9150666036628746534988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 8191291194421656813580) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147447)) (node (node (lf 12013756563) (lf 8264961092519480180776) (lf 12013756563) (lf 12013756563)) (node (lf 1499315) (lf 1103464381204840456) (lf 1499315) (lf 1499315)) (node (lf 1558297154224209946) (lf 1044953871812329508) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293467)) (node (node (lf 1302683) (lf 131953610063926) (lf 1302683) (lf 1302683)) (node (lf 5033730115) (lf 1103512761998884906) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191327254005001420868) (lf 7181492323) (lf 7181492323)) (lf 3375457))) (node (node (node (lf 1089541) (lf 1138774) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 8855473083357955145782) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301387) (lf 7969885227341442498568) (lf 121510062301387) (lf 121510062301387)) (lf 131407411994831)) (node (node (lf 385041) (lf 1053965465221333003) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1008926169741606998) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7305658333195195957270) (lf 6107603027) (lf 6107603027)) (lf 1121531563521933528)) (node (node (lf 10256632915856606773254) (lf 1080956277062549544) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 1103472078054785036) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 8191246172719034187814) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 1581213) (lf 13691027532) (lf 1581213) (lf 1581213)) (node (lf 6778626117) (lf 134705745264708) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012120989734) (lf 8191327260602071187536) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 16643981319) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8855419045659984740416) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 6124985642184786214924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192074449)) (node (node (lf 1695879) (lf 123155772080156) (lf 1695879) (lf 1695879)) (node (lf 62125695639569) (lf 1117021358502264918) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330671253) (lf 7674737329858134196246) (lf 121510330671253) (lf 121510330671253)) (lf 3285391)) (node (node (lf 1777801) (lf 116559775957036) (lf 1777801) (lf 1777801)) (node (lf 12819259547) (lf 1103489670912180246) (lf 12819259547) (lf 12819259547)) (node (lf 6376087583) (lf 7674737344151785357360) (lf 6376087583) (lf 6376087583)) (lf 3408201)) (node (node (lf 12013838499) (lf 15435874390) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 134705745477726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076843046387410583718) (lf 3506547))) (node (node (node (lf 11342520453) (lf 918839882200645643) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131661) (lf 112156897624140) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 7674539165976971395084) (lf 13893198023) (lf 13893198023)) (lf 2007267)) (node (node (lf 1187977) (lf 94569274638376) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 1117015860944076896) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288983) (lf 6494001601647080685604) (lf 6510288983) (lf 6510288983)) (lf 3260687)) (node (node (lf 1946378253) (lf 9150503889449974857772) (lf 1946378253) (lf 1946378253)) (node (lf 12953575607) (lf 134705745002532) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 8191246185913173721150) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391829)) (node (node (lf 94569074278532) (lf 15704342628) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658427460) (lf 7305604282303086018568) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 1630363545429098538) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 8855392018564662329398) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634058123378647646346) (lf 8781442887394336833544) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856929895)) (node (node (lf 112711552868493) (lf 1080980467862077524) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1080980466318360660) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1044926382947483668) (lf 132506252353741) (lf 132506252353741)) (lf 7986798679)) (node (node (lf 1243008891726479364) (lf 8043645199630836695080) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1466515) (lf 1103478674856214536) (lf 1466515) (lf 1466515)) (node (lf 121510733373595) (lf 8191147093527231856678) (lf 121510733373595) (lf 121510733373595)) (lf 3260709)) (node (node (lf 10671579287) (lf 12885606464) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1103500667773452336) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7969930297422576746566) (lf 15772442819) (lf 15772442819)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 918839883811356736) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 7969903241739952013320) (lf 112713566560397) (lf 112713566560397)) (lf 1080995317913600174)) (node (node (lf 647215) (lf 131950455947364) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1080983764853276758) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1044926383081701398) (lf 14295916691) (lf 14295916691)) (lf 1941725)) (node (node (lf 84023517546408279781031942) (lf 9150593959243499175976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 1103490769752735756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 8191327237512327004198) (lf 14832803997) (lf 14832803997)) (lf 3309875)) (node (node (lf 15101075613) (lf 136353133035596) (lf 15101075613) (lf 15101075613)) (node (lf 55531042021381) (lf 1103503967784779846) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 8781650092559614853200) (lf 131407277777095) (lf 131407277777095)) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 918834384642424843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 9150593972437638709312) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (lf 132507057660081)) (node (node (lf 7600842271574581133446) (lf 131951865233436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 8634085152666482901082) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002017000365523092) (lf 8191327228716233981974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 11543543852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752142490) (lf 1103503964563554326) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195727) (lf 7969930285327948841008) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250566) (lf 7674476113383164837896) (lf 126457663250566) (lf 126457663250566)) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 106507) (lf 1008911878707740736) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 8634058123372137234508) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 1044925282898968588) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 1712273) (lf 112161460944936) (lf 1712273) (lf 1712273)) (node (lf 132503030800529) (lf 9150666047623862812768) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769429) (lf 7969759141945038684196) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 14832345243) (lf 9150593961442522431532) (lf 14832345243) (lf 14832345243)) (node (lf 106115691372703) (lf 1103489671985922086) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179345) (lf 8191327250706466537534) (lf 123710025179345) (lf 123710025179345)) (lf 3359063)) (node (node (lf 88858040197222780681601030) (lf 131956831289446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 6493992579054663139336) (lf 1663051) (lf 1663051)) (lf 131407411962059) (lf 819747500218302504))))) (node (node (node (node (node (lf 286725) (lf 1035920282332479528) (lf 286725) (lf 286725)) (node (lf 96218610196643) (lf 864791190724673590) (lf 96218610196643) (lf 96218610196643)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458690218)) (node (node (lf 1269899) (lf 1080969472745799744) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 1035940071327170636) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 7453340366678639755276) (lf 6510223437) (lf 6510223437)) (lf 1108019663920054450)) (node (node (lf 1812127763) (lf 11275108392) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1117021358502264932) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885013) (lf 8191237164420267802660) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 134705745018918) (lf 532543) (lf 532543)) (node (lf 15101272273) (lf 8191246189211708604484) (lf 15101272273) (lf 15101272273)) (lf 3359067))) (node (node (node (lf 1204363) (lf 13690830859) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1116992771199778870) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1044939576281907208) (lf 42336231399437) (lf 42336231399437)) (lf 7449960527)) (node (node (lf 6346382602072256233604) (lf 131950455947350) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1080980466318475348) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1044949472692011028) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781943)) (node (node (lf 10537312389) (lf 8043735271623384268840) (lf 10537312389) (lf 10537312389)) (node (lf 3691307031) (lf 1103496267042521096) (lf 3691307031) (lf 3691307031)) (node (lf 999920078253801626) (lf 1044939578295173158) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 134705745215550) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 8781623065464292442182) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 1138788) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 981890277923536960) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 8191327221019652587528) (lf 121510062301325) (lf 121510062301325)) (lf 202317723713616)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 1080987063388209238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 7305766419586253045782) (lf 48933972254741) (lf 48933972254741)) (lf 210014640521278)) (node (node (lf 1237141) (lf 8634112146776456478760) (lf 1237141) (lf 1237141)) (node (lf 8120623145) (lf 1103512759985618956) (lf 8120623145) (lf 8120623145)) (node (lf 6510338139) (lf 7969786166841337839658) (lf 6510338139) (lf 6510338139)) (lf 3162431)) (node (node (lf 1008911880251736208) (lf 126458065109076) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 112163408068740) (lf 1103500669920936016) (lf 112163408068740) (lf 112163408068740)) (lf 131407143526567) (lf 3457393))) (node (node (node (lf 1122439) (lf 1008906378532012043) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 954875276960628812) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (lf 1085498367650955440)) (node (node (lf 3288473609) (lf 85768618557468) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783081) (lf 8634112174264247173210) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 7674701303260138422298) (lf 52232641372183) (lf 52232641372183)) (lf 3178765)) (node (node (lf 14698127515) (lf 819749696892747820) (lf 14698127515) (lf 14698127515)) (node (lf 532509) (lf 134705744920602) (lf 532509) (lf 532509)) (node (lf 123160269275294) (lf 1044957171152568368) (lf 123160269275294) (lf 123160269275294)) (lf 3375437)) (node (node (lf 55528357437477) (lf 136354072559706) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352519) (lf 6493929528659879837704) (lf 5973352519) (lf 5973352519)) (lf 136355080093864) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 11543830572) (lf 548875) (lf 548875)) (node (lf 127005338443943) (lf 918834386253217846) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 8191102041038283653128) (lf 129207314784459) (lf 129207314784459)) (lf 16175177963)) (node (node (lf 42334217805837) (lf 112156897542155) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8634112166567665778764) (lf 130304007577741) (lf 130304007577741)) (node (lf 7584096337) (lf 8191246158425383026700) (lf 7584096337) (lf 7584096337)) (lf 991351)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 9150666053121420951658) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1044943976207532068) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 4228112407) (lf 12214632502) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 1103496269324222506) (lf 12953575601) (lf 12953575601)) (node (lf 7181475939) (lf 7969930296323065118788) (lf 7181475939) (lf 7181475939)) (lf 3490139))) (node (node (node (lf 1597587) (lf 14228217940) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 8855446061760190873654) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 8191237149027105013768) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192090799)) (node (node (lf 7527046286980775231620) (lf 123154362826848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 9150621005030519259220) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898653840) (lf 7231862349700968775702) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1121531563521933528)) (node (node (lf 954848892909928580) (lf 981877083784003624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1103512759717183496) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 1044942876830105638) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 1843359) (lf 13690912844) (lf 1843359) (lf 1843359)) (node (lf 6778560579) (lf 1103496271069052996) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219142) (lf 1044953874362466378) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615))) (node (node (node (lf 13221568645) (lf 15704342539) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 8265123235300205346880) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 202317723467824)) (node (node (lf 1695883) (lf 116558702215196) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 131948912345174) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522401300) (lf 7305793441184017317910) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3219847)) (node (node (lf 14563860617) (lf 100067101294636) (lf 14563860617) (lf 14563860617)) (node (lf 1405189058732671016) (lf 1103500665894404116) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6510338079) (lf 7305793455477668479024) (lf 6510338079) (lf 6510338079)) (lf 3227975)) (node (node (lf 2886000675) (lf 14630469718) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1103503968992739416) (lf 1630279) (lf 1630279)) (lf 135805189808295) (lf 3391859))) (node (node (node (lf 1122313) (lf 1080963975187660854) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7231817308207136849932) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 1187981) (lf 1035913683048103964) (lf 1187981) (lf 1187981)) (node (lf 97318390276241) (lf 1035951066443448416) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348821) (lf 7674755346455666966554) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 1286173) (lf 918828887755554860) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 1103490771363348516) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 7969876249829001691198) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125)) (node (node (lf 94569275629730) (lf 131956428636256) (lf 94569275629730) (lf 94569275629730)) (node (lf 5436383241) (lf 7969669054559328321544) (lf 5436383241) (lf 5436383241)) (lf 61030076801099) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 12214919222) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 954863182332723254) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043708269824413548682) (lf 7674638242969750470664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175177901)) (node (node (lf 112709673787525) (lf 1008922873824018516) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 981901273039814740) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573325) (lf 1044949472155140108) (lf 123709085573325) (lf 123709085573325)) (lf 974951)) (node (node (lf 14161240211) (lf 8486322021404397453352) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1103472077786349576) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1044957170347261988) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326235)) (node (node (lf 1302679) (lf 136351656640566) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 1103489672657010736) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1044953873959813188) (lf 15772475619) (lf 15772475619)) (lf 3408225))) (node (node (node (lf 872488965) (lf 14630469643) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 9150639002936354357302) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 8191246156226359771144) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799)) (node (node (lf 647185) (lf 1080987063388209163) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 119853479051350) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7674593214670058078230) (lf 6107619411) (lf 6107619411)) (lf 136905574121688)) (node (node (lf 10256777031044682629126) (lf 8265123222106065813544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 1103473177566429196) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 1044943976341749798) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 1843357) (lf 126457528238156) (lf 1843357) (lf 1843357)) (node (lf 6778691653) (lf 1103512763743715396) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643271) (lf 1044953874765119568) (lf 128108608643271) (lf 128108608643271)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 9150566950839874437184) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (lf 132507192074417)) (node (node (lf 1433759) (lf 10469802012) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1117024657037197398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 7969885235038023893014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 118757323341960) (lf 11543429164) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819194011) (lf 1103490770423824406) (lf 12819194011) (lf 12819194011)) (node (lf 6376054863) (lf 7969885249331675054128) (lf 6376054863) (lf 6376054863)) (lf 3457353)) (node (node (lf 15235063971) (lf 15704342614) (lf 15235063971) (lf 15235063971)) (node (lf 113263053914246) (lf 134706148212846) (lf 113263053914246) (lf 113263053914246)) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 11342585993) (lf 954868683179196480) (lf 11342585993) (lf 11342585993)) (node (lf 3020251173) (lf 1080976068271849548) (lf 3020251173) (lf 3020251173)) (node (lf 14966972619) (lf 7231862344203410636812) (lf 14966972619) (lf 14966972619)) (lf 2007251)) (node (node (lf 11879456905) (lf 774711500656181288) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8855473106447699329120) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 7231871364596804927524) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 1946329101) (lf 981879282807259180) (lf 1946329101) (lf 1946329101)) (node (lf 12953575599) (lf 1103512761596231716) (lf 12953575599) (lf 12953575599)) (node (lf 193520556769360) (lf 8781541996272953114686) (lf 193520556769360) (lf 193520556769360)) (lf 3424597)) (node (node (lf 94569275629700) (lf 16107044964) (lf 94569275629700) (lf 94569275629700)) (node (lf 1477229060987322376) (lf 7674539163777948139528) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 1630363545428901930) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 981884780365398070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 7231979435594699227144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584211051)) (node (node (lf 95118293049477) (lf 123154362794070) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1117009263874195540) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 7305793440084505690132) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647)) (node (node (lf 10182981046450943836164) (lf 7822338313941447966760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1103486371437723656) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1044931881713664038) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 134705745100848) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 8191291226307494019142) (lf 15772442787) (lf 15772442787)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 9150503900445091135552) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849485) (lf 8191264170624869285896) (lf 121509793849485) (lf 121509793849485)) (lf 1080995317645164718)) (node (node (lf 81605370723245044590002182) (lf 131948912345099) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1117012562409111638) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7305703369191469744150) (lf 14698569923) (lf 14698569923)) (lf 16376496348)) (node (node (lf 10671546515) (lf 1035920280117870632) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 1103496267310956556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 1044953871946547238) (lf 14832738461) (lf 14832738461)) (lf 3178809)) (node (node (lf 1581201) (lf 14227783764) (lf 1581201) (lf 1581201)) (node (lf 117111747289283) (lf 134705745281094) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1071984268622544976) (lf 131407277777063) (lf 131407277777063)) (lf 3309935))) (node (node (node (lf 73735) (lf 954863185621057590) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 1035933474257403968) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (lf 132506789224625)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 8855446081551400173658) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834291348) (lf 1044953870872805398) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 10404368998033136959498) (lf 126455380754476) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752076954) (lf 134705744887830) (lf 12752076954) (lf 12752076954)) (node (lf 123160269373646) (lf 1044949474571059248) (lf 123160269373646) (lf 123160269373646)) (lf 3244363)) (node (node (lf 12013887651) (lf 14630551642) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 7969624018563054534664) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 221195) (lf 1008911876090232843) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8855419052257054507084) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1044926382410612748) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 14027202705) (lf 116559507521576) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607889) (lf 1053968763756265572) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 7969786163542802956324) (lf 8120901717) (lf 8120901717)) (lf 3277077)) (node (node (lf 86322065875085) (lf 1035922479141126188) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 1103490771497566246) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 1044953873557159998) (lf 15101321433) (lf 15101321433)) (lf 3408215)) (node (node (lf 88859811084653856798556166) (lf 136354877866086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 8191093033839028895752) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962027) (lf 954855489039663144))))) (node (node (node (node (node (lf 548871) (lf 1035920282600914984) (lf 548871) (lf 548871)) (node (lf 100616656707747) (lf 8486367065097252634678) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509478091) (lf 7305658325498614562824) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458493610)) (node (node (lf 1400971) (lf 1080969471201902603) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1053954470105088076) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 7969876222341210996748) (lf 7583965261) (lf 7583965261)) (lf 2040053)) (node (node (lf 3422773267) (lf 126455112319016) (lf 3422773267) (lf 3422773267)) (node (lf 8855301943827497287824) (lf 1117024657037197412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950553) (lf 1044942876695887908) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 2080595991) (lf 12214517814) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 1103512761730449446) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 1044943978355015748) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391835))) (node (node (node (lf 1335435) (lf 14227767303) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 9150566945342316298294) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 7305793433487435923464) (lf 44535388872717) (lf 44535388872717)) (lf 110620845065368920025317422)) (node (node (lf 7526974222789667537028) (lf 1008926169741606923) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1117009263874310228) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 8191327227616722354196) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2039929)) (node (node (lf 14295474325) (lf 954855486690852904) (lf 14295474325) (lf 14295474325)) (node (lf 7986405399) (lf 1103500665089097736) (lf 7986405399) (lf 7986405399)) (node (lf 990912328639266970) (lf 7305793449980110340134) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863)) (node (node (lf 1302685) (lf 131954281152576) (lf 1302685) (lf 1302685)) (node (lf 15235375299) (lf 1103512763341062206) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 1044957172628963398) (lf 195719848296484) (lf 195719848296484)) (lf 3506533))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 1008911876090413120) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 1044953869933281288) (lf 121509793800333) (lf 121509793800333)) (lf 202317723713584)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1117015860944044118) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 7969849206241004863510) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 210014103650366)) (node (node (lf 10134659209) (lf 8855473075661373751336) (lf 10134659209) (lf 10134659209)) (node (lf 8120705065) (lf 1103489670777962516) (lf 8120705065) (lf 8120705065)) (node (lf 53332690001999) (lf 7969885246033140170794) (lf 53332690001999) (lf 53332690001999)) (lf 3309887)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 1103503968455868496) (lf 116561454579844) (lf 116561454579844)) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 1237127) (lf 100064618643510) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 8265096220299510841420) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 1044916486805815308) (lf 7449731143) (lf 7449731143)) (lf 1085497268139327664)) (node (node (lf 5435957257) (lf 1116978477548617756) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849705) (lf 8855491117547673960538) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151174) (lf 7969876230037792391194) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 14698143899) (lf 8633895976193365557292) (lf 14698143899) (lf 14698143899)) (node (lf 368669) (lf 1103473179177041956) (lf 368669) (lf 368669)) (node (lf 122610177917086) (lf 8781650074967428808752) (lf 122610177917086) (lf 122610177917086)) (lf 3391821)) (node (node (lf 10773096719422698307588) (lf 15033204832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436399625) (lf 7231799291609604079624) (lf 5436399625) (lf 5436399625)) (lf 1117024664621465768) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 8486421108292781178934) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439491) (lf 1044926382142177288) (lf 120410416439491) (lf 120410416439491)) (lf 15906726093)) (node (node (lf 80999653353768227677749252) (lf 1053954470104891403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 8855473095452583051340) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 7674755338759085572108) (lf 6510223377) (lf 6510223377)) (lf 8121147495)) (node (node (lf 12013723795) (lf 7084369471799921393704) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 1103458883646619656) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224275530) (lf 7969903257133114802212) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 1103500667370799146) (lf 12953567408) (lf 12953567408)) (node (lf 6778806339) (lf 8191291225207982391364) (lf 6778806339) (lf 6778806339)) (lf 3318163))) (node (node (node (lf 1597603) (lf 1106006) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1035927976699265078) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 1044942874816839688) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507192058063)) (node (node (lf 139271) (lf 123152013983755) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 8855491114249139077204) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1044925283570057238) (lf 1728595) (lf 1728595)) (lf 136905708437736)) (node (node (lf 1237015) (lf 1008898681950879784) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1103463281961631756) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 7674737338654227218470) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 15101075615) (lf 119860458373196) (lf 15101075615) (lf 15101075615)) (node (lf 55531042021443) (lf 1103500669115629636) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 1044957172897398858) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 16107233392) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957384) (lf 981890278594658368) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107241)) (node (node (lf 1302663) (lf 10469687324) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 136347495727190) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 7674728322658879438870) (lf 121510599237829) (lf 121510599237829)) (lf 3252619)) (node (node (lf 1220745) (lf 105564659515436) (lf 1220745) (lf 1220745)) (node (lf 171531867521064) (lf 1103473178237517846) (lf 171531867521064) (lf 171531867521064)) (node (lf 6376087639) (lf 7674728336952530599984) (lf 6376087639) (lf 6376087639)) (lf 3260743)) (node (node (lf 11208532131) (lf 15033172054) (lf 11208532131) (lf 11208532131)) (node (lf 5839052867) (lf 134705745428568) (lf 5839052867) (lf 5839052867)) (lf 9076870068535266394310) (lf 3424627))) (node (node (node (lf 2751602697) (lf 1080963973643681803) (lf 2751602697) (lf 2751602697)) (node (lf 26941055131685) (lf 981896874993303628) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7305604284502109274124) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 11879456909) (lf 9150620974244193681436) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833321) (lf 1053965465221365856) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973401685) (lf 8191291202118238208026) (lf 5973401685) (lf 5973401685)) (lf 3211535)) (node (node (lf 15944730714125) (lf 918828888695078956) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 1103496268921569316) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 7674737351848366751806) (lf 193520556818520) (lf 193520556818520)) (lf 3342673)) (node (node (lf 774711505958748292) (lf 136354475212896) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973254153) (lf 8191029983444245594120) (lf 5973254153) (lf 5973254153)) (lf 61030076604459) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 12214255627) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 954863183272247350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634004080183119200394) (lf 8191147077034557440008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301)) (node (node (lf 95118293082253) (lf 1035944471588290644) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 1008922871206690900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595533) (lf 1044953870201716748) (lf 132505178595533) (lf 132505178595533)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 8633895973994342301736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1103473177297993736) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 1071984265669754916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178789)) (node (node (lf 1564831) (lf 112163071557696) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1103490772168654896) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 8781623064364780814404) (lf 15504007363) (lf 15504007363)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 14630871130) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 9150666024534118629430) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849541) (lf 1044943974328483848) (lf 121509793849541) (lf 121509793849541)) (lf 1080995317913796814)) (node (node (lf 385055) (lf 1117015860944044043) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1035947767908483158) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 7969741119849947774998) (lf 14698586323) (lf 14698586323)) (lf 2007277)) (node (node (lf 10256777044238822162438) (lf 1008898682219397160) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855784546461073558) (lf 1103486371706159116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 8191291208715307974694) (lf 15101304989) (lf 15101304989)) (lf 3244337)) (node (node (lf 12953297041) (lf 128656551526476) (lf 12953297041) (lf 12953297041)) (node (lf 6778560517) (lf 1103496271203270726) (lf 6778560517) (lf 6778560517)) (node (lf 128108608643239) (lf 8781623070961850581072) (lf 128108608643239) (lf 128108608643239)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1008911876358930496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 6493920523659648335884) (lf 5436465227) (lf 5436465227)) (lf 132507191877809)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191848) (lf 1008926170010091610) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9003002018649834406036) (lf 8191246163922941165590) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3318163)) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 1103496267982045206) (lf 12013887643) (lf 12013887643)) (node (lf 6376054815) (lf 8191246178216592326704) (lf 6376054815) (lf 6376054815)) (lf 3490121)) (node (node (lf 11476983971) (lf 16107044950) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 5460866824533992112136) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905372803303) (lf 3375481))) (node (node (node (lf 756683911430455428) (lf 954868679756480523) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 1117004865827684428) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 7969732107153134878732) (lf 16040714443) (lf 16040714443)) (lf 2007219)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (node (lf 106114751733905) (lf 9150621011627589025888) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901719) (lf 7969741127546529169444) (lf 8120901719) (lf 8120901719)) (lf 3326223)) (node (node (lf 10537361557) (lf 94564711579692) (lf 10537361557) (lf 10537361557)) (node (lf 12953575583) (lf 1103478676869480486) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212113) (lf 7969930293024530235454) (lf 123710025212113) (lf 123710025212113)) (lf 3473749)) (node (node (lf 1368103) (lf 16643981412) (lf 1368103) (lf 1368103)) (node (lf 1477229061658427400) (lf 7969687068957837836296) (lf 1477229061658427400) (lf 1477229061658427400)) (lf 1630361895557480490) (lf 10469212171)))) (node (node (node (node (lf 1204359) (lf 12885426187) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008906378532274230) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7305766411889671651336) (lf 1679437) (lf 1679437)) (lf 7584211047)) (node (node (lf 112710479093893) (lf 123151745466379) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 1008922871475208276) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 7969876226739257507860) (lf 132505178579089) (lf 132505178579089)) (lf 7986667575)) (node (node (lf 1243039678521843716) (lf 918826688732299304) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 3691405335) (lf 1103489669972656136) (lf 3691405335) (lf 3691405335)) (node (lf 122610245001371) (lf 7305766428382346068006) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1103512762401538096) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 1044949476047454278) (lf 55531981545509) (lf 55531981545509)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 819207) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 954868680830386240) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301381) (lf 7969930263337716285448) (lf 121510062301381) (lf 121510062301381)) (lf 1076488969238724782)) (node (node (lf 1187979) (lf 1080990363466727526) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 123152013983830) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8191147084731138834454) (lf 14698569875) (lf 14698569875)) (lf 7449862207)) (node (node (lf 12282159251) (lf 1053934678895788072) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 1103500665357533196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8265136760400524181660) (lf 8781623047872106397734) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211577)) (node (node (lf 1843345) (lf 119860995244116) (lf 1843345) (lf 1843345)) (node (lf 117111747289221) (lf 1103512763877933126) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288199) (lf 1044957173836922968) (lf 135805324288199) (lf 135805324288199)) (lf 3375473))) (node (node (node (lf 188423) (lf 954863182198259723) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1080969471202197568) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (lf 1085498367919587536)) (node (node (lf 1140957193) (lf 8633895967397272535068) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526761) (lf 9150593986731289870426) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 1071984264730230806) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 10671595675) (lf 128654404042796) (lf 10671595675) (lf 10671595675)) (node (lf 11946770586) (lf 1103489671180615706) (lf 11946770586) (lf 11946770586)) (node (lf 1008928926708908190) (lf 8191327243009885143088) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260747)) (node (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (node (lf 5436399685) (lf 7231790284410349322248) (lf 5436399685) (lf 5436399685)) (lf 136355549880550) (lf 3473785))) (node (node (node (lf 352267) (lf 105562176782400) (lf 352267) (lf 352267)) (node (lf 3020201997) (lf 9150566957436944203852) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297862) (lf 7453250294686092181516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795)) (node (node (lf 1204243) (lf 11274993704) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 1080990361923141732) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967257) (lf 8191147092427720228900) (lf 8120967257) (lf 8120967257)) (lf 3162391)) (node (node (lf 121506572230797) (lf 9150666019036560490540) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 1103496269055787046) (lf 12819292319) (lf 12819292319)) (node (lf 15101321425) (lf 8781623061066245931070) (lf 15101321425) (lf 15101321425)) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 131957099724906) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1044925282630533128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411765419) (lf 92368037134376))))))
set_option maxRecDepth 524288 in
private def p33492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c35746b38d0e1aca550c085154105ae042816a87b301ac1ec43db80d60f6a356c6a10d5938561cf8e149e3b03dc6fd4dd180d23742395c72b04ad3c6e2cd80309d4b183c35e475f81ca1d7a396cea50e593c6630b84489e2f00bc0f94f158b0a12aa1eec06b07b93b7e1148ede9e2703ec25347478f1e1d1a393c3250e4d25d62a489748ec71d243b1470b8dca1f8c3854f11805a00641e34e9582023a52787c0f500ef019403b4f0d821600c2120c04b04813c2e0ca80da9e1304fc08b4f078186031c2b34f05857a18fa379c0470bb201da05ec6f301793c0e07e846d01b53c0607e846f01b53ac675880929dff19742f146fd8f761bf277ec07f1d753bee369874a9da301a47684ee1872a3b8277ccadb0a922ae274cce99017939ee1528e7a9def03f47794ef58e961d6e3f2875a9de7021c15880da8833022420c4e9b85ea036a4a4c0bd1d3604d220ec0890839251e4a3862112913bc603482b301b53bae0c4807d1dd53bbe237857b0ac53bb619487269dd70414774c3291d753b9e06383069dcb00d40494ee381da036a37bc6f701793b862f784028ddb1bb405e41f583ea07f23e6c7e70f9a19ba76fc0e50e4d3b7632e83069db70174112803900e13a3e36f87368e4f0174099878f0e4e07ec00780051d1d04ce02e86e30e0e04ca74cce9904013b6632e83028d9b09b417f46cb802602f436686ca8e631e3c3984ed783e23b560e882948ea31d243a84eb19d6202f2377c6ef01793b4e36f86e88f8b12d42a185108edf01a43e2425580fe0952375c76f0e921baa768c5c307b53b3e15982148f8b0acc3e24ecd895a15ba765c5111d931fb43c3c7e70f0d1f6e3ee87da8deb1bd405e4e1f8f061e743f947738fce1dca395c72b1c3e0b52763c49b0cc53b1630f8b029d871a5c2a486c49ce703b473947e98fd61fa472e4ec188e2036a756c0eb1d593afe3f1872a9d7b07342d582028e471f5439146df8faa1b7a3afc06104521d7a75dc05f017a3a6c09d4eb98e5a3a9416c46e78fca1b9a73bce7705b13ade6eb879e9d13168c3378e890f3d3aae03f8061039a3aac12b87211d6b1f943964e999d321c8a759c0611d553ac637687e30dc93abe070827d05b13ab6041804701491bc637880bc8e9b1f543a64eab839a07f2754c39509ca0f4a39cc05f0e0700d406f8e748d9f017c39c46c980be039411980bd0dda1bc436486cf0db61c0c099c071000604ca6fdc04b1bf53a9e3738ea58fca1cd2751c1050e713a860448e9f88d6036a39cc73901793a763ea87029d371c0c74cc7d50de11ce637985bf02651b5e36b87389d2f18844ae4e73810606047394e9580be0d24099873d0dff1f8c37f4e7580e202f473a86da8e231eec3884e8b832e036a38fce8b0e3d3a4e0c381328ebf00dc038470d8fc61c7a369c7e50e191b363f286ee800f056c38687110d9a1b4c377875f017a001c1ff4e918a8a2b0a382c7050f761c92747c13300e23a3637f8e8b8fc61b6a37cc7e50df13a263f587ca9d0f1a5471b4e138112384a742c05f02651c5e38b81cb1d07010c0f34e818dae1c9a73fc5f11cfb1fb43d9c7e70f6507d639380bd0dae1bd20f6c1ed003607d273dc1cd03f539e616a8e77817a1ccc73ac7e30dd939ce02780a49ce301a415f87c5839e085236cc6d90f8939be34686c31bb337643544ded809a37b2736c481089139ae23c85669cd311e42c34e6789fe12347194e6583b2076c3424e638a0a1ac2730c6890d79397e34786a89cbb1a343624e5b891a15ca72cc5dd05fd395e34d83d109cd395635186b09c9339242b746ad8d0e1ab2729c68d0d51394670b80309c9f1a643624e4d81b21592725c56d1c931dcc3f387948d631a1c35847cf8f9e19ba3bac7dd0ee9391e23780fb01b5391634385d70d421aba721c7710f0b1fac3c24e418f0a1fac3eb46ad8bae1ab271fc4e71c7b1dc43bdc7eb0ef50bf61ad835d063209aa174c2fd05d2036a71dc2b904d538e6307852f081a112271bc6c10c8a38d63f487eb0f7d38ce3548e318ada12b63ed87dd0f2d128e25180c7095938be2778e2d8962131a715c019005a0f0a714cc8704fa3542713c1d303a20d7a712c35b06be021c0e882bb04d537d61cf8df49c470224239839f0839388638f8e1f8fc61cca3a2c7e30e8938761f28c3687ab01ac1ea4e1b8e9e16fe3dd870487af0f5c2da85bf0d09386606680d30061385e0e981d50d093856035847307a9384e23a841c9c23197c33382b71c1f11f406d4e0d8a6a113a705c1990abd382635086b29c0f15142b84e058a6a114a701c0c1019e0712700c6170d791ad634386b49bff15fc6fec46f0955090603280f5048201da6fdc065048a01da6fcc0f9060937de15b863c9beb022423984149be7160c35e45778aee1af26f4c089073237a26f8c46d0ac301ac1cb83d68abb158406b855c9bdf11b42554ded80ca03dc03b4deb833215fc23785629bd310c423584149bcf11b41ea4de58c2e19d46f1c53d0d7937863ec87a18fce1e826efc5350d793776341867b041e0cf26edc5cb1ba137663eb8dd78fd61fa2550c11502d52a6e54d8aa109e22b1254dc4f509f62a6a6eac4b9097600c26e9c2cf0c9937460eb82b90439373e2a18dcd896a143a6e5c4f3090a3712523c4f709fe291a6e4c4f709fe287a6e3c487091a2a0a6e2c3d107e5) (ReplayFast.packedGroup 6 0x40fe1138233181d1fa63f487d6a07b16342d2503b8c8e40e636c87dea06f03ec0768c60a06b172c10e50338bde1002818c187020a0562817c0870576036a816c101020a313a4a4c05f129140ae13981cd04a940a602c8030a04f165c3528684a04b0bc430b902381360a52396c29d05aa1cb412a5021853a072c1378256a03f03640638217003601da80ec19b021a050a7efc4731fbd406e2f9901986d2405e129835886131e343f9878b0f5e18742f886690d810c0618480c5060118961b9831306b115462a886250d8140562a483691d861fcc3cd901389e615ba808cdd70d81403e2468e36a01b141c35a500b891638da804c04900ed401e30f8e36a00b152472b4cb7864632da801c58b0b45400625884ed09913ffe2c5861f0b4616bc7fec78f0f3d3fc62588ff09c9312c427685491c9213227fdc7ed0b161e842d14e898b163a227fcc4ed1fef15247618ff58ade3fce3cd87f29fe313b476184c91fdf1dd43f74f978a763e5a7f6c5330d793fae29984d49fd30aec1c04fe7896e13527f2c5011f9d3f8e30686bc9fc311f431e4fdf873e0f727eec67b0d613f6e2d08fd98f3a1ed21e5c05707890f061e0801d07953f5e21a84a29fab03c405443c388760e641e14fd38ed610b27e8c5450add3f3e29684b709ad3f363ec8e529f971dcc3d085a10cda131a28bc54f0a2d3f263b984c69f8f12dc26d4f9d81463e727e2c16503053f0e3b387949f830be43304fbf8eea131a7dec7af0bed3eee131835e9f7313ac2c34fb78ef23ed63f086a88beb18742fa4fb38cee1af27d8c36906b53ebe297840d0a413eb62988fa49f571e443b24fa98ee615247d3c7950ad93e960b285229f4715142894fa18fb21aa2095c12b09b53e7e27d84c707563e7622984810ae93e6e25b85209d370b8c74d4f998cea1af20d4c1b90352036a7cbc12709ad3e5613186049f27098c1ac4f9185e6198a7c7c08100f63e1a7c6c08100fe3e0a7c5c7db0f693e26175838e9f0f122c2154f858f2a15ba7c1c58d0bed3e0630886bc9eff12cc28a4f7d8102118c3764ee381063b8a7bdc52f0a4d1cee2d787a90e753de602980a69c0b106420e83991c093d5607d8f549c8f06647234e1b80be13943e58e1b02753dde2ca86029eeb011c0534f738c2e114276cc2431db13dc61918e849edf0bfc182865504993d8607a804d1ec13db60c683291d093ae613781cb1d713c6e2ce8f1a9ed714e47304f698a761af21d1c3a307421a127b3c53508913d9619481011cf61c147424f6388da0f727b0c24700ed3d7e0e48edb0e3e07ea7aec47b07b93d6e0818f3a9dbb03f476e40919da602427acc60f0c113c2e0338f0a8cb7196c35e4f5781b212927aac57f03893d4e32e84aa9ea314e435e4f4f87020c4c1af4f4d8c2a0a5a7a5c37701b53d2615a81a51e01383e0d28e0e9e8f16543044f458c56036a7a1c10902853d0623683da9e7f00dc0384f3d809601da79dc04302353ce623e8f16866b11e4793432d866a0cb43424e0f8586383a79bc47907b5023e047811b0df61ba279ac60d0c113cce23c83d49e630c947494f2f884e0242796c53909ad3cae23684a49e53196435e4f27872e0f52792c02f07893c8e34386bc9e43139409d4f17858618f2368c6fd0da1385e70b81f28fcb11ec2b0472f8fca1cba75cc29d1d72095a781c0ed03660292775c7830cdd3b9607580769dc303c422180a89d7b0e5c1e34eb18c220a52395c07f04de072c395439b873a0e6c342428f851e1af2755c57f0ac93aa60388e8d1d253a6622286bc9c3b1e6c2b646e39d021b8c03847eb81f612923f3c4b30762131a3f2c7231cf50cfe0a48337866e19f419f40078102001a395c29d0e551f8e00e8f168fbb01ec75841f580c207d23eac0611d310f5e03583d68e7301ec39c47d381023b823e8c2ab1dd51f3e0318ebc8f97118475446f380ca1bca3e3c06b1e051ef603d8ee48f6f0a9475547b187e23872038c05d00e1056603e815883f701840fd409380f6024a12bc07f04ad056e03e815a82bb01f40ae408f80f6023a200c08108010f4e03183d283ff01840ff420380c2080a0fec06103f9080603082008277017c09d413580be04d209bc05f026d04e602f813887ff02041ff409180f6024212cc07f04b1100e04084028f5b1f743e747a38fba1eb23bfc7dd0efd1e763ee87a28ecf1f9c3b347418faa1d0237dc7d50df51bb63f186ec8eb31f8c3ac479b8f3a1e6a3c6c79d0f191e0e3ce87828ef31e743bc476d8f3a1db23abc79d0ead1ebe3e387b68f531f1c3d7476b8f8e1daa3aac7c70ea91e963e387a48dab1fac36a47918fd61ec23c7c7eb0f511d263a4879086231e3c18847bb8f1e1ef238ec78f0e391d0e3dd87428e331f9438c466f8fa619ba39dc7d10cdd1b563e5866e86231cec18840138daa004a368c6d100253c7e0c482a706e139ee0308e7a9d27041402f8e929da311b47684ecf80d23b3a71dc0871c7538263438e089bcf01ac6f34def81ee37ba6ffc0fb1bfd10560448414815b020c05640a9810602a26edc0691bb508560348214882f022420b441b8112106a10ec069043908660348218842f01a410b421b80d2086a135c08704d5135e34484d68287019c0a140a78106029a052c083014902ae04180aa89bb1a2426e44d98d12136226ac68909a9136e34484da8d5f)) (q (ReplayFast.packedGroup 6 0x3652452cbb7113b0fb45d4489b87d20f9c6da4897839a07d244ac2a51d6522161128f5e910309f473b487f986e0f84617487b80220f4a43cc6150d7921d639181fc90db0884874486980460054433c689078d218e6cf83f11b45218660c8c0e90bb0fe4427c7570fc1211e1558eec9017111c35e48058d1a1b02401c40d0c05200630b80a308a51ffe1ca83fe8ffb061c82747fb9836225c27587fb0ffa176c2ee88010ffe1414401848d112a22744568cd71161200e0118015078e01ac0348067113622ec45f88a5076a0f4466683251a4d1ffe68d88628ffb225c28287fd112e1ffc2828c1b0ff601ac034806500460054400886310ba2184246886d0bae21a443383c707a20ed464e8c269003225c2828c1b0d5613ac3fd806900ce0cf441c8829105e0c2c24684b1109e175c42088470b163baa3ffc8970a0a306c5ef87fb00d601a401180150ffa0d0443d8875091a221443c85d711020f1c43f83d103f222e23fecc1b112e13ac3fd88010ffa202c40187ff100a335e1da84b11c7a395a5efc8970a0a2f7a60dc7fb1836335a66ccc2d07ce36125efcbdf02a2225a5f0c58b0b412f7e5f087fb004600541e38bde97c30e0c3fd8be11a661fec035806907ce0fb466c8d269a6700dc07386a700d6019c0118015045601c43708743069a0c941e383e707da333264ec22b1a4d2f865f080d3019e019401180150aca0f1c6164be18ff6034c067806b00ca0f7c2b28c3497bf01ac5ef83e707da32725efc06b00ca2f841ef8bde9017176c2eb880a9a3712344364cd9804600541e34cd780d601946d383e71891225e44b87fb00d6019460d8c45181b0f9c6d0480b891a202a44bc7fb18361ac43518c0d07e2225a606c86107ca335a44bc06b00ce01946228bef09c630d23fdc89700d601a4033806518361fec6228bef181a30d419284e31caa21823fdc8970d62225c60d80d301821a8435186b51a361fec2ee84ab220e336443447fb8ffe1fec40283d119ad346e06980c100d208ac1198d371ea6346a60dc0d3019e1592450c2030e0a04ea44bd0fb1142034c067806b00d201942b291070bba225c69b8c0d1a66197468d82331835225e45090fb019e034c2b291070bba16a42759109211e19742828896a21301ac0328c411b3a08ac60d51078b52034c06880c100d601a4255863d1a6e36742d58dbaa1f7228406980cf018201ac0328023002a14142b290fb095631046ce83c707c6363a87dc5d7108d3366034806719b1404680887929143141427591012122228487d88689143033c069856519ae13ac357868b0d4222841e888469143033c069856500d22274450856d0f26375c36085ab1a81335e035806900ce335c1928d32a20b1b14881ce1d0fe5440635186ae9833088460c50ff8a621af271ece3d098d43f61e88d34a1f7218c43090f710b9306e1e887fe91730ed46934897804600541e380651836225c45c8805076a089c1158c109837019487d85ab07a21ffc113822b183543ee87d87ff0ffa200c25883b51cae0fcc3aa8780a1f701ac03282270456304a87cd0b11f4d3bae34d8eeb1cad43de2588e570ada43d63bd879299b334dc1928cd8a11f034c060908ea1e7146c20a50f183e20a5a877c01b042943b62ff86010b9d43ae1c4822705b943a614f81f4a1cf19fc34181e0a1cb0c4c1ad470b81c6062c0b7850d1e5e1c2c0ad50e383920ab40fe50e18a76135286fce1907b943762e19054a1b70ae40eb82851c76183418150d9818e031431f50d7873210523ddc0f9071a07142be815482b7040c0b7815a8ec3399410a46278802189c3dd8760a1ab02946f180a8a1a714340ae50d1830e041409d50cf80be063c37a50cd81da05e405250cb874e1a12864c0c1017e0e6402b8030a18f0a9410150c585660a0c0eb826aa18704440a145fb88ee17ec1d38416a1831ebc3c550bf89720f1285ec3b5217716342d050b98766168285bc197205d42ce2a290b30cda19ac85ac5f11cfa1b02859c54506124282858c4f9215f0ed47e550ad8f821932855c40d08a142a62c585a10852429e3b687a6a14b1874851c58d1fb73f6c2f850a18a8a143a84fc61701460a5284ec05301593d1e04480871e8d426e31085aea1331e743e14cf583c60ed42d34cad995a0c9467a509783ca169a39dc1f90e7542562438644a127022404285310a49424635086ae9a4733241928d22a11f194c255508d890a15b2845c4850762363a844c5070d6141de29a9076a10f375c361507b8112020c01480170c1e41ea842c3b90b41420e3bc84c6a10314f4227507f878a136a83ec3b5098d41de3099076a0f70f1c22850798106021c179906ca0ef0224041849b089d41d61fe850ea0e30224042852d20e141ce1fe85f6a0e312dc293506f806a01c2836c615052941ae3d285a0a0d3079480150678b1a168a832c4ab089d418e2a28510a0c300940648142a0bf1eb43f7505d8572075c10b505b8566073c11a8216924f014c054491d924e0ecc48e505983ba077c3424f859b9e13d42a187871f09415e03f829d0de941560e78239042d3bd622f839507a63bd420150538afa1592828c463072a16ac1e9504f820a2522826c08108c21bb2825c2250392079a824c6950d85411e07c8e8a887314d421c86bca08b11ec1ed50438cba410623684a6a07f40fc60c822b1a39) (ReplayFast.packedGroup 6 0x470239dc41d074e0bbc17a80231c460fec8b7881d216e097c12d825306b64394185867d042a1cec32f85d31e091cee2eb91b9120a27744f8898d0966164c34a86210e7546b620e83990506008c17a8453235a196a8e1c25f1bca107400e91bb238e0a1c0f891cb083a0e640118453093e470a8e5c4332395473633e835aa397198c33385d91e0947261228666a38f379420e91bb00460a6404d843d238547166eb914ea3871af48d6d0b7235947068ac916f22b645541b288d111ba3e1446751bf93ee0d1c48251bd86ca23741a388c2a377379420e802d2355390672086a8a37316342fb91b78f6a1e7485e51b5868e240a8d9c49b1c0946be4ce89a11efe3ef62c68fbd0f1516e612d808905e646a420e8023005a0e941d38399235646bc8d886b90866198c333916706a21a142dc8f04a3631af42298677093e3d2c1ad51af85e646a4044809b087a036c35e8377235b19dc1ad51ab832605aa8d4c497234f11dc3314de59bca21020d4c2bb0351455e8ab8a00a34b0bc414c51a3a2e61f628d0cfd90bed379629781651bca148a8cfc3d10b59467630e8dd8a33715242b751998efe139a8cbc3b51c5d21064209190a32b04bc27451939bae45da8c8c52f231f3e64291518d8c3a39ba8c5c05908a546262c687cca30f0cf41c0518591b60d944d351839d8627528c0c5f50c3a45fe3d787f10d8545f64f5917b938e3fe44ea517986862632420c84110971014204808903821fd412f81690a5e212a8bbc61f209145860c980da90974584018849d0136212a8acc8d306ca267a420c841080a02248ac883901f645828acc25f02d221048ac852f080a102404483fb08a60eac41c91610062016414c82f513ce27ac85289eca2bf13d48af4f8b9f16397a8bacfd90b4545ce3b987b3098e19b42fb517193420d9446a516f919a0d944cc516d891a193240ec8d906ca26923fac81d06ca1fd28b5c4f3153145a61a188c6a2cf0bcc1c75165934e264c1a18a02a2c7064c0e24841a2b214bc202840904a602240b4825f0d7a21048b0803101f6212e229805901f20a62420c68707f6458c24088291082456c425882f0b1a17dc2a48e1d0f71458e43484529f7f3efc3da5159813645628b0c25b02ce036a8afc61f0a9237628aec2bd0c75456e27d84ed13b145661aa828303260e3c0e25157868e24228aac9a9134a26848a9ce530b1a3e2c2fb462788c6189a878c1a3028543ae35b90f097bf1a545ef50a9854243aa393c22b0e4d423e1d990a89c37063c70d4f65831a3d9276fc29f1dbd306e308908e823b040c08e4749807e1d22458c061183522b645688b0a167187485950d38316434a855c52f2155412e01c904a9e5f038c797504381fa410a823c2b5208d414e0cc90529db303f476c4f71831a3dc228bc4b50a2d454615382548fa7117c3e947cf85521f3a3e5c0630f9545162989144a25b14b489641ef80b207ba887c457221d442e0cf910a900314f4400507b8a6a41ea81ac2c12069453e1b58e4e9eab06647aa46f381d61bca3dec0df0f793b960238ee4a29b185430686132276453406380ab0152450c00e841aa29b185430686132276106420b9143003a02b289dd13b229602a27d2c419082e0e947d2514b803600748a4c26b01b2105a8a3c5930bed45160b28524a2871aec8a0c165227f148c341835ea2770314063826b005e105a89bc47d057a036a454c5030b0d228e04088a31b9e22a2896c165222d20ee1898338901f20ec896880f226e20943078843109a3e342c6913b0f6944f628086b0a26f44b4407913710a220ec42183b3010201ec243842b0ed21e7413d85a6a25b020403d86110c2e44b289dc79d04f6168a89cc6970d8144de040807b226d20ee040807b1076214489bc60d0c2644b6426882510863e343dc876d076610b241dc83b109a44b441d884d0f661f0489ac61d0c8d20ee307882510860ecc308880f00f60d9c3fb8363103e183c4128081085a1db43e4864d091606ec41d51338b1642e2898c5db212144be2c690b8a25b3e34421512b8566086a69cc02b003207c2696c3f107de0fa469c8d2d1be234d2894c1cf0431449e192911ea24b1a042e946e38dc60802891c68306791dbe11a876ea24303c4055511f8392088c0fd511d88fa06942b150c7839a431a88dc3b92079226e1b3896290c714cc26b47b190c6310c3d88c4690c7226c4314a8d87662a3288cc1c9055607ea7bac0eb1ee907be121828103a207ba88bc4b70a454456342839b222716640184dd98d1a37643605111872e379a887c39308420ffa886c5bb1eb938ee0eb8e3aa21711d428f8562a213183c2cd840b0c05441e46188c503ca235287dc2ff0c2a0c1a874c03701ca01c231cc1cf043918de31b80d90c71423e13182928d97014c052410580fa04140c386caa09f14e426d4fc987be31027afc4b3098d3d4e3ca85749dd712cc7e4486d839221b2759c7d90ee638ba71ec57b0a16157a6d3c6890a1134de27281349a6701ac5de4d1b8a5e113a00ac06b002a00840f88b6c823b00f40b7811c993b1bec387470b808a1c2a61bc6170149306e03d829f01c21bda60cc3df17d51d2613e80928ab315643a4870897bf187c2d648bf8c3e0dac824484f909e0fca45dc3d11a6122e60728229053e1bb44a486db000601c2458cd8707de368a456c3e307d2))) (q (q (ReplayFast.packedGroup 6 0x2c02426cf23086e03442dc815722de0fec8ac915b109748148e991e48b730bcc1498295235210f4147841d0cee00b41af81d386b206740b540d1811210dc202852f227e059c2dc80d11c06074a265c295052e0bbc0f841d3811210dc202852f227e059c0b4840903a5034624d86bd0cee19c41ac84cb00ce01a4068918689973a6c42684ca83a73a6c265884b05260a540e9843506b22136161866290973a6c018884181420a522dcc52f080a022435e82f3204a19d433b8293052a148c1ac84350142059c1ba8f910cce036c31f80210aa317640f844cb9d36408c06d44379bca132c2a8825301120fec12d84370a6a3c8c2dc8023108211ac21a849b093a036c8fc884b235e2072425c07b1bbe0ddc5a0924b166d210621b855107f614d479182530b0e13ac426885722a6210a2dcc84b232110de2a8807d00f610dc2198435155e2cc435e4437955e210471185510b7201f403d843d086e31b66378c7307be31b22dcc5b910823c8c8e04aaf908248ec2dcc84107f6094c2dc8aaf23bd492e35f8b44a49314e4218846b09aa12e425b841ca48f13dc354524588d612aa921c66305de1792920ce530a8a1fa291fc54f0a1d3c260918f08a47b035c1c044ad8ade12b43544f0d8112135426b83991e1948ee0c981c502d6031c016841ca473152455a4fd99fb240f291bc019003a05ac06b841c825714e41df812aa46b1ed43ce90baa46713fc27b8ac29f4f1e1c7d35231868e23f2917d21d133d487e00e81f08aa315446f284ca8047008c90f522d85d60a627cec54523b61e1c3ca84f90add20a61a189a28997096c12983fb10523e7491792310f66132c3e089c3245a2722918c5f70b1a17d44fa522f93ba278c2fa922d23631e443df44cb8966028c29e808907f61ed43dc87750f1a3dfc0ab81830232132c1d5880108d6107401191b0a45b1874852864507561204400522b8d320dac36152299396488e4cc8343130945e68bc89a0a3e347c44cf5201868626228d8c0fb22e7069c06d482984b614f412983fb1e463e749119173138626fc41489cb0b1a46c42fb89990f6a1ee43d7879d0f1a1fc490089c109362004913c3ab217548062a28fa31cba453c0ab836921ca26128b9c53d1e460fec900849b1002161c1d584eb22e61f6472991b913ed480629e8f2301460fec90084b31f7a48744f3858d0bee1ee43c6850f244b153c4e74fbd93ee3ef44f752018a7a3c8c1fd89dd13ca276c2c684fb2401488e29e808908ee107401183991002127c06d86bd02be19dc0cb835a9f3b27847ce89c6a44319a4354521f81a610727cfc53d0fb21f843b9879b1f3d4876259853d23b61e243c387750f2a3e7a90dc78d0fe61b027cec53d07f63c8c0da8a010a7a27ac8e884fb23b60eac3c387951f3946c6051853d01120bcc7c891a90862127c8d8815f01b548661da91d0a42f120432252158a6a3c8a909c2230b5d48463bc87a6a41f235c1b289a2a3cb4794468520d8c3e39ba905c33b0337066c086816aa4130dac4c8520781f612aa8fec4b30f6a1ee43ba878d23f947c61a1898a8e770d0c4c94551a3e21cec6f283fb0aa146be8c2916f0bea18743da87af0f661fc43e092050d1a1b0c1b491af23df0e1c32351af934226748d7858d0966055c8f7520591ba0d944d4455184a6477c29a86bd0cee1542901c37321c947e623b863a904f46ec729455184da47e490189bf119a209c4e489cb13860d942fa861d0d1a16343da87af0f661e743f887c10b4620142a886c30c8a191c2a99206a4074814901520781d208b41508e78a40b481490385f50c3a1a343dc87af0f1a1fc47bf91f50d85481e4ee915309e22732902c9e5096617d43dc878d0a1e153c4ec520393c627d4259858d0bee1ee43c6850f0a9e275a8fcca0113c223644e3868d096647dc35487d90ee61e1c8fe51f789e227528efd1f723be47e44f389ef22a647ee27889cea3f347e48fd84fb22a642cc4ee52018bee1ed48ffc7db1ca547f67bf8171099147ee85989e4a3f3278c4fa8fbd9f7a476a8fbca0113c227ac72089c6a3eb0da48f9c15706b547c66f2873b155d47be3d6830b06b547b686091daa3d71ecc8f4c7c10c8945b634a861f0d812abe34386bd0a6a094c1fd916d155d477e4df89c9216627028b6d16d13ce46e44e0516da3be45b485991b913b945b68dc89f499eb400c32382210b5d2abe1fd86870d7a14d421e8cf495532aa45574cf593e627ac4ff89c713c212cc85087890f161e7436c916d058e33d414c51e781fa0c1a8f2c3651339478e1bf833aa3c31a842e74aa98c3e2aa2555c61d0c422aaa8efc9bf216627228abc61d0c4227ea39dcde50b721cec8ab853523ad47764ee8e4113ed476e25990a0a3b3267c4d48e418966428427d8e40a3af035c06381c4a37f131c27383df0ad946f627c84ef139d455e23b84970b72094c1fd8f230cc60bbc8de858709d6455a8d1c68d23461aa28abd15522de455c8dc91bea37b198c2dc83fb2379390e2598e431efd46f61778f2304a646f28eac345131546f68b7915922b646f48aa51d39c823dfa8e8c9e113d6280425984fb239f4284721ce43098d46862c691a10b41472e2a78ac0a38f18846ec51c38c4239ba8ddc3b51f961f62720c68d1c8146b602c83c68e7737942dc91bb23860a0c8d991ad08661cec8e0c25307f6) (ReplayFast.packedGroup 6 0xe3417e835902d600ac13547b981da02920b9c41d003a46cc0e180a482e305b426583fb23fa05c406881730b1a0d9c8c3889b08661ee492d85f118e6257273fc6710ce6173a0b8c16d1c4602241fd84190836036406b846b08ee00b400e83a702d604b40b88f9124060bf41b48e7e82e305b420c80c7083600740538399005a035c06c83fb02e245c28fec1731f9b0ed427e8fcc8f730d9c4ab87b923fa1e34275928324df14d4937528182ae1546185835e82e705b426581730aa203448a5455182da106420d80d901ae11ac23b91a3005e00b47c8826b02d60e341ae417382da132c2a8928102e54a0e4ab91db12b105ce0b683fb0832106c06c80c701ae00b400e8399014e04b40b8c17104a631ba0b8c16d1f061ee48f283650f1a3dfc4cb817102e60ee462d4c6f82d631ba940c0d1109544ee92d89df23b627a2637cc6f06b93a5e2728c648997132c30a861322763a5c93fc95306ce233293ec2531f053a5e26586130c2a44ec74b927991b218548a451f7862618941b986a31c760ce274bc4cb0c2a184c89d83fb1d2e3f6c93c83b924aa3e0c13c827523ed49561dc9254a4f7006c76752798c260d9c4654fdb86ce235274bc4cb0c2a184c1fd895b12a216341dc8e971fb649e4265861512b6163430a895b0c2625441dc895509e248da93cd09112c5450e2a486c0a2771aec0ee91429fb70ee42eb896309fa48da74bc61512b6163474b8fda909b1f7c3d485ac901b07e467c44cb8996203489d852f109a233293bc5930c42467a93ac4ff153d49ce1b9927185f20e3a265c4cb101a495a8dfc79b0f061de434b84b10a9246fa92ec31323f31a9419e51b9a4b617c446b8c738c32175c32f480d98e6203489d852f109a14bc79188dc98e7203489d852f18e6213446c4c73901a44ec29791f90936161c27591b918e547e6297884d18e6234c27d91b9a3f242f2639cc7311a946de17c8662901b132c89d880d2291405e351925c901b452c2c6852f080a0fec1b3884b0d7a19d433b852302ce20348db85f0901b022440682e907f61864331849f01b646e41ba9016a4df126c2c3526d8d060d82935c62113f949a624d865ea4cf0bec17380daa4cb38ec41d52638f4a42ea930c343134144fe4a68343129d44ee89f91412276233489d84cb24ad497e24086190cc544ee89f9141099644ec46283fb11b2477e46588d5077216348a985a104f2477a8a0c531228144ee265913b2291432e1d290ca9cb3031c72c525d8bba1aba92dc5930c4217c289dd13f1c06132c1fd913b24b6146c1ae835f06d21a041898e7fa29616341b3889b129a1a6473f86190c4246bc4ae525ba276132c8c35259811a10b28c3cf23113544ee265913b0a56452c2c68fa507720d9c4ac84fb246d44ee89f84cb07f6212c35e867706b2452c2c683691f4a0ee4346913b085212048c38e7f9cfe1b0a8c3c619071a198a89dd13b0ed1452e1b3895aa2771e742d04fa586ce25422a8c16d22e107762a8914b227638ec0448fa502ca036406b840f1c32148c0c182fd03ba19ec0a281b3230d44fe89f825307f626ac4e389c30b1a3e0c8be87b4a4af0d9c4a9513f8996094c1fd913f18e6236463988cb118a23541dc8f8324ab1ed43dc879d0eda446c13f842ca27f132c89f525388ee036a89fc25307f644fa926c37324971a9441d513fa27e45261b3895ea27f0d9c4ad913f12a1396606c846b08ee468c72c865e90970d941b3894e8aa300ac0169148899b014405344cb909631cc266924b1e46146c1ae835f06320c4c26592530aa20e02265c0c301ae105c00e80a70995492e4258c73249613342a8916ea497492c4258c73099a154440e524b909631cc92688dd249613c4467524d909631cc266855106ca26a492684f11335494e06280d905c6105c14a801d014d154617991a305260a5420b8051005e029c06280f11f22199c2a8863ea4a318844d1524b91aa492c465524f81e2029a926c9a1132e492e2c6923b877248de2d091f99bc2394a8fbd11b23bf429c2164fcd9f963f328e9c34511f147064cb83431305469e1a388faa34711ac8d3517d8f3a42e2847c485211d3efe1b9838e899b3efc42591a3099a0fec12989c71f061ed43ce858d217226aa266c84b18e6470446c89b7099a2804791852b05e60e3c1b4917c899b0ee434691f707f63e843b387730999470612983fb2371468e1fd884b1f7e0bcc4d989c3234627dc8e08e4513e147064f982532381468e4f9825307f613f41d891a2a38318848a387af0fe241241b4838ea35f175c8f051a185de199a8c8caf309da2b3a7dfc253109631cc1fd916f1f7e3c8c295881d22e23e0c3da8775237a45a41b2899722b2266a8b4c8cb119e45661dc8e2c9f7f0fec4258c7304a645bc902881d22b20d944cb89a11f7e266a8acc8cb11aa233c7dfc3b91f0612c42788fbea2a7232c46a913f87724682266c4cd02ea10b2811c313204d380e1cf8473082d3796341835a98e714c4426c165231d212e2978437228203422dcc90d06822652068c43701a216e4425843d052a0a5c17182ef1a72213463780d7033a1074713921e98df05ac7a7484d86b20d7418c923703e1212e21b80d10b720fec791884d0936161c35e84eb0cee0d7c0ab884b22dd2d060c9819706b92cde1b29168909b10dc4268b319f660d7a557c68d0d2a)) (q (ReplayFast.packedGroup 6 0x3966011852d0d121af430986152296163484189511cb23ef2841c0230a5a1a2435e86150c26452c83ec3fb1f7a13ac9454fbd8a5a12dc26a8fcf07970e641e54fb988d622a27c8c6151cc13e2e2968e60899714b425b805900aa136a068c38518e901168fa8e5c804701144e384cb0c26008c3438de3008a2334068925698eb188492d8e7d2091132e26584190046106c1d384771c4646bc02283fb137e27144de854f15dd05ce34383130d461a12011cc750c26008c02284cb07f6272c4e18f8b02e6254c4e084ff25153e2e30982f3236931d6011804509960fec20c841b01b211ac23b802f1d2209ac3128e91137e272c4e1868d0b1a495c46681bb130a270463a89bc9d2318547c84e319c62394a720c31306c13366177829898eb12d42a9c4f50aa5008e02289c3008a272c2658c75035226641fd8e410c2614d42c384eb1d2227147c58cd900453e2e3098045133211dc32f85d924613a467c5925a9c83163402284cb18ea06a44e583fb083626ac1d28e41138a48a481186b90b0e396627583b3246d390692d87b522de1f6c29b8fb91cbd31d602289c1099626fc2a289cb13320fec57789c518ea3364682c36312a533660228615236a0bbc9184c75899601144df85450832106c4d5846b074a48a41899027090a2f1a577d25b1cfa3e72572c3b524c52a1e84187a691db212c46283631191154e2a18dcf0f121dfc3d68171863e13a2022c4cb008a1854309841908360364017826b02e2035c0e0802d036a31ba0b8c0450996184c20c841b074e11dc71183fb02e246bc53d84cb008a184c20d83a7083211dc7118171235e11ac1fd855291d326bc4ed908f13bd05c626580450c260fec0b889f323a20ee44db417187f6132c0228615229a184c20d8399003a00bc0f9817084f3173c2ea85d9042905c60b8827913de26ec4b189e51f7a15141dc82751a0909e62c688e924764a3c4d883b924aa3e0c13a827918e923a64ac928f12ad05c68ee89e6808b132c47688e9008a05c454391fd03762362543c4cb11da06a44748687008a1af47208537083211dc7c8881c91db132c02288e90d0e05c454388d91bc610642358e2307f6106420d80c708ee39648d1801d074e0e6417c88ec950f132c02288e90d0e388c1fd86bd1c82106420d80c708d611dc8d1801d074e0e6417788eda35e01dc4768a87076a2b942a78e9095cb33646c74a8795de2a1c2a2908a95c312146c74a7b93e627ac4db908f13f123b65708adb14f6423c57248e982e2011447688e89c0b06d440e48ed836a2362474c04509960fec90c89f282b313e483e4045808a05c42658e2307f6056470291fd02e606ec20c841b01b2035c23b91a3005e00b41d391af05f209ac0b5910706be19f435884eb11d216342d187a70ef245a2474c8e921aa23b2702c6871c0a378c89d84331e4544ee1fd88d50b1a234c46891ed2371435625985930c421a5492d91470f6a1fb43d691b30d850566022868702e2132c1fd86bd1c82106420d80d901ae11ac23b802d1f22381429b81589c8314f40684e059c460fec20c841b08d611dc1d391af0aa710dc2a9879f2179154e3c28791227510de4f389b313ba27c42a284850c4236ea0b9c1bb02e506a62359214808b011472081710996388c1fd84370a6a126c2c384eb004611dc0d488dd12c606ec264c363135106a62a984c88047008c044841d1c0a007407690d5219a029433b835f03520d6a2a9c68d0cc6394c3ec86bd0f0e1ecc8a386770ce219cc7bf815706be0d6c1298e3b071a45547c185d506c625f2264c1b511a110de0228e4102e20fec0da91df118901167208171099610dc1fd84190836036406b846b08ee00b47c881590a6e161c275804513ee27944dd84b325010116022918682b331bc1299152808b12cc72987d90ee61e1c26484c70a1e3dfc08180450aa6056438786fb0235461e4ee88d10b1a14dc7dc9284886f126c21b80d11002028c1cc91ad052d451e2c984b30f0e1ecc3e68f7f230e451a925c7f31f394766941899e9f3b188434a86c09c83132c7ce8e4123b147ee1dc8fcaa3b70dcc8a4c20f249539061fd8e4113ee27944f78fbd0b1a12cc8ed854504a61e243c686250fe62654727869906d245243d64e4187f63904946928f12b247ec945528f8966163434691db0a8a1e243c5878d0f5a1ebc3f9830b1f06406472e528d93b6255c27d928b8b1a394c3ec87a10f66168c13a8f829c830fec4ee8e4113cd48ee4ed89af09f648ea944c905068a2632940c3b924c7498c3bb84c6a3b33e7426583fb245e4764940928786c6258a940d28125070d8c4ac522f933a48761b189569f3b132c7ce82f3234610648dac0d1086e427a8d9c36922930c2c1ac4f9d89960fec8a491b313ca3e744f751b389960fec06884370146427c17791b3243a46d491751b3933a0d1c480514987f646cc4fb89bb13ca27bc259915b229146ce8d989e71362276c25984fd229146ce27d92830b1a4a1425991db0a8a45243c691b3132d4a1691d89aea50726844ee9281a3b615143c691b38fe60e1472e51498772131c3bb87a50ed61ebc88d842d1f06078c0458253052d05c68d981712291485624d8418a3fb396490a8418a367132c0b680d1083211ac23b8f9102e220728c3c253250131ce0ab835c82e7022429a81730d7a036406b91a90cee) (q (ReplayFast.packedGroup 6 0xd8c2a8895712ce25526b3c9a71ace26749558fbd0d2e1f1430e921a92cf1a5c3e2878d0fe6453c76186c106d218748a68966a02340442b752098a8a152455d42cf859e41664d0836312b50b3e7ee855d059d25d630e91dc8aa315144ba42cf8a7a10dc34392a3059e0c4c351914d20b20da44748fbd075642ec3cf8dd7253e187436342cfa54614f421b92f706d20d6c1ae830b063209ac15882bd25fe48242a8836b059d4bfe97d899d134a26044d3899b0b1a4b2c25a905ea5ef4a8c29e84371f7a4bdc1b18550a5f71a5c34c89868aa316344ab894d12c2255434c8551229d4bde2c6899d1302269c4cd86991c9e154630e84b50fda1ecc3e6855123b94856093850509ad359e2a29214859f264c30e82cf1acd45fe8bf91dd8b1a17ca7eecfdd03bb14c40b292f90cf61a0c8a9835f003638ec96281dd23ba3fa40a2833c9fbb059497b867b0d060d7c71d92fb23ba3fa47ee92fd82960cf297dc16525ee1a0c8a9853103620d6c1af80210a4a101485b41dd8a6205940ee8524a5f314c40b28fad0a4e477495a52f782ca3dec7d6840523ba159297ac4f9076a3d7a979d0990c9943e624690f8a5e3123485891e8a5af13e41da84b324c5446e0fc85ae94f729ec274427f876a13e44ab89af090a15b43ca87a10ece446c13f842ea58f4b5c963527d87fa10a2721c3fd07723d7c721877702ae1ebc93e835ea5df13e45725059a2a60d7c0159058a5db0e8c1ee5059805e130482c52eba422169a6c5c3b11b1a362c2118c86a5d3121c2144fd39fa61e2a973c69f09d14b9606385649cdb0eac73652e3a5a615b2970c0d709514b7e23a8418a5bb11ac20c52db87f60eac22452d989f23ea67d48e2e9c970ec424284f91c963d7a96bc7890eea3d7a96ac54922d94b4e3cd87c8a5a318749154fe986be3fa41ad524b8f1a492a967c2cf0c8d4b363c787bea597187434c86c09f6f11d420b473b8d223edc71746d1876238ba186c73b134d046e18686d102354b2693c92ac8aa3094c2a852c789661442962c18301da02a2831c4b320c54a1e94389a8a3a74b141a191d2a58b23dc1a38980a5870c641ac52c193de13e44e552bf89fe13f44e052bd9d86393c51251dd8192477295ac4750ac941960418089017e03348324a97952e13e427f92b4a5774a4c1ac52b78042078413280da952f2a5c27e92b6952f2a5c27b8aa2a57302140139152a56f13bc56352b589e62a72959c53b024e141486a84d6a56313fc27989d8a55f279427a89cc9f4f1f142a18fa6a55b25441b18996a55725541b1899aa553164c30d85f2a54f1a4c3488986a33346643cb52a587fa48e2951c5490a8a27322dcc5b913514a8647c836311e54a7e76189d6a53b25841b189a6a537454c0c1801b036e02a294cc35b06ba021c9495297810a021c1ae5295818e157a949c319063600c2948c0850106060a946c48d1ba54a16158826aa5070e6420b52818c3a201293cc3fd216523a629d88e8a4cb150c7d38dce9d47017c751525789e6387291fc48509fe15b280dc5930c42406c8244c738cd60da42f9851104a631ca91dc54909ea440c4025239890a36aa90cc68d200d48562a48a44a3fb0dcc41d51398a9e44e28fac4af09a947b630f8644a3cb174c2e891df88f60f528eec0d5034a0bf28e8c54909ea376228ac1570a29473e25a923e91d3141447451cd8bb61aba8dac5db1c113ec67d88ec2a35f12cc8e7514d86261a8c8a6511580620c6488a515587a22f7a86ac67b1cc539661cc841a98f3139c53dc77f0f1106a601181a9236a034486a81a9083211dc2358a7b1d22106c1cc83a51cb129ee06881a921aa106c1d3841908ee388c1fd8c79140246bc53d4c7981a206a486a841b13e600bc20c80d9003a07cc06380a912be27ac4f089b707320e9423b846b004602247de868d0a8a31e435d84db09aa13ac72983670fae23646eb86c506d2455263cc6890d7a198c29d82f911b2242404681e518f13ef64af836313493966011914b10392b866c78d9d07c63102474c12709b910de3098f228353008c296912d01a21a2493c86bc81a3008c06884370a6614042c3846b249206a420b84b707323faa21bc0d100463ef4711908f0832106c23b83a7073246bc235847707f610dc72c88e90a8a2bbc4da83b315c1441e2a292389f7b008c06891070a0a3ef272cc9e91cb2273a883c0230a5a441a8dcc36b1d8546d629981a9115146ce30a8f698d123da28aac17705f92956513836b14a94536932835898eb1a942cc8684918b153c2a28ac681a3231486a841b07320e9401180d12296106406c841b005e11dc2358e9104d618941d3802d01ae388c04483fb02d60bf48aa836918ea3ee64ae836711ad034646290d50832008c7dc88c521aa106c1cc83a500461a248a5841b074e0e94016802f083211dc06b80d91c460fec0b591e501a2453490740d181a22bbc2a2899ea30f0d1c47f516993460d8c4ae5155a2a619f42ea82791c760afc1ae515386be0d6c15d826aa29b408c1c091cd04f1452e29d812709b5451e27f85a32277378435451078c2639827dcc5331f714356011908f8d12184c7a8508b8a9e2afa841c68106b1231601186890a5a44b435e8615118a41f644d88dc9cb31a5c2c6862124b60f443da87a30b592316011852d0d121af43098615225a3964462907d11a9) (ReplayFast.packedGroup 6 0x199c9358660927724ac27c893aa54f1a9492a8684a53f17bc313529ba30e266a918d23113314a3e0888684a4ab0c5492a528ba1b2198a770c0531dc149ae23884a4a4ab0c5c018525188de1292926c2c1042d22e603088b8a49712142ba52378a922af291ad2511349488e27c84f31379487625a854f1cad48060519080a3ff1a0c19c51fd828605528fbc5371e4528963468a24a3eb06642b25173836245ca8f4c15103053dce29e8f72a38f14c4290519f891a4b628cec5431c9545ee4f78903068e267a8adc48522b545d62a28e4a8b73474c2dc515b876213e46c6514d86d6400289fc9a914060b444864f4b86ea3d2a889c15f06b940ee04b82f10529333e30e8e3697cf333c5f383e71999034696f80d08bef094c2fb503182ca149a807c1071fe314dc35e45f787f617da7d8c5e90b9d3e0e1cb83d89cfb16342f84e7787fa29da736d1bb0d51397615a8380932326941a189909c87187481d8e529c53186c8cf4e1d8f4247a2681c62f0cc52e0e7148d0296b706d40834a95876626aa512c6970d322892337c7a90f01008695c810702ca454c0dc802101b610142ad914489930ecc84b430d893a125406d42758a76135a083c1b320b2041c0d991d8820f041c4af8363036626920eec2751ca5041e0d984c9020e0c4c89f81dd152a13240838313061a0eea0eeca950992163408383130616077472e9223227e4a9c1dd83630966266c8df866e952b453408349678c3a403a264c1b309911f1633f84b923c9154e2cb91128aa3166410485d2820f06cc08391d8808b153c0224511875647d2188c4f7139d0b3e1de84da83bf387c2744171896601163ec87d70f0e375c0228510823707946f041078366041c0ee92b0820f3ef40ef811b02e20c742c6850b25461a3495584b5020e0da41ac835b1c76055c167812f066d041e25a816d1d963b0c0ab87ed0fde454c3e6877f038e041c27483110e2640c20b8c1df023605c489f830d8aa21a24953858d0686266c2a184b50aa60ff48e08a7b1cce269a0b8c58d03be142c08d922325464a3c721919d23820c3429e8613227e0fec95381710aa30d8c4c0417189660d0c4cd8e6d02e2055c7d8427f854203a473c41df8236077413f81df255e4a8c4f0858d12ae154494089e3211e26bc9458e53246e1f842108e1c8aa347fc3f7427f8aa2046c54a855d0f8a4a8c4f0827f0c4a38ec8fe86a5238e277a13fc9e10b1a26fc4e684b10f8a1a344c48e77203a05c44b392cb06d2278c1ac8e3b04fe29ec5c1832916b509fe4f0827f137d05c63f687ef0f9a1dfc0b84e77937e27341ad83691ff12a5608d816506b60d7c0b2825303ba2a5472ec4f522b626f254ac3690a6245ec72987d90fae1ecc6eb8f831cba0fec2a085248f8b13d427d8a948aa315440ef922e8aa348bc08d816506b60da42a8895509ea3fda2a8c16506b60da41b192ab1ff2266208dc55103ba132408d8625240638ec0ab91fd0d4a151450089d913fa492c3e2411b8aa2046c0ee8e7d02ae15144ec8ecb0f8a0da43c583590f5e094c73b4e7d8a8a0d6c1af836904a64af43f687b31cef28044ca858d0bee39dc1fe8a030f5b423c4dd4551823607744f281df896e4be20dbc6910d26287208dc1dd13ee07744f78e7d02360c4c33b830b0d06077450089950b1a1a6497c89e5096615143d687890f6a1fbc287855107fa280c53d89ba8237132473e81dd036e28040ee858d0236189471d920302ae189412989e520c61e2c3d785f3249a49aa08dc1dd02da26544f281df02ae046a0efc54506b60da472787ed0ee64bd20dbca010b1a05941af8e3b06b60da48a98e250a624ae40db929b02323fc44ec41b782ca480c4ca835f03be094c1ad83770a6206dc95b84050a4e451433a854114f639dc50144c983ba13244b1514d8d064be2264c1dd0991421e309845284e3187413850018a8a418c7648e4e9cfb07744e54e778c3a4b2c73e85f2877748044ce4275a3f61f62138c2710f821e843d9906704ea47721d7d23523b904c60748643054639da08dc9d913ca215c4298a01132a456c25885430f8a163434f92c7059e1e241d783bb02621dd43d6811b200139b62a18fa71cda4b1a6f0c6a91bc2419a53dc6131bc50b3e53d851083bb077416789e698e7421c3df41dd859e27ac0ee82cf18e6276c4e784b50a9e4acc4ac89b113820ff41dc850f24aa1e247c1879d04ea40f2639c2cf03ba48748fb853d086e276c4ac89cf13da31cc2a7861d04ea45348ba4c73939e27b497d854f18e53b2e34b84b50a9e3b2c362521d859e476290dc54f0a2e3b248a7517f876629e28bac98b259627b20eec1b30a62059416792f903ba1a0c21b835b06be0da412989cf13da1a5c30e917ea29b39f48ee50f99c8a277a80cc4f921f13fd63ab87a69fbb3fd43624c738c3a1b0475b906692cf3b0c7278a1c8d8f14f421b42cf8366416416786c712ce31cc956854506c63ef4955929d07fa2bbc6e7895d0f0e1ab43ca84eb0add31ce4cb8fbd255616341fe8697096a373c3c4878b0f1a1eb43d787f3061617dc80c8ec292cf3f7491746c7859e3f743638c7312cd359e335851098e70d8c964895e92cf3f74167921d0d8f267496489a48aa315142c6861d0d8e31cc360427b85a2191a138c58d0c8e09c413d917523b90b3e16781570a7a10dc7ee8d67253a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c36d8f3ea0971a1c34481c10a11369e5e48b7316562e8e1f383ed27a22ef25a7c3e71779113622693b90ce219dc34389d9169e23fc8c3834513362f3c4c3838d16a3052c19d4b4f843e1a1c4ec844d169e052c0a98bc916ba2cac080803701ce01c436d86ff026e4eec1a18ba5071a266a5a7d3b9179d22163438da6889b2d3c1c6844d0ce219dc34389d91336461c1a1823d067a261a226cb4f071a03e49dc8687029605245e28b2701ce00dc4ec899b230e0d1c1a18243047a01c45b88b810dba221438c82ad20962f44136844c969f4ee45a7814b02922c9c5d186710cee2d444c38339047a0acc47f823116e243740e781f1177201645bcc3e3175d2d4634389d9068a0c8447f823d17012d3e33886770d0e0cec4ec8987068a2d3c11e88fe969f2d3c5bc832516a14f9e32a85e8a7cb0f9c5dc4b4f86460c845a753e38d0e1a244e5868927c326141a288fca7bf19dc67d53dd81ce03945cc4a9596de19745b444c5898a2a529edc6870b714f6648189e703ca25629ebc04b03e207440f686b71dca090414a53d58cba17a29e9c2630c494f465d9805927654f3e5b683e716dd4f3634386892797070454b53c987de0fc45d64b9f855a0a7c5cf53c783920a7c0fe53c587d22ea29e1c6db00e14f0604d8298a77f110c1e053bd96420f9459253bb831a4ae29dcc68713b21a2427e89bc952b1a2454a89c2a76f1a1c3448a96a3234644553527589fa49d29dac04d1d794ece3448ebc9c23035c35b846f1c214ec6173820b049d4ebe30893ad8b2a18129d5c53926a1446e34e911aa7534d748958660a74f0b1c8f547618baa1d8419586848ec30afc3b043a5874a147420e53a59f963e829d1c25f06bd3c9600d8f24a74308c411992f3a5e6169a8a2c40d228931de0cf8c76a73f0fcc6f28f5e90c34e7c4308bfea73f4e7c11482251a014e7e67c822f1a390b569bc822f05a93c2625b831302d23c229cec545100938ce34885431c65077e25886971d86152427681dea73714ac29b816a81d71aec14a4047808e03aa9ccc28506014e5e85e84fd22754e5602b84d49c7f38b42588e3ea0eb12d483a4cfd8b2a33f29c9c53b09b53a1e30f8e869ecf126c7b353918c523dda98bc087057a4c5a8ffc67b23fd4e3e2ff826aa71b0afc10a538ba716088c1168d1ca71734041138cf89acf15146eb87851ace1b029c4c5dd0d694e1e07d8586a70b1404359538398b60f8462e538183ca27da9bcc03926f14dfe01483c4a6fb142c0b5537b873a0f1216ace8f05a94de61178070a6ef1af4220865b26eb03f425353738186035c253528388d64a0a9b8c3fb0a414db600c936ca6df01fc03e8c6a8e5b072c137872c8e57315c628872b18a94db601683c4a6d716a40e481fc9a3f0c9468f51f78c2247da9b4c341133d4d9e0eb82b904294d9607a82b3060d4d8e15b8ee71bed4d8630a8292a6bf10347bd535d8582086a9adc5430add4d6602c81f2a6af1a3c31086c0a6ab19fc2918527074e3eda82fd05f0d894d4e2988f22a6a3183c791534f890e0ecc9a6c645213216829a5c15304a14d261da84fd268f44ec2d353458b2a17429a1c59526833ddc70a85d48c57468c315860284ff116c0c8827ea67f1ea43f8531f86d24c7a427c84f0d514cf636c85a117be0f7c322533b85d6306a993c2c104953fee7fd91769cf303a422d8e78a3d716343d287af264e168a2f8d1eb0be14ce602c8c80a66f019c94c810d0061099e133825b020d3a7e0c9808501f63a7a2b0c5c30ac14cd604382b901b53c860c78f20a2bb17fc8ae533385de07ca88bc52d222d4cc60fc85b29bcb1dcc3a948558b2a3e5241cc1651bc920be01a8ea8902b0fec30147fb8962139a067c839105e152406980cf0aca1fec27a806900ce1fa41b49331066e20523fdc83910aa20bc2a487fa9a3f0c8c68f533180d2019c65cc323064232e2997c54502e14cb630c8e6ea6573ff42d853298f421ecc8019327a3ba078c1298292a64b18541798660a647029c14c532184a6477298fc2c7071d33d62c587ed0fde1fc43d087a30db233d298ecf9504c6420a7cac6111f294c6e2e5924c9fff1a547ff4edf864a3b7a67ec60d19f93dce0518f72a06314c481852158a7648523a4c0e10e9142ae30790aa9fcf14b47f34f6f8d4642223ddc1970f75113615b8f6e8897113435d844aa6330c8488c42e185e20b8406d531781f63b0298ac50310c51fa63f48e52a627151472751a5812e4692988c08301121142987c0850112149a986c8ad188d4c2e09f833ca61319ec33e8116a60f1a9410791e481d703ac05453058d0219e419d5303840e0782980c5c90d094bfe23584a4a5eb1a942e952378a76049c94848c5918a48dc56f52bd8062058494c4d4589fe240a67ec6290c0933ee042808706bd320e97a8d6c9903022495e4c77834a0d6a139c2731a8a320c13b8cfc84e709cc137827d190109ce63b827319f54be629292f788de159217fc0bf01960bfa97acd930d7e365a964c5650a493cbe06c8f2ea58f0ac415b86049e5f031c17f404180823cba73bcabd1cee2b4a95ec39900614ae60808134a5630bcc14c42578bde095a945c3a50829471e161863e8ffb13943fe4d5381de4a2a60acc151a9e0f8c6a944178a6212fc0b184171f6e149a20bc531238e148c20b81631c314abe8d18418a4d7) (ReplayFast.packedGroup 6 0x10449f7840f00451c5e0cb81791e9d1b960c08b648dbf005401c86870d120bbc13680330cba19542f285a90e2e2cf45e580df0dca2dfc2e18bb707c62eb41e0841f0f7a1ba436f8b448dcb037c37247178d0e0bbc01985e50caa005407383e70e2e2a5401c8b45846201c254ac3e707da1a2413686dd0dce1ef420f842307822eac70a8ba88e2f16a45a28b3b0b862cd4372c225027b3b6c38f90e2802b1a1c177861516be005409e848100660fb432a87170bc904f61778b5f002a0a0430a8d33002a0a045af86b90d0e0bbc30a86410066179432e86550b5233f438b8b3d171a114c5e583e3055204f45db40239f6e008a00acb5f1666037c03d8615052e017435c86870d120bbc17a82c704da00cc2f2865d0caa2a545ba83ed07ce11745b58b6d002a0f042e1841f089e2d9c3de8473055a1b9477981850dd92d7e1448b5f174e0fb4a0f8b6a974f2d7c14493f096cb013c09643c380a61a241e14b5f85120b1c54a803290d31a249df47178d7219cc1368281283618145d6845317122ed41f382a9175250642e18e030dca2dec5d58ebf039a095a212c057025904f67018bc10726109494f410985ea185474d8ef301064ccc14b40a7814e0b8c01582ef0ce219dc09e810905e61a1c2dc833d042e0c7408588691a7200b400c86890c2a2d945c993cf007208c41e3871707da507238bcb5f1d522d4a053c2ef0ce219dc09e810905e61a1c2dc833b024221a40168019003e009417a861501ce037c35c8689208e065c0a881c50932161c59e83c708ea1124053413d8cee19d438b813d0326045a5c9d31b113b170c32f471785de1a1c1798da705de34e44348ded003e009474d90eb005a006438b8b6f0d120f1c1f68b6a8e2f19dc33a811705e60bbc07f8d3910d237b400f80251d3643ac38b802d00321a24a1083c700661a1c32a85e528462e4c36d8edb11392e4e34385e50b522e4c44ec89d0b864fb244ec3e711392e4e38686ff044a3db48718895174e0d545c9542387da2d4aa10c86905e60bbc07f8d391bda007c0128e9b21d61c5c016801916ae508436d805d0d0e1a241e38bad179219542f28bcb07c62edc23984790b862f045e38b7f031e0ab4826542190d200b400c86870d120bbc76d803316fe0f1c2f285c3175a50761f18bb68e2f1a1c13680b101ce037c5a58b3d02960a0c5ab8b8d0b720c7474286ff16de08c438b50eb8d0e1a2424c85089bdb21a403682ef05e637b282dc6870d12126454b4ded8d0e369c0aa486985de006417a807710d1369e09f85b890d321a45928b658cba00ca434c2f305de00649ed813f005a19c433b86870d1221a41e385e5163e0f7c59085c3067900ce434803317912d76026807680672d745d9803305de1a241e08ded09362d92699c689052e43ac8d64bc3a0ba416c14b4b65910a2cac5de83e9179d00cea0e8b5d10d21a2417782e305e609b45d98bc916564f6c1e093b3283e195c02e841f0862005c0198b4317aa2f0c3e380df08c606143ee837f055e2e925aecda710d22f241f18bbd08da0bcc17793db1a6619c433b82e316ca0cec5ae8083208d2d96236814107aa00a43e34b5d9b4e2d0c06f82f305de4f6c18e886917920f8c5de846d1a6600ec338867705ea2d7419d8b6521d6379a5b2c2811de62dcc0ce82311d522d926d3c8690ce619c433b82ef05e618545e48b2b27b6195c9eb8ee5283a173c14b8bbd20ba0f846d350eb805e0074875541d90d20bbc17a8077003a379c5e4486985de0bd430a84810cbe21a41ef83ed177a2cac03b801d23bd21a617788691dca50745d9941f80a64ecaa0ec481169d21a630a84810cbe1ae433b868905ea2ecc1e0941b089e0a5c2ff886908ee3bcc63b81a8a8371ae434483c100b2113c1cc83c6a83312042298b391752380c3de842317554d163149344a82f44ac9b38cfc9a4733e41188c0e997332e4691541586be06741ac47eb8b061faaa09c5632592036a7f7cfef1ebd5046283855ca81f006c01783c69c0f3fcc703540d9e9a4ccc892540b8112021c79a54098a5e41dc9645407891615d27a6c083010e3d32999c017004e4ccc0f8540581d21cb2a01c083010e3ac2964c0cd0192022404292c89e8f18447a354018c2e378a9ffc67d0d02173a9fec20f049d4496041808720d933ee33e91248e3b1594295852683cf0c4c67d401380261c740f34efb8f963bec86953fb8c2a3c8a9fcc691227744ec85d53f785060ad41af819d01b54fd6229844f07560fec85253f3806205a494c53ef880a156c29053e984c6306c9ddc29701de029a6d3cda70679461e1dc90ba9da719cc33886870bd2177c11e85d4969f2cac5a78bc89b4f05345e7444d9da61ef219cc3390d0e276219cd3e9133611349dc8343067219046d39187130d3d4e8588f52a30f1a1c2f485df27de052c5e28b9b01d24eea6d3c44d230e4ee46d34339868e11349dc86b70672199c4858da7979e054c6d381e304a10ce61a1844d27721adc8c3898713a2275c33185d90c32274c2c58338a7e30f9c5b653ef8ce219dc9f7833c86731a3c33886771ca639bc3ef83690f520ce40fb85aea7df1a1c2f4820f0bbd4fb61f68b7aa7d717542ef53e9889a0e3c1b493b90d6e412c5e293e9265a198a9f4c1c127a3273c24689d6a77716a410f86710cee0c741078b81067a0a7c10081490e1a)) (q (ReplayFast.packedGroup 6 0x44006819918c900465eb80d5042a073c637400d98ba139463485a9030a0c7409c87090ea20f4c037800d00221b3c15790eb832e3162867c0d521de085a262c19709893dc636d86ff1ee1131662c8199098907d60fa86ed000a4f0a7bdd0ef005e3d7462e84e509c63194631847d20a538862e58f5c9a6706840a14c6f8462314247ac3e718b921ee633823d18ad1d0611f8f7a8e4b1cdc3a0834886df0c8c62641378d7e31a2099cc670266317409b8c5906de34cc62b413381e604cc629823f1ef6007403b413381e637ec628887b043e31bc62c93190e4a1d0c2df824718ae0e241908149189a04cc6318c59031a0d3427b813890f703cc0a98b5d00ee318c62d801d07d6204e6f38c6086df23d4629881310f504de09b8c691c42314c1b7900988e237b2710c0f31c42369c03b4e219b4e006c15f821718ce170c2de8c5d026e31a2637ce2106dd04ce0c682a10712054c5eb80e5046604cc3a38370914309b416b481381e637ec628821f26321c942df87211d6a091c62b83210556072409b8c691026315404382bd1142035c0c9819518de43ac62748a180ca4c5c6f6481381e637ec628826f04a90dbe0798dfb18a201940cb90b718aa40241238c57052209bc4508c5d026e31a416180db06de204a450c06501e642dc62a8dfb18a240241238c57054a072410f81f7032e22840fd87211d6a408454a8c690bde3d3a804c0f302a62d7403b8c63003a0f549c14e219c42314c11f85c3203d3886239846d18c211e422a806501e6065c54a8c691c42402462b4e21855a03cc6fd8c5f01023194630822701d231440e481f70292228462681fb1d02433a54ac2c3221a11ec01480da9143314c1928a948407063402f832900161bc475d8723001e080a005c00900162282110c64301d20a6c15f82bb18a631545a28b4718a222547108220a7cb0a6c15982b518a631640e6832921a3080c38290d0a7b70fc45eb53bf989a0cc462c53bd87ca318a947c3310286043c94741cb83960a9411281fca5db0cac19992eca6670f9c630531b88d6318494fcc67047e4a0e1f38bd69cd31394734527b987e40da878c139189943be2de8c66a1d74344626471d834a17fc38e8566a0531c9c62950099ec2054c62d83eb18c53dee2e1901f07b93db603280f501b52d8e1f383e918c215ec63147bb87ce40da153c07f054e1bc205ac14917ae02d463187bb07d231723ddc45507b605245eb87bb18d2118c7b68c5e816b05245eb8455016a318422c8c5d0dc73c9c197c3ed18b502d60a48bd7016a02ec22a8141065e31742328b6318c90cbe18e8b2f1e4e3d041ea8c5b0b521a941d1803b065e314c11586e29edb2e4c7adc14b07d2318a77bc29f054a315c77b8c549e9f385462f4eed873640a275fc14d18c53a5e26f8c4d0296318a734c1431899380e2e18c669bdb30fc6304da7847e319a47ac2c7026e31a416085bd047e417482a815318aa31441488c63029209bc626822d09c623d209bc36f029231346998c57026e314c11f887b82a6318c0798b5d07c2316a09bc2a308ce2d1c2d5832504021c9439485bf0ea221ec09b4d339ec2316c0a983e118c50dbe54a84e306dd31be07980651e16036c62681991d2d30fe1f383e517ae0dbe0a98c62844309bc11082d885b717bc14e807f204209bc75a87350dde0dbc16d4c2ba1de01da5e1c23b24f601da1d2c263035211d41d24ba7898a31625c9ce1518b92dd67498c4e912f01fc44b4b638af615923eac2010faa1c3400093c296bf3c746334b47844208a46338c5117ae2d1478e8c60968b319c1f38bd701e637ea599c43125052a560a48c4c913b06440c48c650a3e313a3ddc5bb18cd1bf676f8c4c8dcb3bb462646df965e1af22afc1570abe05245eb455f83420fa41f183e718c6316c630846f0af643c42af8019005a04441e284311ef5131635f8c64884f1afc62c43918b560e4423383d28213042461583e71b1904261ef83e3187d029e2c585b080cf2dbc5b58427166500ce29e8448802b0bcc1778015098a4f6c33886770dbe2c9c053833d00ce0654084905b0066195435c86730ce21a1c34485e5152e39a42ea40a7898a0054053865d1655029e36f84c505e60bbc9ed80a70c2a1b941088b930df91b969ed86770d122f0c82e86e502aa0cc41ac46fd898a005436f93bd164d1b7e262801505e60bbc9ed86710cee1a1c30a815102962c4419e871b06721b7c37e8b208dbf1eec36f87bd8bca197a37ecb130d0e1a2437e471b8b0a221237ec4e50a1215f459444c58d0e0bbc17985b90292054c44e82ef0f7a019435c86730ce219dc17a8615067a0cec0cb81091dca2d7480f86fd0b9e1974229871b152a2d4c2628b588e372d2c38d8b48952b0ce454a8baf17720f7c5e24a9589c613145d4489d82920bbc17a8077003a006c77286710cee185419e931b1786379c44e47bd85de0bd480447bb84222e4a38dc3df168d1bf6317837f02111b7e23d931b0b9600bc1ee4101803a0f72011c1010d9d005634480a70dbe1b941418083002a0bbc17a82e305e609b4118802302963c2c0ca87bb02da05e40da93b7171e2d345b181cb1d063d6c37e871a8f771ae40e284990b0e11e438b83f107d22eda38bd3e51789008e34385b90d121b94041806d0d7219c433b867506760cf40cb8ef10e2e1eec0e28c6f0a42) (q (ReplayFast.packedGroup 6 0x1c4415f871300fa0dbc62e8061189a02cc00f8025001a03f47a480db18ca11543fe47138b520dbc62e8061189a03fc00f80250056003406e8361026a0e9406d8c6118ae0f5c237846b047a3b3c6328c5f063a386a388c06102ae4c240158c670e2204d462b823d1d9e0c5c19d471198b2319c2de8c6905521c3e1b78c5d08ce1c160308c4d00fa061c07f80b30d9d18ee0c3807d00be02cc07f80bd0b7e0aa474243d7a6124ffc2e7867f022d044e089811501750e6e030832518990dbe1b78061189a0f5c1cd4623856a0aec62b8c55026a08a444b43d79c060f5a2afc061189a007c012800d0abd0f5e01683d707b9157e7a480fd18b23bc41948c5287af0dbc18e8061189a00ac06c821d07370c94629436f873611e46328061189a11540c7846d18c20d8407f80b308e6317c04086ce85971c1486342a980c20dba088c47908e631942868c5e821f1c4c3a387310e1e1c8c0e6832922a207ec1658f1e821b04d42d5886d18a22d145af8c6080c3018406c8111021e00b40998bd7021a3d6c62e410d965e0f5c6334061805a018408683d518b90436012801f001a018493d80da816f08ac5eb406180c20d84630846d18ba04cc7ad8bd680c3043462780610316319423c846f1d810186030847308d6317463083e707ca3afc5eb4061821a313c03e80b308aa02dc6298061017a1c441548c5901fe317c8698c6508f2317409f855e8acf142c2b344c5a06e036a1d2c01f004a003406e836101b611c463042a9821a0da4087835a816f04fc088810f00562cbc10e80b718ba02ee2e385cd0d0902de088810f0056087410a810d189e02cc05b8da717ae0aa405d818b18ca11bc99942a981ca21ea05dcb2f0e2a369c5eb8c6908ce018c10f807d017502de0158215016e369c5eb40bb9cea00e4633823918a102de012801f001a1eec06d40b3853602dc634802b017602cc877821c816702dc63480bb21de0c5c18e80b718d20e9405d80b3053600ac5978217043e0dc462b829d0542315462c85fd06620ccc3428c4d022a313c5d38ea90072314482a8c66816f0e9405d829b0056186415782a90546316462a8c57016e188c262860186e2085a262cf77041e18341b99398816f0a8c62b80bb053600ac31183a50552315430082af18b202dc62e80bb165e0c5c1998685097e2e9c1f18c5b1bd24cca05bc0b718be11cc1cdc02d07a902de1cd80b718b10e6e05d802d055e2ae205bc63b063a02ec05b80ff066231341cd8bd71d0a1c0436984c508f611e46348c650552434c409cc5506aa313a262c0bb005a00942628c690b960f721cdc02d102618ec05d8333062e0e6a55cce2118d10e6e1cd80ba8c7702ec14d802b1c0608721d2c0bb053600ac31d8c690546315c1d2862386e208521d2c0bb0c7631a41548c55055e31641aa8c4f005a009400f8019252603fc006831d0662313408b84bf074a31747358e2318ca317c869870f1d3a3a4a1d2c02d004a007c00c80bb0c7631a41548c5525260abc62c83550662045c25f83730546315c71d829b0c46317c20e83a5018e4c6c1834623805a009400f8019017618ec63482a918aa4a4c1578c5906aa0cc408b84bf00563754626831d189e0a8c62b8e3b050a0a6c07f800d07f6188c632855d1e02383463083df1c56316a311c50d09ca386c3118ab88c7718ec238847b1d83318438ecc3f18b918ee012829b003e02ec0168019165e4a4c31d863f0e2b1714980463b805a02ec14d80ff001a044425f8115189a10746278c5f0c7e16a42e58c5d1df6100e2b38c6481770a6c00f80250056003462982ad053e0a946348c5718aa3b0405d826b1d3618ea05dcc53054a31541558c5906aa3b041568c69001a02ec632871d097e159a05dcc53054a31541568c690bfe317c2f582ab18b20d5462780bb01fe00b428690d30e2a1d8c201839523be3172760cc53055a31a423d8c5d003e37b41568c69001a11c477b4e81805e0f6273dc2ad09ca16ac868439b965e0fb462d839b07ce317463385c307b10a9e030836104560c8473d8723054e063469bcc4d02960fc4631419d856206725bac2b71d811f4662a81c704af0aa412b44c5801a0a6c1518f6d18ad068674090c6801b2e9c0d08c61001a317406b86e286c3039c5d3400d83423184941800d189a05340d093bd18c100360d08c6108b200346298133032606640cb8bd7189e319462c80e709ca1f420d0cba721d606840ca8c4c83430034629832906c2003462987071d0208ac0068c530652319c0c280d5108e446473d80e518a2315462b819d85023b62008c6570955003600886ff001a31640ca836f06c104d60728ba6801b004437f800d030a06840ce8b75189a40b462e84c5026a31a47bd9034974f04cc5eb4b75830a06840ce81a5189a40b469b8c6480231b6c5ba8bd71b4e00425bac01118ce08f411c8c5718a21d160729378801b004400687098472319a006c01118a2003443d4371847a319a1b0c19503260dc2006c13317ae00e418e800d030a039403886db0e8a1bfc384836118b11c260d0819d06e32dd4626436187120a841b8413987b63172037c5c3042d00460cb8c590332319400890cf026d00460cb819303b2075c1b0400d843e04cc06a8bd718ce003482a8c6e801b319c2de8c69001a31340d081a3174d003663385bd18d2170c62e846717ae) (ReplayFast.packedGroup 6 0x129a069cec118ba319c32e80d3033b04cc5eb83e90956161463140d398ba0aa4633813317ae03641b780d3033a3b74999419d833a0bcc61f828b18c10dc69b3876f052d0a2e0998bd707c6316c21f84a30a660f020cec2a906de0364633813317ae0c0c32e9332816f04cc05b40d3855231741b7813317ae034c0ce823103da31420cec13317ae1b7c1458c6e81a731740998bd726660aa41b7845501b2034c0668c67001a04ec32e8f0108d631a41818c6518be09b432e839118a60dc4628819d18aa17bc3db4391872a0e441e9874b0e9e3ad42df839b063a080c05990f087373b3c9b387d08723139474b437184da438c0e487211d6a17a412b8f23050a31521b7c0d901a60334633813317ae003410f8243047a3144629836f18d2438c394875107ce3184780846b18ca317c3e58e9720a10dbe099837117ad0aa60998bd70552314c1b78c5d0b5631a41b8c13b26650dbe2d4836f1e8231821b7c13317ae16a41f68f8318b50b660c7814b18990b2e03580db00520f72154c5a918ce08f41548eff18c10aa62d4871d056601ba137ce65042d088613782d8820301dc80f81008407063c0c893be80df319c11e8e8100dd0686626818d0dc9045e07d81168277319c2409037022e318c0998bd707de0fa462d8c5d026f0e5c88641178ca611c478a41158dfa2f5a087d37718b502f62538535095502ce1988426816302c41f18c5c81630acc0378c6680c303f45ba401f8016009c00b80290112317c633845f18ba16ec86f400b86de317405e8c4f0016119422f845918ca317c630851f1bd5002e1b78c5d00163194030801f004a04da030c117021e314c1b78c5d00c23134059811501620aa463485ab0406316415a82bb18ae31545a38221112a3184394875120a20e4462f8de918b502c606c8117021e314c0058c6506de31740308c4d01fe02c41b0813518c2315c2af82b7056204ec6348c550e0e16ac0d042a9822e043c6298061189a02cc07f82c3057a316462a818d06523bf208ac117021e314c0058c65017a313c0308c4d016603fc28f8c5f010204541548c69058631640c68ee88553045405e8c4f0016319428f8c5f0a16045c0878c5306de31740308c4d016616ac1018ef518b217bc15d8c54822b036408b800b18ca018462680ff01620d8409a8c6118ae157c15b82b1027631a462a87010eb6045208bc36f18ba018462684e318c6002c632801f004a045c09bce471bd9045e06c9052822b02f4627836f18ba142c28f87d318bd043e08782b918aa01fc05982b318ae04d40308c4d00be0afc62c818d0dee1d8c1608c6901b2002c63280bd189e0dbc62e811509c6318c2be910b1c16317c28587d2822b043c1598c57026a018462682bf18b2063415c8c5500fe04da087c10f17ae02f46278115005a006400f802500562cbc6d38215042e4a9c2db8c66821f0dbc62e83e70016319400f80251c8e3182005c02b0016314c08782bf022e0c7410a82a9026a21ea154c0bd189e043c1aa8c5500fe0184626818f06de31742728137816603fc4a441178016314c08782bf00c231340c7836f18ba139405e8c4f016603fc08b8ebb00fe0d5462a4117805604d408b813718ad043e0058c5300563164154810f026a315c1598117026f16a4300410f98b20dbc62e80ff00c23134154818f09ca02cc75d8371026d002e1cd810f18ae0dbc62e83a518d216ac1658061189a063c27280b301fe045c0058eba85970dbc62e8061189a03fc15882b518aa316419482cb1e410e960878c5700c231340c7836f18ba139405980ff056e0e944a48371817a313c016807f010231541b88c5e821f2e9c09a810e86e311dc2ff81690839043e0308c4d0166063c39340bd817a043a086c459206d02f60868c69017a314c0308c4d030e02cc012800d056e0e941b88f6d0e4e2f5a1b8c10d18d20dbc8048c5c821f018462680bd18a60c9462b810f06de317400f8025001a0dc462b81350e090dc622a84590989043e09a810d18d202f46298061189a061c1b78c5d016603fc00680d905860af462c8c550652043c382815d08ca142c201410d817a314c0308c4d030e01f41b78c5d016616ac233837107ae315c09a810d0e1e2f5c194862318b10f5e1b880d906de317405e8c530b560184626818701fe003415882b518aa31640e693e5065239ec27187cf0e1e3194631872106c21b4c6308e3d02b90dc61b78c5d017a314c2d58061189a0dc4192811686e3018462680bd18a60c94387411786de31740308c4d01fe007c012800d01ba0d8406d8c6108de11ac6328e1b18bd02f60158371017a04d462b82b30c0102f60ab837107ae018462680bd057e18ec62c40bd80fa018462681870166017c0ab837107ae02f42df836f18ba03fc015800d043a085c18e8317253e3aec790811718c2138c63284bf1dde318a1ebc36f18ba018400f80250056003422a846708ca31a463282c1043a036c18b8117097e3c1a1b8c15706de3174030801f004a00ac0068711057e1c4c1b88215063a0c5c08b84bf0e0a115423280db1e0e31921b8c37118ae055c38882bf0e260184626818700fa0dbc62e805f016643bc63483d71b4e119c11c8bd70dda314436d937886e300ac38a83711d9d1c5603e8061189a061c05981570e220afc389836f18ba1c54630845901fe0c74367471582ae)))) (q (q (ReplayFast.packedGroup 6 0x316414e8c55054631a414f8c53001a031c59785cb25da376a000c00f189a003406e813317ae000405c90372052000c62e845b08ba319463485cb1e6d000e086800c8003003406080bf02662f5c0058b2f000200146298003043e00241958333046608c462b8c51039e02d40588c5a8013087c00680c502662f5c10d8e7118a208bc62b8c6701fa170c47a8c60800701bc000800518a6007c0078c4d001a03740998bd700ba39d400180390d9e314418e8008800b000400f800500df00340078c4d206e063c632813317ae0fb462d8c3f066a3172002c0b318ae02dc0078c4d001a0374063813317ae01743788e7511721c8c00281fd07a216a409c401f80fe01f44094001801a000407c8c56800301bc0998bd7000208bc114811518a2073c6294001801a03740998bd7001e313462c818d0002211c629400180de04cc5eb800100723144004c1cf001a031400f4001801e313462c818d02662f5c02e800d01ba39d40378c59001e313403f8001001231540698c5103a204547b88110822b0034062813317ae087c114821518a5044600680dd026601c45eb40d398b204cc5eb8009001e31340c6800d01ba0c8c08a406f98b201bc62980d30222316c005807f18aa075c0408c5f001a030499c8c5100120c740078c4d031a03740998bd70166315c08ace851d1a4de2088c00d206e04cc1f68bd681a7003c626818d02662f5c18e80b30d92315a05ac1cf1dd902ce07c800c80df003c0fb8336803f1c2410a400f8296003481b8c6302664f6a006c13317ae034c62e80b518c20034007847918ca063c69b400f816a31840698c5d02661b8c5eb400d816a31840998bd7065e007c0698c5d00de02cc629829f02662f5c09a805d072e003437880811e9d00360698c5d07aa1c8c0998bd700ba01bc09a801f0166314c14f80d318ba11cc62f80810dde1b4c114847918ca413439980b518c211ec634864305ba0e0c06c811518aa003409d8c5907020c741aa81fb189e003c088815c827701bc0598c53053e04d40998bd700ba034c62e847318be11e4632904d0e6602d4630847b18d2190c8544115816a318400f80d318ba01bc0598c53053e04cc5eb8229026a01740e6889720ae16a439883ed18b60e5c7ef8f5d18be31a42f78258816b04ec0698c5d016a16a47a040b5816a317c63480d318ba11b4006806b033a04548178c550bde02cc62981cd00de0a7c0998bd7045222543908eb504b1067605a8c5f0102067403780b318a60a7c09a80b518be02040998bd700ba007c0698c5d045216a46f88c5b007639d20cec01f00de02cc629829f02662f5c114813500ba07d208acc5908da00340c88eab18c902d60698b92803f034c62e801f18d2118c7a7401f822a319403780b318a60a7c09a813317ae08a405a81a118b2034c62e806b003e383a08ac06f0166314c14f813502662f5c11480b5034231640698c5d00d6003422d846908c231846348c5f05863a8205ac00b001a02d2069c00b001a045405c80d3016b02d40a14115987e31840998bd7022a0fa4631814b189a063c632846f20a504560598c53187e318408a806f053e04cc5eb8229026a002c00680d302860c743ea41158b5604ec63440d380de02cc6298133022902ce0998bd701a6318447a80d318c202cc06c813317ae319c2b0832e81a7319c0698ed118b9034e05982b918aa01fc15f8c59058231a414d806f026a04cc5eb805d08ce072c0698c5f16660e642188de90bd60f1444e80590dea3144398902081a702cc15f8c59057231541608c6900de04d416385ef01a6087c11c83890e55034e05982b918aa0b0463481cb08ce0afc62c80d900de04d40998bd700ba034c62882db0c820672069c1cf01a5072e099836f17ad034e02c81f0816701a4037813317ae00340698c611d42317c0e58c5d046602ca0e5c0d318c201a4006846d01b600a463385c31ec502ce0698c6100d201bc00683fb01663194237933501b6315409d8c690bde072c237813317ae2d8c25541cb8276319c62a81350c82196475c860718a208e440440b381a63184037813317ae0fa4633813b18c631a416c82a3072a117c040813502662f5c02e800b001a1bc43a681cb0f960f4c62680b31cd1072e151813502662f5c02e8f7d0db616a482a937918a1034e63380d30e39043e14e822081a701bc09a813317ae01742e190dd1e6e31446328039045e116c0698c691d020a8c10e82031fbe317c0408e7481a7170c006847b059501be62b8c6701a6043c62982b30b8601ba087c13317ae08ac0878c6118ae034c03582a902662f5c00681cb18a207bc62a88950e423ad41c8836118be022406d82b7056a31a462c845d054d0d860e58c5103de315462b82a9112a1c8475a839106c2043c63080d300d6319c0998bd7001a0fec22b82a718b20ad406d88070b6a16ec3058c690bde20221c8c1cd06c2043c6308c5701a604cc5eb80d908aa11cc23d82a718be31a462c8257071a1b320f7c10f18c2315c633813317ae07bc19741cb821e318462b80d300d60aa40998bd7001a072a1b0c10f18c2315c069806b0552319c0998bd7001a087c121823d18a2314c0e5c3610db61c340e590e318aa31a423d8ef286c304cc5eb83611db5043e62b80d318ce04cc5eb8b2f0cba11b405e84ab0b0a318c1f7810e86df0f8c62d428b8862) (ReplayFast.packedGroup 6 0x3643418ae9157a1a5c1b08909042a29fc24291051b5617bc6a4826b06263a4452a4909819a4a4a1b0c0cd0d0636ec2428a7f03130854949411d9c2a0f5423c8393018e0f648ef8de7023a06245748aeb091a18746dd41899c2a0f5423c83930d060f343468189209e0eac1a88ae715764fe45714351891a213a0c4c39306c238c208ec3930d021a0c26186030c22000c30586bb06c2136c651835106ae249c6bc8cef1926062408e41b780d60f540668a1d1c2a11e41c980c707b2477c6f385050a0613ac1e68909118a06dc46284eb168e29bc55a8b4494df15242428a6e968f13ac72987df0eaa2d1c1f941b78d021a0c30189f90d7607d426d8313075629e40db884e94f312342438a78968f2ad48838549076629ba55ad17f15ad28760918129006124261c985050a0613ac34180031212413c10a83ab24aa3be45a28549143a2af455a869922752d1656b88c515664fe456d49098a7213440948127089630dc22442fda52e0bf2399c0fb0e651bf634a86fc8cb319644844b3389de46fa2afc5dd0abd2cbe14f902a8fff1a5c8a140a78d1e029a315c60d0c55105e01584168f9f117c3ff443f8a661f3a008c0fd00210ace159843e961b03d45e1401f81fa007a167c539059d2c2e29593ee95b308ec9b24ab98c263d9a55bc2f326c129f623b915c94d7088c98c49ff8c2a4ac21c9c52d1f3505de0bb839293f318349c849f380f64dba4f5c319256d04c622e8130820b017c08244178032105a4f0c31518e9275630991a8938f0e5c1d084da8ab3156495c49b79c2a444422749a583da07c40e880ea82b70eec4f2411d82b6327408e495f80aa394237ac05f031a1bd221dc053073210ec1e2428b88d60a2a440c0e11101252628f8e1283af19ec891410983ae04241f483e507c230a20ebc1d712920fbc1f58c30929336041f88c2683af075c6c1491d8a6614042c34809857e086a3edc3b909f64e92398c4ff211a1e543cb87a10fb6488485c4387870e280439889eb13aa13d42a4838714021cc43fe89ea8a1f15b4287848107f600ca403c4b11f3d1e6616384810c991c467fa8dca870f201c40e87310e2227ac1c389ff0d8e18549a989b71ed227848ba89c6870f1cc44f58387138e123448e8731100e20743438908870f1cc44f5848d1292202439889eb100e26942b687990f261b646eb864d070e460a4a4c807103a1cc44f585410a8a44b44f049238a92441248ec9b707624b644ea4909a802041a44bc69f07a2162c0fc85b0900f225c4ff880714021cc44f589d511eb152434b8e66900f275439889eb0a92225c40348418c2e0d5c4209292901320244ea48d9876a38fa45cc3d1113b152471f48978e621c448b389d510121cc44f583691fed21ee2a291048b7f185417985bf2561213630f86e48e531ca47164847895e46540f748139bfa11bc0618564900f201c4ff48098e6213cc4f548078e6227ac24688070fe64b544fc87270a0a27cc80c89c6900f1cc492b89ea900713fc3fececd1ca51f9e10881e08fab123474347d38d3e0f4499847d18c3e33d48b647cf8a02135a3e5c729232d1eee29985011caa1ede8618f4309ad1d4670a8f188e9f0f7c38e46498d8638d4324474d8d2e491a3a5c4fd0fcd1d1e2c5911a8e6711c4037473183823812395c3d91b451ca690885a08e4f1a84358471d8b1616b238ac1f91a691c4e27e81dc83af075c6cd471192be0d9c08388d88e1f4e1c25385868e131b3c6e883588e0f0f041e380531c191c165008909068e2692381c7031616188458647038c3a187c584470180f60174381401188e2004237ec59321351bde2c5916d0de34cfc5ef46ef8c3a387485d46ed8c12180c15e863c8dcb31cc32241a18c3e0682371c53909a91b7e13481e08da70924367c2bf04391b368c9879e8d93162c84246598c1e378a31dc0b90cfe4d7a311c3ab27f118064ed89b107fa27aa2dfc1ed03e2185476a45b79e363cd22dac3b5076629aa2b0c6510d79157e17786608a2716f49ae400f88c6003a262c4c512460ec448e44c5876a2472230c5db2201116e9658eb7217510fe11d8216886b01540288182884f36d46ca83ed188d107627b83d1109a397a201cf05238e0d621ebc6111e450f4e30a8f8a874b042c0b5439b809e493a1c9c10b23550e468f889ee86df15148084361891a121453e43359a4608ac1118bfe8667183c401432f8b3a02e2184c61104c60a5a16dc48b0c890b6629c84368597184c6ef42b98c2a07ac66c42a989724c1a153c60d272233f46fa90ec84b3050418991e2845318541798666844318b47a24215877e413a101c617053101a604480690582494a0fecab70a922b620fad20915b907be33d86830675075e08483ed1865072e1fe83090a2506862c5934c833b18349bd860282bb0a9444b413b896e1a347e784db09d604e61d5913a826b186c322411186260442022c4b5008904ce1d583fb1ee50456278915882233eb48188c77256904360d2856481bb1844131860881a742ac1de80c18062167413480b9881a3d6205bc0311baa0ef49c940b58c1e185c08340b381e20292058c617240101be1618e8a803f0adc32b8304801f0e4c819400d80a63202005c6370c7a11dc304400581060012004c4350155001604f92bc8007183c7bb4001801a40dc0998bd701f2315c47a80010542)) (q (ReplayFast.packedGroup 6 0x89c5fd450d8bd2131639385e288430c8c1908cba866314cc2c3432b924e3492106cd1f198a0c84659418b866619fc7d7416f956a331a098c6111f663eea089c1e31fb104067ed895a81ff152425640bb84724faa035c3b3268d019629d84dc808303cc0a98b5d09b9001e0038de707aa036406385cb0202199411d8b0d0cbe436c31290fa800f172c035810100ca0cac039823b0412010404180311c2a0f546f3845508f202ec35b86890d0e1ae42248f7502da06d42848161000d02ee1ea847908aa172c195823b1c2a379c0328073041201040418031043e1734035810102260834098816d000e02ec3578508800f00c407f8e0902de2a5c6ca8d6119e236d46e08dbf1b5a03a4151850d03161084003413180ca020c01885cb1c2a044c2e385cd07aa035c6f3806b02023dd4756826d0c2e0c6c1ad8449251e14e43578a970a12358466e8cf11b6a370402f8187026108360da8f751d5a14d478c404180820f52047c08522c101061958209041a083c11d80730b8e172c0358101046e0194066846d08e611e470c844b01fe054c704816f0082044c35b856b0c060a6454b8e3b12a101060a9814f08f211cc236808f008105be6ea8ab2811f054c70480d700ca2a5c0e08381253101060208ce71706354464f808f190d010664b8cf11b6a32a40b780410dd21bec1988f3b1a1d0cc63858dbe8237270c1d889b281771a2408d8dd501750cae569832b06622b62260d2a3244a276a198c5cd02920e3456a432b95a6084c772823700d604040328adb06620cac079814f02a6065c03b8e09002e006406d846d08e611e4262856b0176161c2958533098115ae35c8586898b2b7405d84c5198235846ae8d650ad613844e744c5889613147f384dd0a762a8490181c4898b2a5c6898d95045a131256ec689152e2f3a56dcad30292173456ac31306752b4e1ea80d9018e30aa563c6bf1aed254613989531b162542035cf83009a4ecc1cb8065078e3c9c06680c700ee08246ea806b0175124e6ca8da307be36d2049c093092508de11b87cc958701ec0408c708dd701f4751451d8a3a11d4945400f8eb6003a049c6eb01252af66ea84da9577138c2708d56956b2ad427284e11ae12ad66b984e31af52ace50e84d8953712fc25e8030811f038401ec03d011d2a4607c838d060906660cc8586844b162c3bb87a50eaa1ea42d283f5044a16c2542c6a31cc5111e2238f7894ff037423b8f9494ef191c1638c1b03c63fea53ac99706ca232a250c4a10cc529be54d8afb15aa13b45584a6995e2152456642618c221674130860494ab3744302413180fa04c23a0c2631d61040611f87410b8600bc08080c5042d28f60439136942729a41da8a8492f7166c2ce8a1c924f0c946654103a5263fa2047c10302de023a48fc0fd0955242629a849b0cce113c07788e691d7137c2708cc491cf113c365844891c713bc7178de507e5213e3c9856c900b09842ce93029007103400146c58d2a151436247fd8e923a9c75747cd81e63cf23bec01726fd1806016801d025917b622d838689cf016475e437183d207ac018436181be41ba1abcdd720910d468d38996836f2bdc7ce8af88313126c3334139a38226ea035c31902361a0c0358a1d2526136418d83130236015c02683d501ae47f208dc3190235047625a8138823738541ea80c7019a0f648ef85050a0613ac3408683079a01ac50e811d0236180c4fc86110006182c35d890906ae136c8f48313075606240db897b06ce23aa0dbc1b7096a28942a184e70efe1e5c44d856d090a238a0dbc97906ce239a0c4c361139e1a341a889d68273153c273411b823a140c282806b07aa033450e83710312046c275860106160f3425a86910a9e139c3be87830f0e1f343f988050bda373208dc4eb0c021a0c08d868d157e44ec1d583b3209e29c208dc68d07aa11e406c80cd07b2477c6f38e1509d601ac2a286831cce4a9409c8e91211e29cc4b6811b1bb206dc2ec891e827329d48278139159918063008ac30a8a200a300c3cd06c31a4425a854f109d062627583cd03122b4c57c84b50a861a5c273877f0f2e3f420c4ce1507aa11e41c980cd1bce13ac18583cd00d6062425a8361118a1a5c273877d23122bca1b0c06b1c2a379c1ea80cd08f2062427586970a8612d41858683079a01ac1b084e70efa4a4c3e682150b1a2a2a0c4c3930d062b1c0c487fc86e30f54066868300d6062470a83d508f20e4c6f384eb079a0dc430084eb0d1a1514256484f89ce1e0c7da46018ffa12d42a186011522423434b91988ffb39dc53b88c5247118062a184b50d2e0d842738a3d0f061fcc8a7831314250dc670a83d508f20e4c27583cd06e22be456388c515061a5c1b043719c2a0f5423c839309d60f341b88ac30a9e1a3425a84e70efa1e1c3008dcc86e3273c275830b079a1a4425a83710a9e139c3be87cd0b1a2a021b8c69109d60f341b84361896a0d821b8c4b50a9e0d8663c9074823b01ac1ea80cd143a385423c839307b2477c282850309d60f3408e8ab315be1a341b089f900062b7455a8a79109d0d861c9868315b62b5c9fc83ab209e2ad20dbc6810cfa17443328daf0bde352c13590c506264a4c30a82b906e1047670a83d508f201ac27585051bce477c0668a1d036e0f6408e89f906c213ac3fe4909924e452c05543618726) (q (ReplayFast.packedGroup 6 0x206e27e84f713791b5627f84f7158116867728f610531144605f80cb06090eb630e9094861f14cc02085a080271a4c353801324c24e5c9144013a4c2208440d881f13363a4c4648345148e14cc28186930d4e13dc7238de10d520eac1d983b7075a1f643eb84d502721e8468f8511038e0c3c1b380128b43140c4318155097606b40a145118b1a168428886d4948f3a4c34986a7148e0e4446492610d521f843cd86a71d424594751c48d0ae93a8635487d90f421a9c89790bd06ce04e4914894f0a723e4274fc31904be0e961af941507493a4e0da8e929d3b0ecc89d4e9ba17e019274bc1e30f313a4e52386930d521f643d987a10d4e49842c68de12176078c1d58b5b0bee44bc09c4e8d86ca234a745c4851371384e70981a8820705840cb81029d0b200462b80b09d0323e40f2894e8f331e643fa4e7b86ca231a73bc363129909fe30e8e43231a4a0413f8644826b123409a4e75891a2a02735cbfb04be439a3a7c3d90742135230dc61b0e9e04d2734c10711d92a6e8498a9a8cd713ec335411d8d2e04723e8c6950fa138ce27a8e32952314c47e242b5856a2a422afc6150abd317e0638c5e882f00b420b4ac380fa2b0a167c4b9059d399602e8e7498cf020c63349eb804e27aa069d07101a5318e94b8c629ca318449f44e4789ee4fe216ac0e505a920a641489fc9c7b4a5c99b4c5f819a317a62ed29718b92b4e34d8ad28bef2d8c2fb8f728b1f0eb42c785a09c6b36346a886431b2d220603d88808c4713dc3114e2b868a264a104c95306c626620f0c20903c138a62458e28918318743ff48bd91823e3445e41e184be0782707ce0f17f538a630e923a9c1f097c7074ad7a20e2b5a711c36b11ed0ae604e82b89c3b059c70d85250d0631da70dc1670a4d385e00d81e92645133630a84cd156d07f60fe8545239520a6414898e9c23230c1b388f28c730be4128824f0c720afc1c74e0f8412439a677ccef071e1ccc3334e0b899a0a4a6efcddf24d5381630b8f6a9c0725841b388da9bdb0ec45444deb8aa617426f1c38f03560ba26efc0f10529376e189901a9bab25741b3810711ad36be5fd8dae9b9715049b84dbf828e075a254c0c501b212a26ddc0fb095136be50e9314915314cc23e88a89b5b08843324d37866e41749268604828305041bf833686f70dec69b4dab82aa01d48b14da79f6e06a2266c4cd0529362e3e681549b034c94114873322cd35ee24f849701b535e687380ce84df14ac35e41ef83de09ba56bd08b15ad35ce06192949abb030c9724d598c1a18a432f4d578d1212dc3424d4b99e200c26a4c5210d721a1269bc141066d34d61be837f01b534a635b8666989b33c462649098c2624221dec5391a3e135c26a83bd1439347e29c84b917f628741df84dc99f7166467d4d0f8aca067c2934cfb8cfe165c50e84d699670a4c659829499eb184c9344cf1a72a135a677c6bb0cc132060938c8099b312dc66c4ce7834a036a66ec31306e6482c9014317862e4c2a109c2130605336634484cb1c2d332e09f803085b7187416d4cc998aa31725c9c53d17252ae62068ab8998b18a47e041898c260622661c4130c052d7e30e8b5e8a2b14f428a4cbb8c6618d406d4cb380a207c2162c20b05892a868d986890a762a8217bc2f705ca036a656c79f0f22477264fcbfb09ad327635d829885bf0b7c17680da9927057c1704c87860e0a423ccc7991001320609580b6938f271c67d4c7581de0c1a154c67f05512af60e180da815703bc05540cf819e2af251ec0cf1479023e067808e9567033c559497b819e25ea4afc0cf12bd0dc60678370943b033c50e4103819e040a399c0cf0e652106067884098e7033c93345b7819e16da2a9c0cf0aa508860678220952b033c54a4005819e0012638c0cf1d410036067800c98df033c7764c69819e4ce2030c0cf00c101be067806e816f033c05b4c67819e4fda632c0cf254d318e06793f298c3033ca094c5f819e384262ec0cf25750b8606782e098b7033c95e4c59819e45ca62bc0cf190131560678f4a861b033c1864c53819e4952628c0cf2525313e0679114989b033c7864c3f819e42da61bc0cf205d30c606790469857033c74d4c29819e3b8a613c0cf1c8d2ffe0678e0e85d3033c17440db819e036a018c0cf00612fee0678dd497af1eac88d4bc395ce3e525d3d121015603bc3314b93819e028c4008f731d3e060a543c23318091f6e30b8f228cd70ee43ed86690cd62a1c2d04b83a3f63e8228ac0a31ee6060c1fd851496eb198c00a82ca96c7185c051829696bf1b649d38646968f0ef41df80c0968b1a247f14b2f819e4d7c0b48faf081a18341aa85b70c0e383c24f80951a352be6131908301b9034e06780d3077e42aa41cc83920612bae575835526bd2bde23e856495d7183c20680b90c0e165479c4ae99f5e19fc297840d01720d5429240c1819e0f149af816901812b9e0678f1a95c74214908915895bf025c3a04adb8a5e3a9254dc0cf22823eb412f8a9a95b30ef4371472f8e5e2cba56ac3e31a512b4e2c98e28956b0ed465646fb89f23d4a067c6fb019d2a867f181068f970ed42c587ca8df7070437d49db8a5a3f1a430c5e110c1254655a8cc8924f0eac7f347f58146080a385c58b20d51bee06781b50fe917362c583d10b423ff45ef45c7998635642718d628ad7) (ReplayFast.packedGroup 6 0x385c7ba86d2a09b0ed439d5047a2da137c5ef503d8b164552813d02724fd3ece7d988faa07325541b388cea04f0774465461b8c3644bc4da4ef19ca631943ec4abda52e2af234ec58b0d391b7e2ce86de83c316640f043158b320c52597c59b1de12b6625c8ad8817702ec2f44aeba522316209dc52d02752ba60838e02899b0bcc26641e186320782375cb2f15d62ba20c3c1870dd52b763438adc86a30d444dd4041829e0102491c697124521060428840883b1a4420e4c6781de319a7bdd321070d35e626d805b1af13ce681389b89ca30eac0674c938c22306c18491a5010602746498c5514fe1a0457381611f75074e1318e511ef63ce400c801d13b640dc34081d31f7540de06e8a7f082940ce1b991669fdb1a247f64c9384c62be41ae931d08ee324a430d05d10c140be30882631f2a505465d800aa05b1e848978386a057186498e5029a30e409c16d89c0a04f27b433589c89fdb18447f64429a26610a277ac61f212910a627f908d090a0ecc89785450a9210a477a83f298cb42bc93f464f97c2425c4ae42e9a0420ba4632852108fe19d432786bc98cb10440d442e985d23192810c0850112149239dc4fd0e75407e5ad88eca02310441c95009a12a4ba440ac61910293aa63f3881d14ea483c8c284870c42164c27b8ea9243217c41c2854107f60ff41c98a449bb71aa43ec87d70f66375c6ed4ff590420d1c3fc4fd9840e1b7a6edc81d1bb6483a3f3c6910d1e274a28cd2310e764a6a12cd20304b205ac28c86bc862b0c543f34fc98aca4bdc23e86629f8f27244de92d513811466189851924052af60d78abc9f8b260c4c5868d0d5240e416d4fc18fc21e6c27d94069c5738ac4854fb792ae0d9c4684fb5a3aa240a6a2cd45068a37227d9c34513053eb60e182209f4b49fc27d8f9091973e944654fa189fe27b27cfc4ff13613e6e27f8f9191a63df61b38958862313fc188409381c6024a226c44d06c13dee728805306113dde0d681bf04413dc60aa819502853d9e0798b5c8ddb103419986ed0bfa11c44734f2f9e5e198a7aec4fd1ebd15660c7855891630614458462b8c56036a7adc0c325c13d3e43f86530211321e0438083017e032c64344a98952479a2f3c5090bce3582656ccad20cd10d621a92c48d3b1a740fc932b20d13b7630a80c505c60aec7058295088a198a5ebc58d26522f5a75ccbfb2629305660a8edd1d713d2e1868e0c874b098c1d24e75890e39d27a4c147066d3d1633f859b20fd3cee30286070b36105279cce51009e0c22546c6a90fb21e842d38de120062a32790c0171e41128617d84a0814f0f440534f3584421812790c029078e4c4278dcf1b2815104e01884130b6d330e6c0808715ce330c01845af8b1616ba78fc4811c713c6e33f930e9e33183c7b544a1a1b2128278acfdf1e6e0e4a786c0d504d650520c5c5410c32062a783c61921693c161ac941507013c0623693748f8b135c33d87c48cbf41147a0865e9ad714149c44c1d832a1eda2fcc59d0bf125fe60e8f0112fd30766b58c1d07d235b2780c3ef07c2307a77fd24508a117e657385f9010e3602779c07304912aae06c923c95532aac55443a98cf619e41d445fd818a031c31e45f98c6e2b9c2fe85f901963bca77ec2b70609367e08482450925361e93a91908927124c6cf8d9107ca361a6cfc3eb07c2367a5f3d1d707b52b565f38ad49df34eec1494aa79f961f02536ca6d1df22a9a77dc50727112c26801903d16113be61d883b5151529b61d983b514d93bde6bb8c2307ce35c24bfcc2307c635c2478c97f06ce23c2172c38f05ca06bc06d484d8d2a2132779c59b1b02386431e4ef188163d62777c8c51b851f963f287b09bdb37b45524a6787660ed4533444b80520f1c0419065011202fc06680bd08953bb612885c304913ba6346934686070364063830290ff21fc9864ee3a1ae1bb276ec3ed07ce3532617c6991d51109e2138c2f07de0fac6214c2f985e0fc46c84921890e248276cc09909553b561da92d89d9b1ccc1c74eaba11e0f1260cc60d0c524d025f3c32517ce3aac60c8be89d83178c35a4ebf9c2a477c3054e8f864a34ea624cc4904563502005c00b0c0930b66168fc918693606302860701122b9a369c5d90da5348602b83c6998f41e46c0443388664bfa602cc05064a0c846634c05996e348216ec2dd1d1e01c228cc5190d092b5656a8c04898b131435a476f8ede39c41c74ebb9b2a311c98683ed1e8236d248fc46d123d349e6f385d499e705ac1af4c09846608c41158cf2980b302460283df180d2b5656a83ed07ce349a56acad51a5d3ae660883df18253aae1f683e319a51b4e369838e98cb31541c748ad891a3192000c3611e7e000243fc8ad10fd3aa630e86e49d2f37046b086431b6907d690481f4958b121454941f5958a153c0fa4c65a5c61932504c3b525d6465a471c3b111c5237e3d087b321764b6c73e4623a04e154c63240138026188c5048e9706ca237a74bc1b51d2d3a9e27a869101fd39de73b89808c47188c353922922f21a349cb4623a2f2004c74b8ea50a06049c4c3862300c93a9673d89809d4313640aa819521853a5e009868d130e262c4c8c4f501fd004e009899089e313c45c14e93810e020c14b4ac187563a5a523c5930c42446a431d16f170629d2009c3430025040e62d81030061)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7041c9860f1ca61f643eb87871bae034c7db8f9124fe12cc40a8681265d034e30782eb04c6306ca018b2f204a07ac6648c5d080e0da4996860681830e4c09d8013038641c425b8c3d26be03045a38169025202cc06941c38276004c1c981c31c5223b20e1c13b00260e4c83d8c3d11d904ee1c9827104fe04ec0e0908f070638ac6a286ea82770e4c138827f096e41c4847852f03860b941c3813b09d63f9c7d083ab214a372c22d413b84e20e4c13f838702761a3489d83ab02a23f9a172c39304e241c425b81c304fe423c6e48b5e8387070c5858c5505c909fe25b9071211e1a243078faf26be09bc5a381691bfa03c4069427184e209fc174872c92eb089c7ff472d870638ac9f081c11f6a13ec375c3870807394c3ef86d90fb21ecc3468de10c3a390c4ba8645045a5012174c27103823ed417484fb27c10ba61c981c11c2d09fe1c9852f0d1a184c35e93e327be09fc9cb838684ff14bc30986bd0ce619d43758faf066611f46f1427187261a9c174840303822a5c057c387043e0e0c3468e531bc21f643ef87d70f661b646eb8f8d1cde09c4721897504fe02bc3964e6f870e1a349cb89c896bf0e4c729894d0fbe185c4c98b5f070d100e1c982e9080638a47d28e179c523bc24a6c8c706ce2532201c52f081a3874307907b04de385c0e186730dda32ec19942e98a5e184c93882f90d7a065c1ba86750cee4f7c6bd86eb236e199c2ec840321b211f423d82e8831739bc0c587e881830b3c25b89db042a0302633c26318360c2459780830142314462e8aab18cd3ca647686190c3e21549074e9d8936490c67a4b758936183c3148b7492af254c40e895684d309a462e4b47896e2d1c71c48df8c32237a718c1e3267538a629792c91879385e30b853520f61af433b8673166d1e4683c849b0f223a423ded1b70f79023e30b907905e62adc4ff91eb04b6026c30c8e91264a125c2228f2918aa19dc047835a998718640014815a73a20548504c3d881a037457c867f0dd52cde1318f9314fe409462a499184c6215431a8f0490970884661481d876a3d723c8c1af1f590d5e80183570f3d0e4e1c991c1072607044c1869303a6078c40e839303821e442d489831f661a4c70b89b11cce15244d6481d870e3e7c6f04791936a162c4d889830d26074c0f1914687272cdc1c943ad9e4a4d621c9c81d0726074c0f186a7075a0b6c1c843ad9042074c8e980130d4e212c0f581e90e2648a42818eb917f625ec0918feb18ae03721c9c1d303c6264434683871bc2070461e8d450d1a078c6f090670f421f043cf8dd70f1e1e441c986d5075a3e6c5ef8fa0987b1a340e981e3257e37825efc5d9198d0e4e31086fd24b64d5c82483fb07fa15041908393131126460e981e303822f7c4c882db1f69264630881c11322074c0f1868d07664d1c2d386d50f4e1e842ca8cc50eda1f048048fa097bf078c16d8f909323074c0f190030f4a1f7c7298f9b1a8a0bac0e981e320061e843e082db1dea27b4131874101da133240ec1d303c623240e082db11a513fe2a48e3085b71a341d984ff268d074e16d81d322e11b7e18c86de8e77007481b41d385b629d439d836503a6233a39dc2db03a6266a278c69109e1074e16d88ed0766391c39d881d03a645ba493c9ab209a26b2465d12f0e0920fe4cd8343130d10a68f683df17bd0b6e0e082db085204044f3903327a626cc4fa83871c522742214c42925120b6e0e0883f124e0b6c4d888cb13724f4c1c389ad0c3a474216dc927107e07044c88c3d1d3a18949e98253070e0b6c4eb87318a921cc274ec9ed0c4a4f4c129838712ea18743d98cad0f8208b43234c3d9c063e4424590390a9213d47184991924e20fc21481c1120619ac7088903121623f431281d304a60e1c16dc97523620b6a493c83f038240cc346903913223e4241fc4291f6620fc21481c11f6a38ac335848b187a0d149f088c706ce25340e983871f8a49e437784eb124e262261ec1c108523ed433588f711864f84349836711e6074c1c38d451d3920fe2148fb3085207047da866b107e0d149f088c706ce25340e982f30c2a2adc4ff83d3070e4abc9b38f75035626246048fc90a8a0ff461e483f838210a47da88c327c20d9c479916707a60da44808d4524811e762c5879d0f46484c80146d391fe255483489d288531b4c0e0842909fe279a369c42902020bac136821f0706394c3ef87d70db2375c369884313ea20fc13f8c1b070d1b4e214810103821b4c1e9927106d22b5c3f44fc1870e361e2c6861d269d10a6214882383820c42214ce530fae375c3ef86d90da6087c1c18d870852232c4118825137209b413f81d3070d10a672987d9038210a41758c1b205910a672987e10f361f7c3aa87d90ece1e842144d879ca61f843cd86d303823f046c388ca9f83394c3f0879b0fbe1d543ec87670f421b4c0e0927106d21fa421483d3098110a62148f909c2f26e44da8cc58c1a17646624d8793620f4c7e889ae8da7385c0e086a71b0e385c36981c113ce27d44d989c31f82394a70bc6d30d4e070454b81c11e72087c1c18e530fb21f7c3eb90270f421ecc36c8dd704da0bac60d838720523e34411827e94270ecc50946d383821a9c54b86d313ce26cc72984850fc21e6c2ba46d3a4e6070435382f9152e06f434686a90fb2319430a89ff198e) (ReplayFast.packedGroup 6 0x2247909311089e140c1d58481106613dc64b86a9089a217202dc02900b6206c72987d90fbe1e843d486d9024204fc0cec59f076a271421489c8827f2f8490741218fce4d2480189c480b704840f5805a82430304006850315b214d46d78c53040e07a4402824b049a0b1c09083ab027e391c1c3413f870e42ec3d087c1226a275a090c6e31b7e1372014c00d03a607a40f584f10a06048401480bf019a1df41ee84a71b3d04860e981e30fce0034281853317f63ae46d784d502460eac62b839d0b4e1e943ef86a901ba3aa2006c1e7001a048430a819d027e19ac0518806827f067409086a7001a45ec94d84f50fce1aa43eb877b1bae3b0c2a48369108e452c39883ab027e44ec382419d801a0674353917b253613d43f386a90fb21dcc0d3d1972461067600686a722f64a6c27a87e70d521f643d080d302421f5c3bd8dd71bb604fe30a813e82431a9c006917b253613d43f381210c2e067429e80a31cc2201a0cec7e7001a1a9c8bd929b09ea376c189819c827f1ffc76185490c320da41309109108e287410a8031027e4c1469b41218d4e1aa43ec87a106a2232c35383510d521f7c36c87d90ece1e8430890b9076644cc2c4900913f5034e16d81d2801b1f9c00692bf034e034c17781210fea078c12e8de1070d097617780a30e81048600692bf01821a9c28483c11b963652069c1a7001a4afc3f386a90fb21f7c3d087870db2034c30b80a316be09747e583ab10021e6424081e30c9a400c2d1838b0cda04846f08a6082433dcc05190ab08160dc4090851514a109763ef86d90fb21e8456041a7801a4afc3f38ddb001a1a9c41085091c520c4c7dd83a5033636aa0cecf9306d2483c9069184801b1f9c1bc81270a7617dc17782b906221aa43ec87a1001a0e1c68f90bb040e3942006c3790bee0bbc0d880c1001a427c0d3825d1af636b2006c3790bee0ae430a81b1024e00344ed81a71e4a4db4425400d8a760ae47a2800d03d2033c1898fbb01ba0584634400d8fce0c4435487d71bae1f7c3d482ef0c2a0304125829903ee081c067936d001a067430c85af03fa1b022fbc53b0d121f9c18886a90fb21f7c3d087b30f521b647c083870b1a419c85d81e3075617dc1d983870c3626e25bac6111ed1205635487d90f42400c03589b486f338145bc405b80e6016a16dc1e31029030616d81c105b60304353929b0d220de49188e431c564e5c3828b750e260d421bcc0c105b61a2429988791c1d0b6e0608e2b1cde185416d8ee91c863ce4179916703560de40de8d7b1a06036a79cd29b1de341349184ee9818238ac819866a85b703047158e0505b6074c0d987318d4e0d4494d873122f50b6e0f190330d4e0d4416d917a9cdf41e47fa4e438d4e03042f244cd837a1332715c0c11c1f1a9c2f44807a57e1a9c94d917b24621a4440386a88d0b009c00b81f08cd71a9c1a8917b0cd648c2060c6a701821a146bc881b036a37266bc8dc90146107c10f826d0a12500459f844d164d372612382450fe935e630b853d1cc1030634281b5018133f62438926818337242ec820f0d4a1a9c18884a31af20f042848e530fb2030430893430b76042403a8e0f19f9030618880c09c1f069c3424dcb8766249a6bccdc90622083c3528685024e14ec91b81b11b96050467e8e0d0492394c7b487d9050a0a343d08d79075642ec1c34e0d841e48dc34486a5062e01cc1898e0f0c45372e0f181e903d6033c1d58ee89b9337246e5881b0fce249c1d984a09b971a9c2ef82ef0d0a0c4c3a081791f75372634286a72366177a68fc311024e1f9c1c38de12276078c1d58249229601940a681d699fb18447a38cbb26851a1634286a724e6476c2ef46858d0a317640d8e530fb242bc8b7444b802e112a41dc81b124e07748b744a1a2760e1a19ec5350c2a3ddc250833d0ce221e219ec31310760cf45ff814b24dd1a1662e8e05199107862818ad90a72083c35283170d1233ec1b8831303c2347c3424cc983ce074c0f581e9041e1a9418b868906e22fec811405b814204a41df805a98bb381435385df0d122de462dc53310f12e0e2998b4496f30c440e981e30fce1aa43ec87a110292d7e4f689d7100e27225a3c7ab0fda411a560c9c9138a400c5608be081a71f9c95f86a90fc21e6c3eb8dd70fb21dcc79c80d3168e2e0c4d692d513692d1e79c940713552c2e4f4919b13a52bde6f088c9a7a60e1a40ad003241d13c60e981e314ea45bc8c2920f09e220547fd48218fce4afc4314815870a266a396ccfd13f2099c2038c588dd701341e3409f8a7a027c8c540998c1e38343018f59013228f222dc1d103e5058e33f8ae702c64d7a138c2e50cfe09c2201c60f0a7a3e6417243bb83a209221c9c1b3011d0ba6307840708e200ca172c40d206109c629e840d0666451470e8af684d32de45dc41c3805e487a09dd03b18a904561348c5a81a7273c4e08115136103063d08387225e42bc4d540af86d23fea047c0af011e13dc41f40af8182023c1dd91d300260e4c72980af068620844648367129e319c13181eb165e3144022883e815f3a94047c823015e0e1c06081c1011e0e0c1c98e5308061f843cd908f13da278c9ad89d6815f0e4c78c808f811e3f349f0408f811e070495f408f81a602bc72987d90fbe034c3468393070e37840f1808f18c9034e0e092bf0182)) (q (ReplayFast.packedGroup 6 0xc443f386a90fc21e6c3eb877b0fb207440da8311024e0eac8a589db095e1e1c30981e103ae143c1b1854312a9075e4e781d713d107864e689df03af130472b41d18d521f643d08be122d102de09382cf0d4a083c2ec82a9260e0c5c2cc8c80814f003405381b5253613dc34886a90fbe1b643ec87a10d4e17a40f6812722f602dc74085a70756276c2ae84c11a2902de1a3890b251a23ca053c1b50622003405387e70d521f643d080b701a7400c8b440b7836a049c05b80d30756276c4cf899b133a07444d340b7814e1f9c35487d70ef61f7c36c81b5024e034c1d5914b13b612bc05b40a7801a016c0da86a5014e33648ec929d255648bc0e8c48d1c6502de00681d10982395c05b41d193ae4f446e9895481a7016c00681e3014e1f9c35487d90fbe1e8436c8be1134602de4f4895d251a27ea053c127059e1a94053820f077e0c5c05b855318a63f645ad405b80b6003449387130411016e02d800d036a074c2998503075a3fac26e84b9143a073c0a281d68183183479a405b80b603043f38311001a1aa43ec91690f4244cc95640c1801a1a9406081ed19b21764153901e81831a2400686a703a614ec060929b06a20ecc7238fe31f79030629d81270bb2083c12681530f89029e10786a5018101ae6c0860908ee01ba02dc00d0d4e01ac18888ed014e034c8bd929b0d22016a069c20f01a609240e8814b056a0cda0e8cf97056a47fa069c1531f2e05246ee40c1824e452c032868325f9029e00688ed0a76049c18886a50d121a9c0f6820f086a041c8a4925d0b2a0da41aa832d055212e475f932d017501ae353800d0fce177c18886a90fb21e84069881503c601ac02d917a80d7049c035807302a63a6c7cb406b849a09441058df8801b00340e0800d036601aa050cee500ee0134229406b814e01ac00680c104da1a9c0f092bf03a2074c20f86171d26142456e8d1303fe0bc41b982110142325c12c8c4700ee01246548e530fc205d446788cd1666234a12cc2310899028635280a10506314c18a8ccb06750846352802d0b2e09620ffcd130c2e0e0c13682991ac23b9462382d505420dcc6be41e183a238140e941d1801a0744140862483a33efc00641a7876a24a2053c00d036607443538a97018214240d38d1300d60034663838303a6185c34686a90fbe1ea40ff82c703c227ec4858223014e275a0ffca970a12344c13685e705320a4c772905d188e34f414f82d4834f07440f186a7152e069a0f0c68d257e1aa43ef86d90c8e187c34692bf0d521f843cd8b0a83a300340d9800d0182331c34681d1058e078418886a90fbe1ea44fd89d724ee23220f0c68d06221aa43ef86d90c8e187c4e989e90a9222b20e8c06b001a07440e9868d0c2e3a4c0608cc705261a9c14c8ee510c2078435487d90f4207fc1d58be1120d07fe0e8806b03a6185c14c829320ba14e474980a11cd61b8c0a884da83c3074c275825f077907460e8868d03c608420e8c06b03c6003434281e109d60ef40e8862483c31a34006831103c101ae00691db00d5069e346821080d7030400681a70d4e331c175821f070609b418e868d152e14243548d610fbe1f843d4879b00d6097412581f703fe16bc151872505ad097603580c1001a069c66381e30d4e1a3454b86a90fc21e6c3ec87a1200607fa035c0c1001a01ac30b81a70d4e1a3454b86a90fc21e6c3ef87a90a120bac5e7825d03c6092c14c81f7161616bc30c8e991d2d0976060800d0d4e1a340d38a9704232bdc00641a7998e01ac30b853920ca1a34175812d077a13ac35487d90f42069a0ffcaf523362b420d3c2eb025a0ef49a582eb025a0ef40f181eb0b4e2fec1d58151209d01ae0d9868d198e074c0f181a706221aa43ec87a1200601ac54741a783a6078c34682eb034e07869e98a8c834f1b547ff8ffb03ee0da419f824e825b081c0f4824a80533d9c0aa400d80524a6c7fa800d018204b40d38ef10a6a1a942818ad919f6479410883bc834f13dc34886a706a201ac0f181b503a504fe12f92c2825b00a494d8ef100524a6c34886a722f613d4702805b8d521f843cd86a724960d42014c1e7001a00a430a82ef01821a9410793450496078c127805b0cc218c4333849900ea06b406d405b8622394c3ec87a120ce0e1a014c05b036a016c0068c5d0052079c0f0405b801a1a94107831701821a9c02d812d0c2e14f40519065027e142456e9400827f14f435282a9229632044db8550825b1a9c02d8311001a0304251812d0a120f046da8d9519fa16d2096c6a5041e0c5c1549237024e14ec8a58f25025a3834126412d8d120dc44e38c6e80b70034352820f062e16a4060826d0d4e0c74188805b0c2e04fc2848add025a112c0d3412d9a7a087c1268d1300e6072409681ff19521c8438c8e82834f083c35280c103d60dc42a992f506260e8a09fce0500b70034014ccc91075003602d81212536003401486150182197c27b83d11b46140c91883b50a31016e00681b5001a030401482ef03121f9c02d881b10c5016e00680c100520bbc0c481d303d607a430a8667093219845c1863f238e032c9d8820b1e923ae2014c00d036a1f9c00680c100524a6c27b86a90fb21dcc02d812107a2069c2818ad90e5504864d18347120d016e0e981e3102900a63f3800d018209b410f8029083e185c29a805b0106) (q (ReplayFast.packedGroup 6 0x8de29e80a31b92081c6d141ff876a08220dbc3b51395034e02181b70756034c1da820922de3dcc400846b240d05de81e87a90f461fc43e1817683d307a409a40b380a202ca0f5ca970a122a8c54e8aad07a2123475d8da31bde36d20f0c37103fd06de02181eb01a608dc23081b703c2162c5f087a70f421de402289cf168e38b211bc6870cb2461210ac4f904231a5445c420b8ee61e548cd42079c2a26dc22841ff8496093403985531bd647942e98011072e1d420fdcbe10f3e1e846eb87c102ef187c0bb41f39d6e2f820f5c043001a280c4e581d713dd066e4e592c11c5a2762094c3d11f06368a069c0430252066c2da846101a507a69668ad2833704a4021819b08c206dc0f08be10f961e843e080451dea29c20f0c9e903af123437d41b7938a2f843cf8dd71f8d066e23089c90336275a0cec48525b1066e2778e2d0eee1e945f089fa830713e4258900482ef47bc8bb41298946010c1e0800d01ff29b40cd8509152e3632069ca13076a0ecc5338a65015b12342a48e868087010c0e0800d0086029e7b781b52409010e0bb9273008605dc542800d014e0bac05691db0bbe04b40a883bc815b2a149e980d2814f010c006821f063a05dc1c1834d0e7a1c3439f875b014e03fc0568a8523b618dc381841f150a087c18e85df0252142c78a8da90f9e36c42048405143a071c103837b1a860bdc0fd829f1ad103fe0218177014e00340568a8523b603fc094c8c511e2226c7c8848d1d0e23ba056c0a7008604a40568177150a003410f831d07060d343a186e123b6087c251819b0bbe32541b0814f1885010e0bb92730085047e3098d7b023e43643de411f8c2635ec06d89d511cd010e0068177150a010c10f831d07060d3439f875b023e107c16791db0bbe18dc38183d91b52060c28589db0f9e0eac8518386823f010c0bb800d150a034e8ed819c808705dc939817727a605dc542800d0086029c8ed80d30c1e14e425b8faf081a35746fe88e6808705dc9e98177150a128c006819b0086476c2ef88c50aba36e2021c00d0336128c10f831d07060d3439f86f90986276c1d691db0bbe3294688889b0086047a0cec6370946177c3818dbd0337371c5628afa8317003490241838aba3bba0bbc0a7001a2a1490241119f5e0ccc05c935f1aba067c51e40ff8a7225ec30786ec819f14148da40a7814e35e405380ff03d207ac5fd8f9709d6049c29d80cf26da31a490a81e30d1200340bb81830a76033c1d58bfb001a2d14584879f0f4e375c3cd8111118a15bc0db41838946177c7c087030c6e0a3c6de8db11932371c2118a9282ef049c29d81eb03d2033c1e28bfb0d12408a07fd2b3014e14ec344800d01fe157446281772366177c7c087030c6e370a0bbc1270a761a241078e0d04921af4142828d03060c4c1ac815702e30da44ec8ecb13c903fe25b8110814f06cc05340d3918a280c4f787d513f9029e00692870a0a23a48da93890756476494e9169008b12340d0400d808a0214901800d008a005c01381f3014e034c41684fd105a005c01381f3036a074c83d88330d220ed425040d38106140c4088087036a074c83b851104e613dc41940a7814e011491b80d2816f3c7c1c3405b841e47e2022c05b0382011495f818b001a1a3481c80ff1f210116188800d0316394c05b8fb70626011481c40b7831600340b881ed03a6016c72987d90f661894784827f211e094c05b81d682e305c40bb92be82e305dc0c5805b001a394c0cd927f1f223edc18992a302e1066e72987e10f361f5c6eb87d90f661e848ed83131616400c80d81e303a6385c1c341778316016c00681e109d606741b99203033605dc19b8207046e0ef40e9419d89d63f9c1d591db0c4a094c0ce81d304fe1b549198621075d05de0cd817702a90786006818b00b607842608dd923b649cc701861f1f71078672987d90f6600340c5805b23b649cc3128253033a074c13f81d7870e455c8ee419d8996116a0c5c1b300b50486352820f0bb237aa053c00d257e209c104405b80b6029c79c405b814e016c40d812103ae1f9c35487d90f42062c0f089a28317206c3f386a90fae1dec3ef86d90f521f643b987a1033a0ed485e881d06ca2f841c389df11ae10340c58369107106763f389c5137a48745f0900324ee26fc1d5819d15720e1a0ebc121014e016c40d8e530fb2075c857899883af206c72987d9041e07fc00686a51036394c3ef86d92376075a0ffc5350c26126c2ec8d5919ea237c1c341d79392254c96786190c3a0e1c30793428243029c02d800d0242075a0f0c999076a2f820ebc81b0fce1aa43f081d7133e266c599899883af206c3f386a90fb223b43b981d106c6255a0e8c27116b5048600686a5041e04842ec93451cd10486107881b001a394c3ec8c651036003435281210aba1a9c28484c1179a1962090c68d10360484734860f268638e485582e91db104861d5913b04e20e1a053c00d014e23b2069c00d11d902de34484b7016e408c4f08a1c816f1a2425b82150626188a053c05b001a1a9c09382cf014e06d418880b703da4a6c34880d31d023784382872d024217941ec83d11a19034e1a392a0816f016c05381b50622003418e821f016e1f9c35487d90f42074406983110fce1aa43ef87a91346266c1a4858b07a2107439e85b1055a1c3488f41d1836a) (ReplayFast.packedGroup 6 0x1a4430a81eb1d3a27c430c83d11ca61f7c3d485b303ee0cf20f7c1e9001a274475389e683d303fc80b81d7801a27da09ad01522cd04b62a482da81ff03fc0e081b5001a45c207fc00d03d204d407f8af1160e29bc3468a69095903fe09a81e9025a00342518a9701fe14240eb83c1157e2a648ad8a7283af394c3ec877303ae2a043688a9e83af39d427f4135825a00340f481ef001a274400689e7025a04d48da84eb03fd04d609a81b303d2075a09ac1e9025a003409a81ef95e22b345448ded033a2a9209ac1e9025a07bc0068135236a13ac1078a4906ca2392107c00d13ce07fe0068e75068d07be17f83731f1107a6006812d150a27d44e889e7001a1a5c1a585491cce0dea0f0c4f303dd04b60f081b502590786006812d038245c2096c00d05fe04b430b853d0146081c0f489e713a213cc6e481ff0a1208dc352820f0ba60c5c2cb81e0846f00344e889e709e6185c11b822587a227c20ffcd7905fd07a617f812d0d0e50020ebc00d03ae12344918385044904b6006812d13ce27444fa848d03d214240ff834b891a13cc1a3c347124507fe27985df13e236d41e88f411b4507a629c86891c020bfa096c12d150a11848c2800d026b279c4e88549091a075c0ff89f0825b0bfc00681b7025a4f4c8ed8509152e177c31b8dc113ce0d2c381412d85fe06dc9e991db0a72003417585df025a0ef409a8a69159a2bfc16d8b02826b07a427586370bbe2abc35487df0fae1b646eb839d22da2b5c285834d0296054409a439d95da23d456441358c3e45b46d48cdf195611942728559026a2b2a0f4caf3159e2c040f48b0486f72abc5458acf1602122c2a4900686f315241b0c48d03fd0d4607a8b5c869b3cdc7ef83d9074214821a5c9f513a2457c4f8434786d2452218ac905068e268217fc00d20b200340d9810085b71a5c16d42ed9af6113a16dcf9d267e49da15cc3db1b4107be0f7921c84c31e6c72d42179386085c4f8422594ba28fc10bc5490306082e3bf87970add07fe2b68ff322d907be3bf87972335079659987f283af13e48b541a785b608c41168c16831735ec843417198ae113a05fc2271ac9010e0e09204801b010c0da800d017e48140e0804280cb29b41e08d068087069c05f81d7008645ec006818b062626a44ec81710e0a019419f89ca80cb049c2a48697070a3f7476184eb0fda01943d0922682e33eec7c9815702ca05c20c5c1a70315075e00680bf250e069e0d380bf001a40cc0eb41a7817e010c0068a03121a069c0f781ff139607944f741ff817e00344f78a03024e12344ec800d017e280c4f78043227e19343e4879b0aea15c427585431f9e27920f7c0bf001a48140d3c1b3034d079654b8314834f003405f8a0313de010c48681a7067627f4352831d07060d2c39f875b0c4a4f4c66e89d904a60e1c28586970a92163430e8ccf216a443c1d7418b817e062a0d3c0bf001a010c0f68a03121a258c16681e503de0c040d341ef801a02fc0ebc1b320f9069e2f48d00817f069c06580bf002e009c0218685036e075c0f78e4500ee085c1678f4d05fd07be02181b7034e1a146438a851ede0bb40ff41d7834e010c3fc41a79ede069a099c6ef026617c20d3c6a300862a140d38e450d6213ac0eb89c103de0ed44e789e9232e0f4434d822483df24e43e5892e83af09840eb81a70d461ac427581ef0c2a1a1c105899b06ca233c9a994012546273472589ac84c3069c54281ef137a1a8c35884eb1c8a1a1c2a489c5014e26ac43c852f137e09842b741d7834e40cc0f741a7950a07bc02182b9036e069c4f6890313820cb411689cf237a034c85783870f82191c30c8854834f069c0eb84f9049a275c105c20b232d093627c831483af26f44e484f3091a1a5c2a489231c6e333c1c2861910aa29020d3c043069a13e40eb81a7049a24ca1a6c04311f90d262a48923263e22b219fc3851ff10cee34a861f0f3a1f0c323822d12e90cde87a84e8862b0ed4858848d0ea64e841fc42f787a20826112919683df07bc17b8a85062a0824504899a83ff07fc196c9cf141227020ffc1ff062b0d8c4aa8a0912a507fe0ff8a431412292a0ffc1ff0412467c95542f783de2a14176c04327b23a0410483851ff24aaa109ceff094507be0218e550296084c1b98e451bc603640f74213808644042f183731caa052c0de833704260e3a0f7c6a30d0e07bc19b42db99fe08cc5fe42cf859e30242b58bf8859f08b4111823118050ae688080430bc50aa618982ef0c2a1d047c98fbb04c6025c1bf828f1e690a9e1898f931f760df4147902f05da2b7a147c59b02c22b9c1b8809d06110a16801861f1ff63ffc3cf87a10556375c3e0916d0c8a191c2a68e788503432c20d427f8c1e031c203849511cd09ce1da89aa84e30ed410a4261a1ea487212ec6cd17c1029e1d987112265010e0f3804303820034053804283d7176467a81890c5e04860d68c7281a712c42778ae48087010c0698121036f3954351831306e62d42090d1db001a49cc09089d90f9627f20a0c3b50281066e2468922825312342b692d30c8904862848a970bbe2ac454e8aad025207aa07fc4a3078203fa069c00d0086034c80b81b7250e0bbc0cd81210eee1c2c4fe424d841638b20a0c58b0e510486352820f0bb24ff418b807300ea048431786310282036a125c3131f25)))) (q (q (ReplayFast.packedGroup 6 0x184c8d680b308a1021e7ce933f0df9008629786130042025404381a9081225245984087804250242978169010e127c06a81670c3613f4292408782d235ec0108095010e14bc3098437023e0dd420a41698c2614bc2278021031602541b8859a823f1af433b8358812b184c297840d1e3618ec1978f590c0e05a40b3867f0c5a08846bd8521012a1192043c0870316184c0108371023e242429792c9058a0bec17388e71af6125c0b3861b021a1492162c18b0c2600841b8852f010e047c48492c90cc2199c162861b264e35ea30dc16724da386a162c49f0a5e2ffc161852502ce35ea08fc613031600841b880870a5e17642ee82c5211e1af417c8e1d1e4219dc1ac8375023d0b160108087058a004c30d42c58bb2184c0c583710a5e19ac24d8497093e197432992c91a6a39040b382c51af519ae309844f1aa6239a1b8c16506e2403a32dcad91a95186e0c585dd250d16e67cc8520810f008429786130352147c5984021a11e14bc30985b9081a062c30d86bd0cee454c132918f18ee0084204867718ee19dc8a9801b04ca021c6bd83c70f72421a30dc51f035116e6309852f0d7a184c29786751c3614842dc861b1a3516e633a852f0a42386c2dc861b89364bda2dcc6752062062c29786130b3703b4473418b8c2614bc335818b1c3a1af4a0680150b360a64149809b04b628f46bd86628b37062c309852f0d7a503461e908f1c3a19ac21b85b904b60a1c2cd45b9802a19dca0685410c260a541ac809b06d22ffc33186610902126c24b8d3518aa186c2ec85b88c372a5c00989fd0d2a44144f7418b8cd6184c297851f080a062c35e8677002a31dc1ad835f186e026c24f865a831719ac20484050a3e022429786130056006418d8c6318ee0d7c61b8c2b04b6026c14c818b0032186a335c52f204219ac29785210cea184c35e466b987a06a232dc613052a0a64843825f18d104ce30e853d0c2e04ca31fc00d13290e161c28a268c7b32ec42a4639871642b2317c00d1d9e4e341c741e583ca46e22b8c9f50ae21a9c199c00d22c9058e0b183328be317c44a34625813a0a52311c623057e065c1c046238c464d9c96146238b721c9c10c461b9d5646b22fed3a919f110d68988434826314c409845f79ad2312c1178d168be3187c30e89448bcf11f48e345b78afe49422dacd0f0ab916ce13e844c8267163405193f5090204ca2cfc6870cb1166e6bd8d1a8aef00341c992888ae300341c9413182ca04c22b0c4ef09fd027e69c85610cb6027c5e1456f801a2aaa2b5c25b052915667c98263263a2be4597835d08ee37dc420454d8c22098c98e8af908ee17f46fb8e0a801718447c982630d02002a209c6990a8a333a0b4c169082514de7f7931284c314dc49b8941126215242a682610fe514de4a08937126213ac27a89430a6e4b54393893c8a9b23043ff92d5127e186442a893c8a6f24c449b85158fe61e6c27bc54920250a2e2188de90516128c79283c126da43247f242ff8fca109a090cef709ee0bfa021d26f06620f0493785870d7614dc02181d30a2a048228cc00d2451010e2c386bb066249bc02185150782048228ac24123921f32090c427068e3d3a021c04302420c560e084148243048435a416f862a05ba090c587068e19549378331078214ac29b86bb021203cc7ba8077053206b400d801700320884358867d042d010e02186550d6a49bc021865506620f04249847b10b20482021c5870a6e1aec33385dd0085144600691788a1f152488187fe8a170d144ec44ff801a20fc4ec44fd88de339a210d035005e3882195c421065513de1f883e91add13c651b83931461136e285855c895b001484044a183da2dcc24cc90d2702258a232cd1b1e9635ca230c4e906463b0a225c50721121ad435085e286af18841ab4435a71217740a986388853177466341d585f2177467786bc80a3183413182f3156e1d046598d39038601440ea83191c4e16dc53f8b3721e5107630893af26ce4d0a20dc00d23a5105600685b8881700340a14403986613845f443f99e3a090433143bf8726004a1d6c00d011d0e96462839315ad0e8e00680128743109c7b1887e873b00344144385880623844388367187a25a20f9c1f322d90b967dd868101b90266298860f081a0b948a28e1d0cea19fc2bb809886f70ecc84a90990b4d0dc633b835e869738547a08f8308910d1e2dd9044867b28341b58a3a862f2aec65f84df1979030e06a80c2862b23ac4a840c381860c1a17fcc1f07ca308216dc0d91dcd0a469b3912b052108de8658414842f3c340b59152841f03147ab41ff848a0a620f7c4710c7906de3e385d4801b079c00640ff9e820f6c8228f2e801b00340db8f6f01fe07bc0fbc31513ed07be0e081b783ee06dc07f82ff001a07bc18a89e713a227dc7228a85138607fc4d9819d876206720ffc9e713ea123430b80a30a7a4b641d588010362084a0fbc0ff001a07bc18a89e713a227dc2798a85042d07be0d981b683af2b8461683e707da36120dbc0ff001a06dc0eb831513ee1a8c7228a850d622744275821713cd075e0db903305fd06de00681b713ce27d447a89d0836f075c00681b722e107ae29787da83d30dc414840ff85fe03fc0f781e9001a27440f589b309ee394c3ec87730da2270c3448c5a83d707a400680ff202e274417f81ef09ee) (ReplayFast.packedGroup 6 0x4fec1eb83ab0bda27ea0b4c72713a600a40e08e49026500a60d98028808b0e3c0e083691ff204ca014c0450e4e00a44e28169041227c40698a09070e38c47dc42098e4e3b0402286b10e4e00a44e2884902d21ad433c85dd120e27c41da82091c5e034c3bb83870f4a425c4ae916705e64fec2148197037a18aa104c727008a00a44e2816903761b1c099819d136900a608c8029008a1c9c08c86b10cf610fc7e784d70d76136479682750cf204cc4ef89b513f649e41c38ee314fe3ee20b4c045010f1c9c4e94045808a021c4de8169023200a20b4c087008a1ac408c86b50cf61c9c72a89bd04ea135c79684d90d76178c9b68169048a3dd4916903882d304647b84087808a046404393890d6219ec39383d102d210fc7e784d9026615742608f8309e636820b4c3d11392270c30f80ad0b161bdc162934f03a2150424089ab025f14d42c34087808a04bc47e81190412011409787271caa07e40e089c102d2488c4e183d10d3a254c0438ee50292362c4ff4169815a2722097c119025e395439386b10cf60464088843f1f9e157410481f9026613042798d3a825f1ac433d843f0052242c05681d08223202436840879ee200ac69c821919ee08c460540458382130c10486b10d6a19e433d87271caa1a1c0978133008a23fc0fc820b244627441da8169010e0e1c30681110a262952088cd2b1a760f04088855c82d3274491181f9254605a430c8621070e2b6c306860507823744695420b825e04cc2628045a712275c4e883b5008904be099854909da12c410486b102321a2c39386b51caa04bc10584e8825f04bc0aa8fdd06d20ca465b823f0da344ac1c7420984121ac408c868b0cf61c9c72a898f1326187c368843f1e5a3f3c09989830982402a368ce55130a3954393898f130e1f2c4c642098d62046434587270d6a39542ee8987131e23dc4c683d1005208244c240298d6a1ac433d8f2d09b24db42ee8e55005205247b8420989de0ed410446cd97da31142728c3286230c440e083a28d4b0bac4be4691876a19b2341c683044e08ac5f2468397c608cc658466d8cda30441158d188cdb089c543466b8c2a17748d0464793fa00341c9839c8c8b25941c989688c5b13cc287419b89e6066a012c02b004a0ef478845fd801a261a2fcc02f22124a122dccd5b1026357a2dbc5cd22ed0bee17d8da6852344a4148427f8a6a09fa060d40b018115de34893968ae300348e0400981e200222acc0fb0b6d106e2bb841a8a3715c4501445b801a4f8a0adc00d02b510a61618edc865b16542fc431988e222a217bcc250456349216cca2b06d629620e8c45b026704cc0ee89ed065a10a4481831913d21a544e789e705ee074416c89b0887b44a46e88ab68633077472289ec83bb15644c58699065a07741c3843d13d2116c1eb859506321fc442a826301ba186436186c106d20d7428d84c08ab304cc19681dd119110f62dc89e6863304cc18c843c8a9b15642a6445b826610f64f7800d0726279a18cc6d90632116c4f481dd070e165419683d710aa037430c843d0c8e0b1c3a0445b8c8207741c3832d0b52187c2ac836914ee279a18cc9e713620cb40ee83870c221b643b587a521720ecc2c4900883bb00344f38133072627bc0ee86870632361c4d84319865a185c7a841dd939e034c4e041338bfa27b409989b103ba0e1c30e89e70b1a4d3a0eec99f1d1a0c644e0845b13d2165419686110bfa27b409989b1133e121c25183b103ba279c1e08d910bb6240c16892f31a9e078c9638c750611077618c89c1026626c44f78a9703ba279a18ccb75065904ce006899f0bfa27b422d89e9065a20f474689e702660e1c2ca899104c6215463380dd0d0619dc33e831b06322cbc31a8c6912be2e4a2fec39108b639144f4445b8722116c4f6899f001a262c45f89e70b9b162c30f87ed0fde1fc43d087a326790bde4e083b5139e46f417b445b801a267c4c5845b13821734265832d0d0e21e430a855f05de1864333922b0fda1e844f386c9217a26c41c384450e81116e22d85cd8bba132a22dc9cf07a2262c19686150b52197c6b5845b120507462c590b90f3e1e3c0e8889713822a144c54391801a0e42196c9e70b3627b419689e90b7316e44f789cf07a217f428285cd0dee0eac7f384c08bfb1f2c4e0459b8b7227bc2cd85dd0c59166e2cd860d0b7227bc41e91d922020754481832d13d2262c0fc859b0c1a4f640f685fc865b16e44f791310d42279c9ec8e63065918ee30e83868c5b00344c585b913de25644818e4513d2273c1e8869d13cd186e1d98c7b213a341a0eac68703a916e635384fd13cd166e7be810711a515ae0068fb489fb00341c983908997240c232c00d26d2262a171c2e30ad5116e9d4871484530bcc6ef82288053398c28280290cf6136221bcb2b08132ef41f18bb286e3121c89983b3214e10ba197c61d0a1d0bee04c8e1285cf1a842ed9384858b187c81e92cd0c8907468cb92112265062e29a8e0082d31d1c7fe8be082734d9c7388292823f004c0ad813907fa2802059c00d027102660c580210c26025429781d102ca02641624095804214bc0c5811f081a025422d87e3099602ca08fc0210a5e184c0c587e3023e05a44a482c58d7a19dc71241698316008429786130fc63dac059c613016646b4224411f8a5e184c0d485b88167)) (q (ReplayFast.packedGroup 6 0x44a48958153034d041610f841b09d6146c0b289f7038227bc24689d9096a150c34f8fa724ca15b445681290f2a1e5c11682c905a6118c3d0877f0b1e168c2d384e90b220edc0824173941204920b2c21f02c7106c31f41518a8a153c50f40bf9a82088c05f8d148277277409883450276279401485050a0e13044e689bf03a240641da89e3042a43e209dc1310682267205fcc491a82090405f4131801a2622043cee5010d04ae33f8d26815b04ac81f80ad181e16a46968d3d1a3a0e0c0a88c9b21d21b843a1834e815b0034127903f198e242c0e08131122602b44884131849e40fc663890b03820c842db82608257093c81f8cc7038200346a2856b0d1e242c35487e10f363a8a092c5fd0a1623fa05cc61526a6382a04fc4dd076a146204ec5d90bba0be41ce408d89160cba040c2630b2a18f409d911280ff14f4307909f16c60054177809e80fb165405c407ba18241ca035c9bb11ba02344b14031801a205c0188343103e00340188393108500c603580310fed01e62a18dcf096a1a6c1e884f318f101ae0b18365103d00c642b8163036a01ac41a800d103e00c403d8e7706d601e203dc07d0102219490d889e80f301f40408fa31d924c4a035c80f26a500c62cf800d006201ec040807900fe31fc1318ac306aa32140af806b013a15040928563039611bc27d8c8f0916221c1b5886e824b2b0c0bd93fa813b01e4040807b0062324403f8c7f04c62b0c1aa8c85024a4fec04e412580f200c40bd8ac2813b01ac0fa817310fa0dac432407980d600c403e807b1bea01e413192df25ba39640d48c6d00d6049203cc06b006227cc0af800d013a01e496f81a9024b0a042b884fa813b0d4c5558687083208dc3a086a31cb901e603c83090e82098c98e89f30bf611dc0af903705be070a035c03100f201f403d807f02ca2a440988ac318d6097c12d859f082e3164092840f1c3100c60bf80a300fa0204018861523664d4c035888d111621cc4448fa30a8a1e2c3c687af0fe63e348a7888f10b60c4c7dd406b908601f4040807b00d6229c4e08f7f07723f4a035c83500fa020403d8fa30a8a1e2c3c6876b0f5e1fcc2168f8d077221dc44c914f1f760c4c42f403182fe00c40958097013a028c099807902e63eec30882630d020c6c035835c82e7020428b88892166223a095c07d010222d444388ab1f4615143c5878d0f5e1fcc8a7886f06263eec45e403182fe028c25f8031110e2244242812b06d20dac872886e8257028c298812b012e027403e808100fe33b46718ce505762a6c23a81a518c100c604e80a3006104ae7eb8f5b25f100c6298807902622a6c20b93550a8200c425e81730a3a21cc09588828a3b020403f851d111e216c34c836b230114767c7812b0eca471443544bf8a6205fc04e80a3010201fc43e88b5097e04c454d93551166147430e85f502e61ebc43287f1245512fe03c8527097e12f401841cb80fa222c45988b50396229a196c32d01b915c64288517810201ec7c3812b0eca1e1445144fd801a3742140c687010201fc43e88b3116a17d43d787f125a221940b286a306260a0227dc0811122223c8598165111105fe0bf8687101e1af20b1c16310ae13d62838028827729fc30882630275058e0b184f510ae20d4014850509f61e1c3ca84eb1fa113ee03e80811efe373c44944f582c622dc453889f005201f404085170f121dd428289c1232e22ba0b1c8570266203c7918f8b0a5e20ac412819d106104ae040807b00fe3e1c7d585f4823b00341c986a70d1a047428c84fd09f639b208ec00d011e14ec3538393077e17ac27e84ff09ea15248e88e530c321f843cd86c7247e15c4095811d02b64b240b1411d89ea394c3f0879b0a9248fc3eb877b23a21fa4157868d023a3e1490e8e67079e189a363c4f51ca61f843cd86a7096e3f440ad462b9e320e1a2f6c6131d8d137628889f6898b48140479170806300c462893a289870054694413f827e041a21fc4dd009a327a194c979072625da13ac69b0d3e2452101c3c1078e014c101420983f2350a097c7b11f06109a043c29900962692014c1b3010e1ad4014812f13a2177447f8e55130e20cc35886790cfa1c9c81c82f30c2a08241c3862117ad04be35a80290bba021c35886790cfa1c9c13a81c1036604cc0978e1084eb1ad401485dd010e1ac433c867d0e4e39540e081b302661524097811109e609d40fc894c84eb34ec79b88ba825f5034104812d070d00a672a8275131a00a472a8275010e187c4c3858b065207741e882c5269e1bdc24089830a8204ba194ce55010e02b44c342758052021c358868b0cfa1c9c72a861f04ea20cc194836906b20d6c0e081ab071e094c6e882b102ae407409993d1037a0b1c06d8c050c96488c3e087bf0f66375c6b392a90d8227341c3854120210ca62db89d084eb00a404380ad03820772118cda11e8236ca014c029070e275c043812d03820742014c9f513ae00a40e0813304ea08c44dc4275a75639244e4423193ae04cc0538086804b00949b6420b86460c946b886cf1a6108261eb805114fe3e5478b8f9282d34db42698f70810f070439389f10266021c27987270d62021c72a898f02d2271495981330a9200a433e8fb9041214b42ae8ca7028a3a7c66d87091d1d082609980870e4e15240b489c51caa263c358867b09aa) (q (ReplayFast.packedGroup 6 0xda410f8125152e3fda096c12903a201ac1b4803d0042087c2f4922302fe07ac0868922825301e4062410d804204162468e8a81970ddc62a8cbb0822182a062c021007a087c2f180a706820d144d486a12112398c05c406b818a01ac0538345068226a4282850701710316053834500d60d044d4872700d6030e05383410042269c4d1833b134102e601080a70682269c4cc89a1049a0742035c0b900d5030624589ba817300a4053850703a2008405f807909d602e410f81ab02a603044e489d70a923fdc0ce8cb9064626e42b2868303d60c0a060c0a703560084014850703a202fc05c848d02fe066c2a48321064632e497b8cb4817301ac10f803d0042178c350814b0d6101ae01e8021043e17a201ec0a7007a0c94111806b066a0524657406b814e00f4192832103f20d0410f806b082a268c8068e091336074428281df133101ae053803d064a08ac113806b198209045f8406b80d6052481f406b871a029c01e83210656052417b403d814e0034035806d1a4640fc05c832b028a326c060826d051231f406f803d203a3382060c06b00da087c0f68d22817302e4035806d071a40fa05cc0a7068a0d044d4806b00da029c10f903f00420b6c0618341201a266c2b281d10a923502035c0a70682087c0068c0f00d61054806899b03a215246a0855d01320cac0a3814d1a7a3f3c276899881332aac086406b837a087c6078f3d02650196053834513fa008428d833b13ed011610f8125014e0d140e8854913962a5c25881048043029c1a28341004226844d486871c8a268c4cd83d1112e1a743d5894f0f421dcc30a9133132e465c7a8899880430194053821f00f201ac2f28687005202fc275850703a2011404c80210172183487f80c10f4a193a060c7811f7249fc0c1903881730e1c85d879f0f1e291c6ea402180ca01e4035821f0bca02fc01484eb0a0e074404c804503da008405bc3b304e502664f889c313a2152410a819d025a43dc1d580b7136501160538065043e01ac2f280bf0052141c03c800d22ce0bcc30a81eb087a02640d581bd0f9a052c05c8fc90782078c336868306aa30dc18f8327234614a425780c1138601144e840c19d12284a035c0a700f20d1410f800d1c8a27dc03581c303da0f4c179876f139646b43e6869080d7029c1a28e4513ee01e404c896300d618a44fc880307f626ec1d984c90f4e1db492c817a80d702640e0806a8133087c006916705e618544ff81391dca0b3a035c0a7068a258c083836711b901960538345043e0304722841513ee331c0f6849900f202644dd806503822a84035861a8183029c1a0821f001a04a49b3880926ba086c10c91292256032c06280d501b2006c0ed80c11bc601dc91a85f68253029c1a0821f0252183430a81ed2716194409d89a3246a082209dc21f025218540f68133866a4e2c053838d02920caa094c0a7068a0d0410f8129198e07b40998499101a27f2099c21f198e07b419a8153005104a64d181f91336197c87e40a7814e06d400680a702ca141c0148ea4814f04cc0b28129001a11944c98e45131e029c4c381e10275029e0068e45131e26344c380a70132260a099c165025200340148133132614147228987130a263c138898c8253087c00681590836265405f812882b3087c0ac81f7023a18fa0acc12902b2190410f800d0a0a20640e889871302263497d848d067615241688365131e16e466788c70602030c1c381b10c790566006812902b228a4731833b0d4228aa0acc4f30bf904a60e8800d130a09344c640bf8a0a00a203cc13b043e003403c8029017e0d1442c8125096a04a44e584ef038207440ac8543137604142ae8481091a2ccc28d87f30c261ffc727861906d20c841918de31d22198c69d8cdb01b2505c80e82fc8253070409d8079005202fc10f81250d3e07442a184f3025205142ae8cdb06463f72094c12900f2003475080251ee104a610f8079017e0d140d9802911ba010429c812882b346740e84129817e0d1403c80291376074409d816d20fa121470385450d324c4c36083690c32459c98e851b08260e1a05fc21f00f200a40b14079827613ac0b985050a0e01e40e8800d017e04a45108a23049a2852094c543130a264c80c898c817f003472289870a8626144c78cd7131901e60b985070a0a13ac09d821f03a202fc722807913a226f441983b525ae12cc26383870eee18343d286d300a23c8a03cce4503a21a7c2a184b5025205644f881f907a201e472b8e3f07f61e041d887a913661f4c2d886130c3216242c98603070d056634f81588253270c4e288970cde395a05fc1730a0e074428280bf0d5613ac09d821f001a178c0bf8543034e27244e1848d025215b445686190f2a0b3411687a112a6419c20e8386834f05cc282850703a205fc34f813b0a8612d427581a713ea05660ac87711bae1dec23041a78d3e150c25a848d0ada1e5c3bf84e90646066a0bfc9d713a209344de4173838202fc275813b043e07440928509096a150c20d85e902e612143d6417b836623720b9c63f024a041634f81d1220a15b41918336817f087c20d8105198e02fc24c89f702f6140c0b989ca82f7087c20d89ef198e12640f6813b024a150c2ae8d14817f141c8489411098202fa082c13b020a141c8489411017e2b5c0fa833b03f902fe10f800d017e) (ReplayFast.packedGroup 6 0x17440e5801e808f037c02380a9048e2f22054c047012a037c0b1826d01522c945db83e917922f1411e8180808f025406f816304da011c0548b4f01be09b404a8163008e02a411e80ab03031a24343850901be09b404a8163015203bc00681b50d96070426e814b011e2b544ca40ab81de1a240848f110d9600340c08f70815303bc35c86b71c2a507c22480a9015600741ec83d501b21a1c34481b50a12109c0d985d90609011e35c86b71d5a011c0ec8e1503d7507c22441d9848e2ef412386870d120f940ec8bce83b70f441ce41638d721a2435b8b3d02c62ce41e08207089e2cec1cc83e7078e0134587416387da2d0c1238b0e81bf025406f816303b63d847728b39167a0fac0a98b3e83b709b404a80df02f606de34381b182762c520bdc1630d721a2435b8165167a0f9c1f68b3b1672081c1e041658d0e17a432a817b0d0e0f9c1f683f102ca04ec5b641658d721a1c34486b71c2a507c2248baf03b22e9a0b1cbc916863b945a78b2b0267507c09c40df84da05fc06f4095812a1a1c344813304da02543438689083612645b893cb082904ce28486870629037e20d8162812b025413681330116037c0db8bbd03620eac0b241b785624f7c35c86b7040e379c70a87c71e8200bc9b989f904d5059615886b90d0e1adc11e865d0bbe05949b9820708a229f476940df8266022c35c86890d6e037c5e48bbd040e0f045d983ed07d62cac0a98bce81bf04cc04586b90d0e1a2435b823d048e037c22981b7164a2c7c1f58a6d164e074e0e981d9836a14220dbc2b10ce619c433b86870d121adc33a93c9114a38541a38603250a00bc1ec8f3307aa17646a480c7060a0704006850903062f3206fc2b101164f7c35c86870d121adc1e08207089e2c845db8b6d16fa0e6406f83f11db60f1c5dc86db00361424386826b036a29ac13f8c31174104ce10f82b101161ae434486b7079a06dc03680df07c60f9c0d88b4f175a2dbc11e83c116fe113c76d83990db60f1c386801b271e04ca0d8c2b101fa07640d88bb2836f0f3404586870d1206dc0ed81b103c32ecc1f081df979e161428441db81fa0ac40ecc65d060a3b4c0e5c1c1002106de1e682b10d721a2435b8171048e2c941ef8b1f0782113c1cc8d21078e2c4400d833904d60f442ff809d1da505c635c86890d6e2f2459583df17660f04788940f009a05c20d8c2b127be19cc34486b70782503c218826b0c0606be030801f035e004204ac6b90d6e022c34481b10782081c0db809506a2072c1f381d904ee2dcc0bf8b6e83b32e440bf8b8c83972c6413b8b14812b02540d8419d8ac2146204ac19d03961a241e0826d0cee07645ad8095056a0d620ecc6891e2209b40ec802f16b609b433b821683b31a1c344800d1e2209b433b8d21078e006c0268f710a1206d410b41cb8d721adc34483c104da19cc34392c70c0a2cbc30484771a422bac83e419d801a1ae435b8689078209b4339819d258e1814597860908ee3484575808f02010676006868d07560b1c1888013077e0be44fa86a90fb21f7c3b986d90c9a12340e0819c8363022c35c86b70362072c10381d9036d072e33986870d121adc53681cb03a606dc70a8609001a06cc00941d98362072e1f083e3039609dc5b881531629072e5c78153163106de5b68277171506c65b58277171104ce5bf813321c62f2a0d3c49916e1067634489c11c5a2afa0cdc32325cd060e34383a482ff1a1c9ea417b883612645b740a18d721adc05041758d0e258a0b9c1b502d7180469041658d721a2435b80fd02ca033479084a682cb19cc3388061036d058e34384a082b31a1c31b870317a905363108ec4828f2bf430e8afe8277106c24c413987da2eca099cb7f179616ac5db412d962e2c842d58b2c825312140ba924b1f8610ba03dc07b20c504462a284b320bd043608281d080ff098c03f40cb870a28d2064d1ad0405031670386c481870324066856481830bd49e040b989e6248a053cee513fd00c633993ea804700c4011407d80620a1203cc0310de901ae0188e6480cb00c443640458b2a306201ed3ad13f9008610f8079082a0114006803d26ce0194010807d0c5e17242e2802b03b206ac0d98d5719e5008601e821f001a3b3c0ec80790042146c03581d126ce0d641b4819b024901f603280a7068a01e434c88590042146c10f841500d60744022800d007a4d9c317876f071e00ac2cc81d9035606cc0de836906be05ac09280cb1aae15241c385c11fba18742fb84eb029e3f3a032c06500f3011401e821f001a02fc282862280d70114053803d00420d0410f800d0a0601ac014900d2112269c4cd8513061e19ec2e081ad1e86053c7f5912b2252268c7c1861f0b8e08b41198c0080d7087c18a404580d6087c006803d022201ac03c8021043e003401e9367008a146c4e480290a0e275c4fa81d1033a12c497789b900fa0e1a022c06b0382008403581d1091a011401484eb069205fa022c0a7068a0112035c0a7068a0d044d480c30d42422405c4045939609344fb403d8042087c01e80c5008a02fc2f44045818a070409680a700d60da40108045070e074406089d727a230ba060c19b15d1011609480450a5e4d44099404583a201140868021018a00a427581d100d60da409c404583a2008405383450a3603040224139924605fa099c1d100d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7459082a100c60f8458f83c10862110c20f8b23161e117c01f80e104fa1f740c88dff1651019e003868907de0fa45d48b970782110c117841f0b662cea030cb1516da0fa45b84035800e00d400780610d0e3bb42f4406196562f3c02ec46d1e4e058a01ac035008e2cac2c28bcf07d2058c6f88bbc806b128c00780070d0e1adc01a829901e2110c25585df08da10da01ad207083e37fc00780070d0e115423685df01522cac5ce8b73174a2f4c01a80e104fa017415081910fb9011e34385de803f32cc0f6400f83c61204007801f163e011c1e6846d008a1a1c34484dd0a32169c3d387570ac20fca023c6730ce21a1c2048ba901760fa408b8bae803f1a2402c93b3008e2c8403387e304da0f04010841f003d011e049805900c22c8c1ca845f000e2c6c9d9804703c61ae433986710d0e1a2435b83c1235a107c79084430fc60a545878253165608e405d8b170c32004415e833309ba14649788cad0722100418687631161024e34483c100ce1f8c13680592766008433986710d0e107c221844d07d22d0c59f81170175019e02c886680c31a241cc84310791003e007804783da1a1400386730ce21a1c0068021082a106c3b78011128617a405685d10c8d003e3438689013e001c1c7819701f6003c00693df008e08e40e782bf043a39fc23680da808f001c00786730ce21a1c127804508da02ea022c1c1240d003e1d586b90d6e11c400780152622004200ac6870d12027a008c0071d99003e00781c11b75003e343868909ba14641dc80b2800f001c343800f002208f49f34011801e004404a8b2a801f001c0078687008e00548228045177a003403082eb06520f44323897c80c31a1c0ed84fe808b001c34386550bbd00560238011001e1a1c00a8247162e003402282eb0c8a0c841c68b1c808b003400886870d12137428c84ff076a2c7c7598f110e9a26540068011064a0c845898d33163900560238007056e00449ef86730ce21a1c34485d323ca2cac23d83971eda2ecc00a804505d6027a022c011165603d400381ab1df90056006800f0ce2005417c8045002605d2023c0110ce619c4023806123ca2cac00e8f0e80c3001c34393e6808f001c0088687208a17945de8b2b1dca05c432b84711bed001e0088687000e011c2f28b2b17aa03d403b801b003a0acc1ec8b85177a16ac20d89fc808f0044023823d00cd011e00386730d6e011c12380611c2a197c301809302b101860238247000e003c3438bbd17aa2e142d5839d0c8e1a92023c007002219cc34386b7008e024c3018e15025a2cac04e85de808f001c00886b90d0e1adc4fe8061069604b2003c011001e1ae433886870d6e16a40038047043e090c11e82470bb200c49a18b2d162a2c5c70a81c921c62c8c3908eb504ae2c640498061040e507c14184490bf2379a049c00d001e004c1df82eb12b5011e00380110ce21a1c35b817f0bd200540f68093268606c40f6868701ea0d4477280a1008d024e00386870bd200540498095801a2c32049c1ed002206da003c0110ce619c42e88e7f0126001c595406180221a1c3448060800f03d403b801d000d024e008806784762caa030c3c114da2c7a008c0110d721adc0338207283e3854049806127be112423682df0cee0a0ca0a409380221adc70a86b900ce081ca0f8449011603f4030406780c2087c0088e150d7219cc34386890d6e0f040338243047a0d1c8218603012a2eac00680930b52177c1a687bd023d025634483c10022019c82193c900c2090c34383ed14da074c5e24093975a2dac5bd8bb501ce04f2033c689078200440498f0100cd024e03080111c2a1a1c35b801505f2197c4fc83a3250d0186008806102fe1a1c3449111030101860088e150d721adc03081eb040d018603086890782019e09c8bc880c3004470a86b90d0e1a2435b85e90bca00544fc81ed02ca081c1e08047808e04ec0334047801e1a1c344896b12e625bc4b8857712d9004600786870d1200440238061176e22941f883c1177a2ee420f85e90a12190400a86550ad207b45df8b6d02f6117401c809280c3011c008800f0d0e1a241f383e317922eb42f483c1002a107c0f6817b04b22dba023c01102fe00840234011a7be087c02380950cba3b4c03081ad0021025610f8047048602545b6823d16fa07240068039001e1a1c34486b7176e22941f880e707823c445dc8071083e142436d86dd089a1bfc3868719167629ac74183c317422d243838d330c0205f45aa8f3116c1025610f8047047a1a1c34483e707d20f8c04a8bad16fe2f14788800d0a1206b40a18b57064a412c0da84dd011e265204ac3e307d20f9c10f8047001e4f7c16386870d121974769861900c24dcc20f844d01560bac26e83330a322a9c325404780da003c34484090782107c5a78443089a2d0a00fc443089a2cea007c6730ce21a24136800f0fc607b412091ad048608d48f283d9086d003e136809501be087c023801f0156379c70a91111e8200742d480fd161e2c5458f8b231faa107c595823d068e2c5c59685f921c62c64007872081fb02ac88886870d1203f40c0c1df02c70fbc5d940fd9bce007407e86b90d6e1974821891f040e06d405240ab803e4f7c054865d035e3b4a054cb431dc210da00fc247003e1a1c3448b43177a3b840f0401f8476091c33986711e82) (ReplayFast.packedGroup 6 0x1a241e0800f0ab20162009c0350026001c1f18b97000210241f68bb70ca62efc15186410042001c1f18b970076011c1c180148027004c344800f0d0e016401bc57b0a1100d601a8bb90d121a1c284857d001d00d600783e7006a15f434483e7006a1a1c2844035801e000435c8675178a11bc24d84310b69004e13483ef2789003e0098035001e00043208007001a00848308061070607040a280110296018c01b93b717a22e6c151804680c71a1c3448a971699018634386890a32000400780350026018403183c102962ebc27793b880c7000400780070d0e1a2424d8a9700c614245cd40638d121a1c007800109362a5c24f80350026018401080e5083e052c0ca8145175e2d340e28443006e43a40b68091167d018600a803b001a41840108641070606f4008814b00c2011c14d82a31e16416c5e84061800e0fbc5cd404781ca0b72009c035001e00040238061179a004c5dd86870d1214241f1849b07822ec2009c00d0d0e1a24236911107b6142470a8bb113f2126c0e0801314d901860238035001e0fa45dd911107de2ec2023c035001e018c023806107d22d52030d11107de2d4a023c063006a003c00086870d12011c5ac80610a120f8c24d83c116a5018e01a800f0002001c35b818f008e1384272800d00c22e6c5dc8edf17021084768866080c31a1c344850909021a1c344849b038202cc4718518808f003c02380070ce619c433b86870cea003427f93df037a0e3c0c18d4908d63152023c1c10d0e13fa01ac6870d122ca401a8b13008e2c9c2708063152d011e38d800e806b003c5948035028a2c4201ac14b164e003408c93b91ee2137c0168de71641003e01a800f0002001c35b86631a520d1c0238b1302962c9a023c71702962d5c1f38b54806b001c00080351a521adc3318347008e016400786870d1201845948b2700ce2c82030c0071a521adc33183470bb21a1c344806107ce2f145e380678a121394031c1c109fd018600680070d0e1a2435b8bbb17722e5c0c785091dbe06b40df8b7d05820874034802f0e0d01665d48bad07ce2c7a023c007000234a435b8663068e1a1c34483ab1e9e14240e0809e807f16ec2f24035800200d401080071a521a1c2f280070d6e198c3438629007e106c4a1403f8d0e1a2420d892b01a6252a01ac6870249007e00393dd01d22c6a007c6b909d6161c9db4001806a007c00382490d1200fc0238b1f1e220f04000800f164a03a400f8b17006a087c35c86870d6e46b402c802f072e0e643f18b21089e3a14143845907ca2d9458c8b2716562c442ef85a9001a0ce40ae81850a12050c2be8b1309ca2ca2023c00f007e2c9400086870d120f7c5908b2b0bbe16ec5968643001a0ccc4fa81b3076a023c558403f800200d410f801f001e1a1c0238b7f053e00fc9e48bc51792177c2d48bad0076001c9ee80710db61c34100832502962d5a01fc00f003e011c5bf800727ba00d410f86b90d0e1a2435b83c11e222f242ef85a9007e46b402c802f07321f8c2278e85050e10945c68b4b112a1c7c79f4047800200d410f801f0d120fb41f38047170a2dec5be83c1283e139c09b841f166a2d9c5c382a30c861ff2023c3e707da000401a821f001e1a1c01f8ba30bbe16a402388a5001a16ec5da8643066627d40d9808f1405011e35c86890d6e0f0478891ad00b2139c01783990fc6113c74282870c022e2c5a488950e3e1d7a01fc035003e00fa000c035043e007c00780070d0e1a245cc8b1b16ee4f7400086db0e1a0fb41f38b95172e2e7427381370bbe2da45cf936a8003001c1f68b950d120f9c5cb8397283e348400040358d0e003c01a804700c217a45e440618d0e17a45d140478d0e011a01ac687006a011e2f48b2a806b1a1c00780670bd22f240998034803f001c34386b700c2011c2f0905d003e2dcc149813a803f001c35b81cf003d011e003806300c2011c1284063801a073c03086770e110186007868700c2027404a826d00c6018400780a10b8616f411c93cf01522f2c151838b05a902a634383e7177e0a8c32182d507060cca050c00f00c601845e480a117aa172c5a740a1843e19cc33886190152173a04ac063043e018400780a1012a170c2e58bc917aa02a60548ba316e502a632182a30d120fb45d983c1283e107c3fe8b42812b003c050806300c22d3c2de8239279e02545df83e71795025633986890d6e02545db846707c62eb43a283c10db61b7420f87590dce1d2459e83c30c062f0471d8395080217bc5c640958d0e0252050c061001e1a1c04ecb2b164a16f459680958c86146a033c00f0d0e17a45a7406380ce018400785c30b962f240318bd480cf003c03385bd169d019e33986710d0e3ec2031c6430042242a030c00f000e2e745cc8b1b0b860f9c5cb405d8bfe38ea01acb73000e1a1c35b82990275003e01a800f000e1a1c38d805d0bbe17a42d4821f00c22c9c0318b1f07c23bb45904063962a2c9c0038b1b0d721a2435b83c10886107c7908b0f276e1d2424a849d0dd206b439180db278e0afc58b40618d0e003c38d805d0bd2001c2ef8eed043e001c344806100ce2e6c0318bb880bb2cac5b98bcf00ba019a049c1a5070100fe0038248806b1c6c01a800f000e1a24030803f164e2e6c5dc822f00c70f8c5d783c10886107c2d98b3e807f001c34480671636)) (q (ReplayFast.packedGroup 6 0x3c0e0839313ea263434988230d521f843cd8ea303b9003e41183930022106c0e0895b001e0d9c08388d4801f33144f88e5f0fb21dcc0078fda8023106c1c98845104600c466289f11cbe1f643f087730f3600440e88cc50c2a1a9c0de81ab0aea088424087bc8063106c4118393070e459c5ef8369238627c2008c0010c2a09bc00383930f223fb44d9874b1385003e000860d1fc63da487f853d1386001c3a589b2800f00040238031000e003c0da8a4d091a294c2428a7b1471003e0238031149e003c5298031008e004401d804700623bec6b58a4d148a3b544cc400f808e00c45278a4500b22944007803b008e00c42ed80cf201a266476a8a4c80b3011c01882c51489011e0d98006808b0ed40d0403193ba04c41c1922f0062278c003803b06d61a6418e8383008a26bc02391f704c6074424580590d023e5406e861907f648ac32487ed058e1d9c758808b08550166131861106b23c1455582c31e75011e02289af00623f044f14045800250040034031800e00ec0108045000200ec003803127f6500430a8f690cd6157c17789bf135e120430c83b924561fb43b387b3085e022c07587411ef500c601d800700620084022d2b3125a011419f8924808b001c0da8934806300ec77d8d6b0b3600c44df403d8c2a028c171853d0626079c176815f06fe0d6a01dc0070366056a01bc6190c3e00f201ac5cd117d00c60f289cc802b00040c540118042246a003c00713b9003e0108900800f23441b2899d1f6e0eb44f2802909d6001c4f1800f0a0238140e889af14f2128c2ae84c1076604a46c784d11945003e46883ad13ca0d944ce800713c600a44df850703a2130480c400791a20eb44f28fb706ca267400380bf137d001e00086150d7a20dc0ea8051070e034c4e6400180021a1c344819d279a000600381490001001e01b8bcf007600dc5ac8007173600445e88035000219dc34385e90062177c11f805b001e11e45c08baf064a005402284f10c862f1201dc011006e2f440038b9b05462d6400086b70c82198433183f901ee2dc402c821f047e2e0489380730e461cdc7578b3f10d22ebc00a838311423c0a018c011006100d601d8001006a3c7402e804702a62dc202ec14f0001011e000803501ee3c7402c823f043e011c434815316b22f345d78b4d17020c940c7801507063a52023c00102a600d4000868701ee3c7402c80470bbe190410f8011000e2f445cd8b59179a2cfc151846900be063c440405980023b9403b8b5d00361adc00382990d0e0034010841b082a116c48c8943093218bc55a4047800200d407b80110ce619c433b823f00b617642ea83cd08da003c8208045000201b401a848107ee1d543ef87530f421a1c344801509ba146485e8b7b16a64e7c7298325019500d601b80350022001c35b86630ce21ae433986770cea2f445cd8587179a2f145dc864303ea38546a44035806a00ee5e7803782a6000201ac3cd0022001c35b86630063000433886870bd208fc018401f836a023a008c011036a1a1c00881c10027003426240118d121a1c28486870d122a5c000801300ea1a1c00f811d09ba4f7c008401f8002004c03a86190d0e007c0418011006a4a1a008c001000e0e3c0088bff029e05240378bcd169a2d6423d833909ca2ee201ac001002601cc3438689002a0e4426e8519175e4bc41e083c7283e0ccc0518443177218042618b4d0de60ce41e889fc803f001c000801300ea1adc59f8035003e0a6201ac00717361a1c01a8b7104fa258a01ac001003f37ec5e740138042000400386870d121adc77293d708360a6449d81a6801f000434493b4800300ec00f8013001e0fa41f783f1000200d424d8bb6803f4edc009400f8026000400f800f09364eda007c013001e0004343868907822c7c1f08a6d16423cdc70a89f90621007e0098001000e1adc6948663164a0f941f58b21026e2c7a009c00f0d0e1a240098b27008e2c8400f8b1f07be00dc592401f8026003c3448f11003e2c4c0d1840a803f1a241e08013000e2c6c00086b700b20184031805d08860f0c3318b25003e0194033829f053a2c5c27e8b1880cf2c545918457043e001c58d800f0002190433986b700ce2c64304810f0bce1b5c03c8b1c80cf003c23e8677057a31dc61440658d12014c1e38001000e1adc1e084430cc6018410f86b91e423c4400787e30472026c0518287162e2ffc2128b19163a3d94588405d80c6004c02c8061043e1a241e08b27000e0004343805d0bda142202ecb0f0d120f0420f80071636000432086b90d6e194c2278399235a032458a87fd053e0a7458b805d1631018e0098b2a80c31a1c2f28b2a80b3004c030802100b101862d486890782001c58d800f00021adc2218053078634a43318b25078e2c8c2ec847d0c6216f400f845703862c5c58a8065030a30a202cc6890782107c009800f0002016403091ad0386176462f40618d121adc35c83c1083e004c0078001000e19dc02c91ad03860e642ec844f0cc2062424f863118ee318202ccb0f000e2c6c00086410d6e2c5414c87fd053e0a741518b1716322cb43148e3a808f003c00080070d6e22142bd80468027004c01dc05900760004007849b0d7211e433a8e150b69016600080070d6e011e69483470cc500ee2ac800e8027003c009803507da0f8c2ac8bb6806b) (q (ReplayFast.packedGroup 6 0x176c183404d801e33c402684d30032028c35840a79b3a36cc1f48c408147003c3518f70810b003c35986a1025d015e007801d00ae01540278109193a128c32e86ad07410206704800e80ff021403f400f801e0202050c05f008701d4021409f81aa393204ec4f90a6d026e1fd91af00bd025e0cd8ec2812b38b46f28dc4807f00fc02c409183264df2040c08101a5023e64583e717b9022e0458bd907e23222045c3e507d22f6a043c08719d20fc45f9408787ca021a044d18522da483a043c3e917e9020600781b3016501fe044806e80b7016c2c3407d98ee159a03dc10b26f9010e021806880e701d402184d6800f148c00340718a4a001a037c527000d018e202800680bf1034003405b8ab6001a028c51f000d012e2988006808714b4003403f8a56001a01ec0210e7100de0068622802714e432d4001851a0002007c00f006e0e1a007c00f0a3617ac009400f801e00fc0038617006e0e1c01e807103a100fe01f80a10a5e018a01fc41f001f00fc050800f01be187c037403f81421904007806f0c322154047403d8a8a003404d869912cd004e01f8013007e027430a804300b607440728095009620e4003803d06ba0d640ab8313229a026a01ec043009620e4003803f013a185402d80e5012a07441c3800f0b1a094c01e809b0d320dac0889001061647ca01ec043009620e4003803f013a185402d80e5012a07441c3800f0b1a439401e815700f60282025c0430c2a016c09f8387001e16341fd82fb03520e9c1cf854122162bbc1ad835d21ca037c33e8267013609e434c8f06806f02b413180370a3600fc021801315f24c741ae807f08ee17ec0af8c2b00a2025c83640378096184413180ad00be004c01b800d01361a64043800700e621542ca86350c6603741fd808b0fda1b04361854506d22af40e8407385d6306c0f1800f0c82037c057854c80bf02b404380070c22098c13680ab001e017c1c181bb2076324c0e8808103c6151406f87d100f9017e3208611015a01cc04583fb00be0b92039c09d0fda1f043088263015a00dc915827b013601cc048408b8f0e02b40438007239e02a2043cc3d010d01be243934f212a1efc6eb83b30dde0e1c1bd81e30b12022c20f80ad013e02743088263183629fc649806f0e763be204fc3692456092c04d408b890e4d3c33486e4810f021c18486111d26306c0778263011629fc9638b4101b5022e050808b001e16541b880de810f021c0f1800f01423e5430c837a810f078c00786810b2a3e4c05780de80bb140c1de4051a8160882025c0210121010e01f81970086003472e4043808600fc0094043a24a010c1b4803f0c2a012c16182bb06fa0b8c33293610c4a05e40f18e2703e2003c08185d9005a037c6c08357070d012e892803f0ade3162021c043032e00fc07d81c500960aec84f820e809700341c040438c2a016401885790b02010c331403f838206cc02e804b00a20bcc30a80870782027c284803e813f014404380cb001e0bcc30a809f070e16340519325045249ac30c825301e217cc08989fe8147459c329805d0bca021c0288615003e14fc17980fb1c164944219837326ce0d54294867b097a04aa04fc0870c2a017400f82f3198e17944fc91a30fd5021e30a805d0146012c179809f007e021c30a8445003d028e02882f30c2a032400e81c30b7e030422380588097185402580a6813f01442844087852a127c24b8c3f22cd00fe3318667007e042202ec051001e41e417986151f1206cc0de8cc717be065c06f805d0cc6186454a8221070e1a5499480590f2a1eac38e85af010e0ebc1da83df13820f842ba4087843e0bcc1c186150c8209b412981cd054a2adc14a8255048a111c75a8c150e6a0b5a02ec00d17be037c7c48197037a06cc02890790c2a1ccc00f842901b635ec23684cd01960f046e88a970a12360c69585ab1b2d014600681c107a60bcc30a91670146014433186670bca16ec02c911d010e14e405d81d7099e05a2028c0fb05e6028c30a83d30366459c0288059010e027c847838701a20dd42408369000e41e42528f2b24d6382c23885e504be2894062816900ba19ec33f827880bb2acc1d4805c818b13ac43d4051814641e402840a3a2ce06cc5ef80df01463a442408e05099a098c1b483d3000e031404f40a397be037c0d581bd22ce0da41e98007001e41e417986150c3208841c391eb013e1fc4362409f81ca38141c3800f0146027c1e9800707fa0bcc2c68615076645f43b487b524fa497c73e40e595420e0c00940e186d6248a007c00f13ed00de007803681bf003c4fe40d3801e41f2065c00f14d902ee00788c48167003c94340ad801e2162055c00f10a502a600789d88147003c52d40a1801e26ea04fc00f1505027600789a88137003c4ca4095801e272a048c00f1219023e31d851a80f305340a34075896e001a039c2a9054d012e772824100963b5a038c535003d01be17882e118aa059c1ae400f801a003a036d02b070d01a6290800680cf445c003405f82c2098c19680dd0c0e18942ca828f26c50146028805e80bb12e42cb805c80030004405406580021962031c0011c01018600082ca80bf00047f1405d80021d8202dc0011fe101660008878808f0004627403b800210e2018c0011be5007e00086bc802314bc003400f801e007c08e400f8a22) (ReplayFast.packedGroup 6 0x15ca04ac00311ad024e008800f00520324010809306d6003447f84ef1246132c28390890d42241c05f80ba8127032c068809313ae13bc04a4093805203241b580d1012613bc4e989d1076a0972049c02901920dac0688093109a27c2068d131001d024e1da80928197003c01480c90bba1ad43358efb09d60744008836b12464aaa064c00d005203240e881b51cf50326006833f130d02ee1e88d9a812b27d44fd89d7076a0252049cfcb0c7100a60088029012602ec4cd4029801e004404985051332141c27586a10052473426540298022266c0068021019212c401440c98022003c35091cd121d024e00787270022024c006899b017e366c1e889a2817f00448228f3707b636dc6d98aab158d024e007801101261a848da9089099613cc4cd409381260044007899b09de266400984f3001a0fa41e884e314b242240cc867b0f6e135c0a78bea8127003c008899b09de26640098089017e0034062891d033215043db8cd30126282c7438a06812700440068325064634bc6b782bf0125031627981d08183003c008844b099502fe008800f004239144cd80bb271223e205dc00f0022003427585050a0e266425880bb140a295c014c0290a92213a05dc4b1076a38b43bb87710eaa3714008800d14b200a4503407980f20ed455440b7805e314412f83588147035c06380d908de028a050c6af001d02260098f830e9d000e044908f06ca000c00880b6806b003c28085410a9e0cc402180a12491000e0078011000614041738e550176266c4eb89d313a200d44c340bb801e004400182e7003e14041b289a71346268430f83d10b1616b437b87a30a821f0c90b83308137003c28083310516010a02fc3d10bc6368a001c08903a2026c05d80bf06ca00442798549134e12341b0862d0ada0cbc4d186190f2a0e1c001878700bd02fe6b5800e8177004405d409b815a026c1b280be80bf0fec6e6805e817f00440e884f3134e1234197862d1e520e1a04dc00f1c8a026a05bc02111f1026e0e88089015a13dc3c98dd70ffe18ac310808d8042241a044c011011a022404d80b701770d944cd40b783a202dc30c85150ffd02de00880af03a2007c05d8387016e18b4310920e817707442798549016e44141b4931c816f1214059c02111f502be00888ec8137022404d844b001d026e008853300b223b2044c00f011214cc280808d1ede3bec844867b09aa0eac04d8481123a150405580af136607cc4dc40af8022121c8c240ab936a121c4fd409b80220234054920f002202ac4d0809b13e902ae00881a1230902a64c689930342263a044c00f011a14149c4800d002204340e880a90a9213cc2b687931bae0222054c0111336261c4eb89d301370dac426408d801e033c0078e450119025e89e800e811b003c35090890022074408680ad0c5a13cc53a91851e5202341c3406b80d6021601088fc80d7003c4de800d1df6141c8da80398022266401c89c9138a270c1e888bf0b161bc201cc0111332286c50c8177142d00a63bd8dd70a92025a00fc6950d2e274a008c00f010a13d40e880a9003e00444de89d700d62742008c00f09ea074400880a9003e04148988085005213ac01c809b135602544da401f803e003a04dc00f09ea074401c80a92262021401484eb0136272410889fa8137003c27a81d1090a003c27a809b03a102a6010800f00720214008802909d623ec47f88fd120a38b43bb87a50152391436489068153003c04288fd09ea0744035890a8073004404280b7023500460d98011015201b401c89f480db39140074039802204040078011005213ac4e8803903a21234491832f0a1e0da403640a9801e02a4008802909d627444f88379015502a600780a9002227444fa84f5026a0742056c02111fd02a60088100807313d40074011801e00e4008801fa02e10d2008c0390c26007c00784f503a202a41da8011004223fc0078543005213ac7af87710ef612cc006802111ee066c04e40a9801e00e405480ab89ea0742054c085137a04d493f4039801e13d40e8803900d6003c04289bd091a026e01484eb069101ae007848d005213ac7a94039801e13d40e88085005213ac4eb89c909620ed426392630eee1dc41c387a51bae02a401c85db1216425c4b083d7002244e404d8cc28073003c27a81d1010a27241da80a9005213ac4eb84b1098e1ddc3d487550f4a178c4fd821f0d360f442c58e3f07e60fd42d685b10b4a151c2a5848f00720ab403540a9801e02144e489d7005213ac84886af13f61a2c45c40a398e2010a042c0bf001d015e246892080ab2fa41918c1e809f274c2a48a2a809b0f841f18c22809300842018be9180e0c94488401d801e175c1ed4013801e1ad400785390d762a14024804d0bba1ac433d8013003a0f14269936d038616847b8404d8a1a003c02486b10cf600742698a850a7614e435d936d1ee23dd47b081fe8093003c29d802911d900767f584d521c21b8c024804d001e1ad48da801d1eea09141238c9c809b003c9c484a2809313547f586e309b243840098049001e0e6c35d80290d6a01344d28298809b197425440499fd61364870800f0d621a840a7801d801e00a45f38108802f1ac40074013801e33c429986bb0036005c00c8013003a00a402684d9009201540278057193a0a5c6f383d507b20ac404280c70d5a)))) (q (q (ReplayFast.packedGroup 6 0x494011803109020fac1f8803b001a02bc0998095018a025c0da83190cf6135c26a8cf1004a053c02d812117d230e404382af030e124424480e301d228440458c130002029201dc101004600c41f8811f0112005418e8133012a083411f80548063008c080811f0112005406c8125000637fc018831d02660254106823f043a01541f780af02de031419184951e4a3332018c015000611c40928dff023e02240068133012a00c40b78d7513a6187c4eb4031801a04944c9802f801a005400180a3023e00bc1c480bf01de153c743402f801a005400180a30026047c092864d005e025c33d84d50756024a017c7c90f361efc6eb815122da013a011c11f01120054092800d026635c401180031bfe11c46d086bf1b49008e080811f0112003400a8095026635c422a802f036a049c0aa8073048e08fc26d8022805f120400680d7012a037466a81331ae211540988139063219ec6d29315055e053c0918c3300b6039c0c38cea802b040408f8125043e0034022802f0026022404a8043036a06b409c81bf0cf619e498a84d5029e00c404d807f0216036c001803b19aa037461980e7002a014421d8ceb105e023a00ac0891866004c03f80db0536135410f8d99007a017400a820504ca1b2c4f58d311a8e023c121872f1aa900f622b801309aa02247bc808f007a108c0c68a0f141a16dc508403b802601fc26a809b075602bc98a814f07ce116408883cf0076014461d80ab0536087c20f805d07fe071c102875d10ea302a018c0130ace04ac018870e8087047c0178089008a049490391f5000602f46d080430a9e4f42021c01300ea019c0218f97189a011c08940bd822203e204ac013183900be022800d023e04941ed809501ee00bc24080fb240e37fc05e81ad027219ec079803907a203744c683b51b060fcc09e87531dd601a206eccd506460c946b88d31057e0372017c0f7024a047c0068045012a0f6c001802f022233541058125023e040400680f700060444022809507b604140da80ed048e043a088c3df07a202ba087cd550716051a082d1f5020a288c51683d10a923682082c48d1382287c0a08a2881ef047c09280f7240e000c07cc1d1091a27ea07bc11f036a0452076c15502d6042204ac3db02920654861901d02860094084848101f637fc05e8007012a02bc2a78d92812b03b401c83b5044a153c1184045801a047c0928045032a02540019207025201bc079c0af01db27441da89bc812b03b427780c5025200e2022c00d023e0494022800307d60fc41f280ed09de0f6c01c8013018a06d40d68139037e04ac33d86790ace4c5403f814f0222036c079829b17d204ac2a08487090612440c38bf300a2036c0798095141a28bc1de861f04ca30e47ac863681e72fa402a8325057e301a04ac1f3012903b61f580af81de274c4eb81fb13a1011608f8125090203ec90380bd027219ec05789d313ae274407684d5008a26f2076c9d309020eac0d040af824a481c09c867b023e03ec05e8f13001a13bc01c803109a901be277803880631104018402f805e0f7403b403b80de00ec1e54023980a36846988cd51aaa32840c882ab01d2008a048c02101d901e608783d9005a18047b84077a81e011c00d8109092601dc6fd823f0dbe04242498003047e03dc123863700d601e471a8d971b0634ac2d589fa80f318dc1f28d4d1b12190c55484ef13ad01ae31b83df07d601e46d2405b81ae4e6c048805a804f00bc013801b00d5020604080c9020a1432023c02f018e0f5407980fb015e011c17f802b004e006c0978553022d03b6485848d028902be07d80f3021202bca0740a7814e03b461a83e5188903b61f88c0c815f011c07d80f3021202bc017801b1d56178a023c0fb01e60424017802b004e006c07e940f0276011a057c02f018e0f5407c80ed0056009c087814b03d202bc01780c707aa03cc07d810900360f140dc80648297052c07980f91ba20eea0a5c0fd01921542069c0d306ca230a008c0111cd1051e00889808133004404c400f8cd6003a0a2c011099504fe00882d8806f004401b413d8516003a09dd0d5001d04e6844800e826f004416d40ff802203fa09ac011067904ce0088aaa826300448eb412d802237e2095c91d001d04a63dd800e824b4e24007411fa36a003a08ec0111fd1046e00892aa823323a40074117a3c2003a08ac011241d044e0089162822300448c2410f9caa003a085c0111ea90416356800e8207141c00741018d6a003a07ec6a1001d03de2ee800e81eb004448740f180222962077c011133503ae008899881cb004452f40df8022295a06ec0110701035600889a281a7004447c40d180222682067c01114b9032e0088a628193176c00740bf8022281a05cc011060102a6282800e81270044054836b134e268c0d089a080d7045409f40298022388c47c40038052024c05f800306d6010403581d0808326f491189228007003c01480bf0082033c1b5800313a602540da80b903a1000e0078029017e0dac0208d6b019207440da800311aa16dc46d40c9801e004401480bf06d601046b5800d019e141406489231aee275c5558f170c3e36da064c4f3109a275a05fc00d01262614014800f001a4acc73d40418042024c042800d0176003c2828013024e485425d80411ee102ee00188c2809f274c515804f09e6) (ReplayFast.packedGroup 5 0x946c1854124de0f02013c01b00260162012cda100fa00fa011c08d015a0f440a284f30a9236840088565033e0d6a00dc0010102023400580ad00360f6c02f401b8002009c056400b800202b40108081003603640998023026e002c31b85f1004a009e27980c0804b00840008d7f004a34fc19080f4804704cc00080ad0042006c02c80170032004c33e808506b63e4c27783b5096240749318c05122d006e04080010046003404182191012006c05b4023801a0004040829080330084482401580ae128c00140118266026415c4005819612340784001801a005406c811f024a006409880110756000431b81ef05d2009c001400180220eac00a8019026204cc092800108d6128c7b98107094614f423580c70c1e180c88482130b3a0012000c011002a00640988001023e0494001802700463f7c203806a804f0064092810c804b35fc1c48d6280470eac05a80328023005400c81310002049409980d9023e008c0128481021a0044239847b08f202c4641812d281e4d6475e821d1de5004600a801902620494012811f00020744086853d0902008c09980d900ee004430c863708ee3f84174860f0162420402990cd00e2007c1b74011804e11d405880110c1e4424256402788fe320c1e083990dd6018c2a280a6804b008c00c8001024a047c0e885750f2a1dcc0578e2d0071008e0008125023e01bc0574019802e19f400a8133000206d400c80250782125402d835a803306d4092811f02020004079806f007200540998019076a0ec4011823f029230144c64023802a04cc000811f00f204244bf8495026900660118125023e040400080f300de005409980d71ada009c0a1802b003200b471e402782aa334412383231aa20e240a34023800205cc0a780170cfa19ec00a80d7023e04940da8079021237fc2c1846b00d201ec01340018026003400080970cf6135c26a814f005d00060068095002a04cc01180010202047c09281310062046403981550756136c11f80af180a137c65c4031824e04c2017c015012a055406b80970cfa0094093802700b64df40514027802a035c08e402380260054066800d026600bc011814f087e135c33d8097004e04c2017c00d012a00540998001023e022409283e707c6000c0578dff07a205bc0178a328047003404a8001023e04940118bed07ca0f8400180af1bfe137c5f74023801a025400a81330002047c04481250046000c6ff8031015e275c017804c8063138c3664023801a025400a81330002047c0448455024a12041f281110212048451980bf02aa0094246849106da049c09f818700b62fda000c11f0112004c00a8455018e)) (q (ReplayFast.packedGroup 4 0x74406a80d10a920f4446c4007800e002c004801f000600441da81d1001e261c1b5809d02360d9402c804b119d003e00084eb0a923ea471f848106c60f44007895c8023263400580090002007c00184eb03a227c44e883d10a9246e470f87fa8017000c0058007138200444c280eb06d60104240800f1a09004600580031382002400084eb137a27141bc89c8801702a4000400981fa001c06480a0800f0084001800900da242c00a8065000d002600380030042023405683d104ea019400080ad015202140a284eb01660ec444e40078042034a001c1030003000c0408f41001a002c00080ad011a0f440088101027219ec00b80070cba02e2003c1b5004223cc056800709de021400984d709aa06b43db8e73062e0024646827d03da342a004c54f006a0f2c0344007804200dc6988d55053e36842aa854f0aae160c034800700124074645870104fa012478e8d08802f15fc0014011815a02341e88f41028a13cc2a48da1013e030c61340038102000c0058001001a0084056808d07a2005c048814509e6152424280110166184c07f80291ae1005e00080ad004204040da801909de005a00cc1b5011a178c00c858b00c202cc571801781760212005c00d00020204056800b011a006c080801d002e00641e8867d0046009c04284ef076a) (q (ReplayFast.packedGroup 2 0x2ba000c003000e002c004801f03a2001400084eb0a92003c1bc83d11c7e1fec1da878314621fcc8dc400f800213ac0078aff145e1234070400f800213ac1da80f91f51001600084eb001e004400280cf076a3ea2008c54906f20f4446c80e4801f03c43e580de800f002c004801f0006001c077800109d6) (ReplayFast.packedGroup 0 0x680090016001c00089d1076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33492 : (runProg 6 (evenMask 217) (s33492,get4 s33492 0) p33492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h90 h93 h94 h100 h107 h114 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33492 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4162,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5413 u26 26) u90 90),Z942,Z942⟩,⟨Z1894,Z6805,Z1894,Z1894⟩,Z2764⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5732 u114 114),Z1103,Z1103⟩,⟨Z2030,Z6978,Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5080 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1230,(R Z5855 u114 114),Z1230,Z1230⟩,⟨Z2280,(R Z7520 u52 52),Z2280,Z2280⟩,Z3424⟩,⟨⟨(R u80 Z689 80),(R (R Z5314 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1604 u127 127),Z6434,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2493 80),Z7798,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4264 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5475 u107 107) u114 114),Z971,Z971⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,(R u63 Z2836 63)⟩,⟨⟨Z292,(R Z4602 u107 107),Z292,Z292⟩,⟨(R u7 Z1137 7),Z5771,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z7154,Z2076,Z2076⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z467 76),Z5141,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1346 28),Z6002,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2342 u125 125),Z7601,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6574,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7827,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z5613,Z1008,Z1008⟩,⟨Z1962,Z6875,Z1962,Z1962⟩,Z2878⟩,⟨⟨(R u71 Z319 71),Z4711,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5797 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),(R Z7246 u52 52),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z525 76),(R Z5180 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1399 28),Z6090,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2401,(R Z7630 u52 52),Z2401,Z2401⟩,Z3583⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5375 u26 26) u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6654,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2648,(R Z7851 u52 52),Z2648,Z2648⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z5643,Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z337 7),Z4964,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5824 u114 114),Z1210,Z1210⟩,⟨Z2196,(R Z7330 u52 52),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R u93 Z631 93),(R (R Z5205 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6266,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7728 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3668⟩,⟨⟨Z859,(R (R Z5393 u26 26) u90 90),Z859,Z859⟩,⟨(R u36 Z1820 36),Z6741,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2714 u114 114),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z947,Z5439,Z947,Z947⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4523,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5740 u114 114),Z1114,Z1114⟩,⟨(R u36 Z2043 36),Z7017,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5084 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1234,Z5864,Z1234,Z1234⟩,⟨(R (R Z2289 u100 100) u107 107),Z7548,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R (R Z5319 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1611 28),Z6462,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2507,Z7802,Z2507,Z2507⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4274 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5488 u114 114),Z976,Z976⟩,⟨(R (R Z1945 u46 46) u54 54),Z6858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2852⟩,⟨⟨Z296,Z4635,Z296,Z296⟩,⟨(R u7 Z1145 7),Z5779,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z7168 u52 52),Z2080,Z2080⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u76 Z481 76),Z5154,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,Z6018,Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z7607,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩,⟨⟨(R u80 Z788 80),(R (R Z5350 u26 26) u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1706,Z6602,Z1706,Z1706⟩,⟨Z2613,(R Z7832 u52 52),Z2613,Z2613⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4296 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1017 u92 92),(R (R Z5619 u107 107) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1971,(R Z6881 u52 52),Z1971,Z1971⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4939 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1189,(R (R Z5802 u107 107) u114 114),Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),Z7262,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5187,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6142,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,⟨(R u63 Z2407 63),Z7679,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5379 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),(R Z6682 u52 52),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2657,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),Z5712,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),(R Z5030 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,Z5833,Z1217,Z1217⟩,⟨Z2212,Z7378,Z2212,Z2212⟩,Z3375⟩,⟨⟨(R u93 Z644 93),Z5220,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨Z2454,(R Z7732 u52 52),Z2454,Z2454⟩,Z3674⟩,⟨⟨Z891,(R (R Z5398 u26 26) u90 90),Z891,Z891⟩,⟨(R u36 Z1827 36),Z6757,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2718 u100 100) u114 114),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4192 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z5461,Z958,Z958⟩,⟨Z1911,Z6831,Z1911,Z1911⟩,(R u126 Z2807 126)⟩,⟨⟨Z269,Z4543,Z269,Z269⟩,⟨(R Z1123 u94 94),Z5748,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2049 36),Z7024,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),(R Z5093 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1256 u26 26) u29 29),Z5958,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7559 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R u7 Z725 7),(R (R Z5323 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z6486 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z7810 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z984 28),(R Z5496 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,Z6864,Z1951,Z1951⟩,Z2858⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5786,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7216,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z509,(R (R Z5159 u107 107) u114 114),Z509,Z509⟩,⟨Z1384,Z6038,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z7614,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5366 u26 26) u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u36 Z1723 36),Z6618,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2637 u52 52),(R Z7842 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4303 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1022 u92 92),Z5627,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1975,Z6887,Z1975,Z1975⟩,Z2908⟩,⟨⟨(R u71 Z328 71),(R (R Z4944 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5808 u107 107),Z1200,Z1200⟩,⟨Z2177,Z7268,Z2177,Z2177⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5197 u26 26) u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u93 Z1484 93),Z6198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 Z2415 63),Z7708,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1773 36),Z6698,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2661,Z3839⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4364,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1078 30),(R Z5718 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2013 71),Z6926,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z364 71),Z5054,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5840 u114 114),Z1222,Z1222⟩,⟨Z2245,(R Z7393 u52 52),Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u30 Z658 30),Z5264,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1574 u29 29),Z6386,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7778,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u36 Z1836 36),(R Z6762 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2740 u54 54) u61 61),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4256 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5468,Z967,Z967⟩,⟨Z1921,(R Z6837 u52 52),Z1921,Z1921⟩,Z2825⟩,⟨⟨Z288,Z4575,Z288,Z288⟩,⟨(R Z1128 u94 94),(R (R Z5755 u107 107) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,(R Z7036 u52 52),Z2064,Z2064⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,Z5100,Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5982,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2328,Z7580,Z2328,Z2328⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5342 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),Z6514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z7819,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4286 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,Z5600,Z1000,Z1000⟩,⟨Z1956,Z6868,Z1956,Z1956⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z315 7),(R Z4674 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5792 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z7224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z518 u12 12),Z5173,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1389 u92 92),Z6070,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2391 126),(R Z7625 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u80 Z799 80),(R (R Z5370 u26 26) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1729,Z6638,Z1729,Z1729⟩,⟨Z2644,(R Z7846 u52 52),Z2644,Z2644⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4308 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),Z5633,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2916⟩,⟨⟨(R u71 Z332 71),(R (R Z4948 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,Z5818,Z1205,Z1205⟩,⟨Z2186,Z7284,Z2186,Z2186⟩,Z3335⟩,⟨⟨(R Z620 u29 29),(R (R Z5201 u26 26) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6218,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2423,Z7717,Z2423,Z2423⟩,Z3661⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6724,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2699,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4434 u107 107),Z194,Z194⟩,⟨(R u30 Z1084 30),Z5725,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2021 71),Z6956,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5075 u26 26) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1226,Z5848,Z1226,Z1226⟩,⟨(R u36 Z2253 36),(R Z7499 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3413⟩,⟨⟨(R u80 Z680 80),(R Z5283 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1584,Z6414,Z1584,Z1584⟩,⟨(R u80 Z2484 80),Z7788,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3713⟩,⟨⟨Z926,(R (R Z5408 u26 26) u90 90),Z926,Z926⟩,⟨(R (R u36 Z1844 36) u52 52),Z6793,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2746,(R (R Z4128 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4166 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5415 u26 26) u90 90),Z943,Z943⟩,⟨Z1897,Z6807,Z1897,Z1897⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4455,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5736,Z1105,Z1105⟩,⟨(R u36 Z2036 36),Z6988,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5081 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R Z5857 u114 114),Z1231,Z1231⟩,⟨(R u76 Z2281 76),Z7542,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩,⟨⟨(R Z703 u94 94),(R (R Z5316 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z6438,Z1606,Z1606⟩,⟨(R u80 Z2495 80),Z7799,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4269 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R Z5478 u107 107),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z6852,Z1928,Z1928⟩,Z2838⟩,⟨⟨Z293,(R Z4607 u107 107),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5772,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),Z7164,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z470 76),(R Z5142 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1347 28),Z6006,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2344 u125 125),Z7602,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R (R Z5347 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6586,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7828 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z5614,Z1009,Z1009⟩,⟨Z1963,(R Z6876 u52 52),Z1963,Z1963⟩,Z2888⟩,⟨⟨(R u71 Z320 71),(R (R Z4905 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5798 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7247,Z2136,Z2136⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z545 u107 107),(R Z5181 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u28 Z1401 28),(R Z6094 u52 52),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2402,(R Z7632 u52 52),Z2402,Z2402⟩,Z3585⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1760 u100 100),(R Z6666 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,(R Z7852 u52 52),Z2649,Z2649⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1058 93),Z5644,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z338 7),Z5010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z5825 u114 114),Z1212,Z1212⟩,⟨Z2198,Z7338,Z2198,Z2198⟩,Z3357⟩,⟨⟨Z632,(R (R Z5206 u26 26) u90 90),Z632,Z632⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6278,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2451 u127 127),Z7729,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3670⟩,⟨⟨Z864,(R (R Z5394 u26 26) u90 90),Z864,Z864⟩,⟨(R u36 Z1822 36),Z6751,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2715 u100 100) u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4178,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z948,Z5440,Z948,Z948⟩,⟨Z1903,Z6814,Z1903,Z1903⟩,(R Z2771 u125 125)⟩,⟨⟨Z247,Z4527,Z247,Z247⟩,⟨Z1115,(R Z5741 u114 114),Z1115,Z1115⟩,⟨Z2044,Z7018,Z2044,Z2044⟩,Z3018⟩,⟨⟨(R u65 Z418 65),(R (R Z5085 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5866,Z1235,Z1235⟩,⟨Z2295,Z7549,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u7 Z720 7),(R (R Z5320 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z6466,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R u57 Z2509 57),Z7804,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z978 28),Z5489,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6859,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2854⟩,⟨⟨Z297,Z4639,Z297,Z297⟩,⟨(R u7 Z1146 7),Z5780,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z7172 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3105⟩,⟨⟨Z484,Z5155,Z484,Z484⟩,⟨Z1378,(R Z6022 u52 52),Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z7608,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5363 u26 26) u90 90),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,⟨Z2632,Z7834,Z2632,Z2632⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4298 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1018 u92 92),(R Z5622 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1972,(R Z6883 u52 52),Z1972,Z1972⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4941 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R (R Z5803 u107 107) u114 114),Z1193,Z1193⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7263 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5188,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 (R (R Z1417 u12 12) u26 26) 28),Z6150,(R u28 (R (R Z1417 u12 12) u26 26) 28),(R u28 (R (R Z1417 u12 12) u26 26) 28)⟩,⟨Z2408,(R Z7685 u52 52),Z2408,Z2408⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R Z5380 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6686,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2658,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4355,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z5714,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),Z5040,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1219,Z5835,Z1219,Z1219⟩,⟨Z2242,Z7379,Z2242,Z2242⟩,Z3380⟩,⟨⟨Z647,Z5258,Z647,Z647⟩,⟨(R u63 Z1560 63),Z6370,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z7769,Z2459,Z2459⟩,Z3675⟩,⟨⟨Z902,(R (R Z5399 u26 26) u90 90),Z902,Z902⟩,⟨(R u36 Z1829 36),Z6759,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2719,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4220 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z5462,Z961,Z961⟩,⟨Z1914,Z6832,Z1914,Z1914⟩,(R u126 Z2812 126)⟩,⟨⟨Z270,(R Z4555 u107 107),Z270,Z270⟩,⟨(R Z1124 u94 94),Z5750,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,Z7028,Z2054,Z2054⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),Z5095,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5962,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7562 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3447⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5324 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1666 1),Z6490,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R (R (R Z4280 u26 26) u90 90) u107 107),Z35,Z35⟩,⟨(R u28 Z987 28),Z5500,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1952,Z6865,Z1952,Z1952⟩,Z2863⟩,⟨⟨(R u7 Z305 7),Z4659,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5789 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7220,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3121 u92 92)⟩,⟨⟨(R Z514 u12 12),(R Z5162 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,Z6046,Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z7615,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u36 Z1724 36),(R Z6622 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2638 u52 52),Z7843,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4305 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5629,Z1023,Z1023⟩,⟨Z1976,Z6888,Z1976,Z1976⟩,Z2910⟩,⟨⟨(R u71 Z329 71),(R (R Z4945 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1201,(R Z5812 u107 107),Z1201,Z1201⟩,⟨Z2180,Z7273,Z2180,Z2180⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5198 u26 26) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u93 Z1485 93),Z6202,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 Z2417 63),Z7713,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3653⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z6702 u52 52),Z1791,Z1791⟩,Z2663,Z3840⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4427,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1079,(R (R Z5719 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6927,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5057 u26 26) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1223,(R Z5841 u114 114),Z1223,Z1223⟩,⟨(R u36 Z2247 36),Z7490,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3386⟩,⟨⟨(R u30 Z660 30),Z5266,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1580 93),(R Z6394 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7779,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3708⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6772,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R Z2741 u54 54) u61 61),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4261 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z5470,Z968,Z968⟩,⟨Z1922,Z6838,Z1922,Z1922⟩,Z2826⟩,⟨⟨Z289,Z4578,Z289,Z289⟩,⟨Z1129,(R Z5758 u107 107),Z1129,Z1129⟩,⟨Z2070,(R Z7105 u52 52),Z2070,Z2070⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5119,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5986,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2330,Z7585,Z2330,Z2330⟩,Z3493⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6518,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7823,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4287 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R Z5602 u114 114),Z1002,Z1002⟩,⟨Z1957,Z6870,Z1957,Z1957⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z316 7),(R Z4682 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5793 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z7225 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z519,Z5176,Z519,Z519⟩,⟨(R Z1390 u92 92),Z6074,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2393 126),Z7627,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3560⟩,⟨⟨(R u80 Z800 80),(R (R Z5371 u26 26) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1732,Z6642,Z1732,Z1732⟩,⟨Z2645,Z7847,Z2645,Z2645⟩,Z3823⟩⟩,⟨⟨⟨Z87,Z4327,Z87,Z87⟩,⟨(R u93 Z1051 93),Z5636,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2920⟩,⟨⟨(R u71 Z333 71),(R (R Z4949 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,Z5819,Z1206,Z1206⟩,⟨Z2187,Z7287,Z2187,Z2187⟩,Z3351⟩,⟨⟨Z621,(R (R (R Z5202 u26 26) u90 90) u114 114),Z621,Z621⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6222,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2429,Z7723,Z2429,Z2429⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R Z5390 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6726,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2701,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4442,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),Z5728,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2022 71),(R Z6957 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5077 u26 26) u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1227,Z5850,Z1227,Z1227⟩,⟨Z2254,Z7508,Z2254,Z2254⟩,Z3415⟩,⟨⟨(R u80 Z682 80),Z5296,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1585,Z6418,Z1585,Z1585⟩,⟨Z2485,Z7791,Z2485,Z2485⟩,Z3716⟩,⟨⟨Z938,(R (R Z5409 u26 26) u90 90),Z938,Z938⟩,⟨Z1871,Z6795,Z1871,Z1871⟩,Z2757,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4170,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z944,(R Z5437 u114 114),Z944,Z944⟩,⟨Z1899,Z6810,Z1899,Z1899⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4458,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,(R Z5738 u114 114),Z1106,Z1106⟩,⟨(R u36 Z2041 36),Z7003,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5858 u114 114),Z1232,Z1232⟩,⟨(R u76 Z2284 76),Z7543,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3427⟩,⟨⟨Z705,(R (R Z5317 u26 26) u90 90),Z705,Z705⟩,⟨(R u30 (R u28 Z1607 28) 30),(R Z6442 u52 52),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R u80 Z2498 80),Z7800,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4271 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5479 u107 107),Z973,Z973⟩,⟨Z1931,(R Z6854 u52 52),Z1931,Z1931⟩,(R u63 Z2839 63)⟩,⟨⟨Z294,(R Z4610 u107 107),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5776 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z7165 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z477 76),Z5149,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1349 28),Z6010,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2345 u125 125),(R Z7603 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),(R (R Z5348 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z6594 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,(R Z5617 u107 107),Z1012,Z1012⟩,⟨Z1965,Z6878,Z1965,Z1965⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4921 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,(R Z5799 u107 107),Z1177,Z1177⟩,⟨Z2151,Z7258,Z2151,Z2151⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5183,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u28 Z1403 28),Z6098,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2404 63),Z7639,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3606⟩,⟨⟨(R u80 Z808 80),(R (R Z5377 u26 26) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6674,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2652,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4343,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5708 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5023 u107 107) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1213,Z5828,Z1213,Z1213⟩,⟨Z2207,Z7365,Z2207,Z2207⟩,Z3372⟩,⟨⟨(R u93 Z635 93),(R Z5216 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6286 u52 52),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7730 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3671⟩,⟨⟨Z877,(R (R Z5395 u26 26) u90 90),Z877,Z877⟩,⟨(R u36 Z1823 36),Z6753,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2716 u100 100) u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4190 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z950,(R Z5458 u114 114),Z950,Z950⟩,⟨Z1905,Z6815,Z1905,Z1905⟩,(R u126 Z2800 126)⟩,⟨⟨Z267,(R Z4531 u114 114),Z267,Z267⟩,⟨Z1118,Z5743,Z1118,Z1118⟩,⟨(R u36 Z2047 36),Z7019,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),(R (R Z5086 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5869,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,(R Z7550 u52 52),Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),Z6474,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2512 57),Z7808,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z981 28),Z5491,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6860,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2855⟩,⟨⟨Z298,(R Z4650 u114 114),Z298,Z298⟩,⟨(R u7 Z1148 7),Z5781,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u100 100),Z7207,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3118 u128 128)⟩,⟨⟨(R Z491 u90 90),(R Z5157 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,Z6026,Z1379,Z1379⟩,⟨(R u126 Z2380 126),(R Z7610 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u36 Z1715 36),Z6610,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2634 u52 52),(R Z7838 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4299 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1020 u92 92),Z5625,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4942 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,(R (R Z5804 u107 107) u114 114),Z1195,Z1195⟩,⟨(R (R Z2162 u46 46) u58 58),Z7265,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3320⟩,⟨⟨(R u76 Z581 76),(R (R Z5193 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6154,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u63 Z2411 63),Z7705,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6690,Z1765,Z1765⟩,Z2659,Z3835⟩⟩,⟨⟨⟨Z141,Z4358,Z141,Z141⟩,⟨Z1076,Z5715,Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6924,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5042 u114 114),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1220,(R Z5838 u114 114),Z1220,Z1220⟩,⟨Z2243,Z7383,Z2243,Z2243⟩,Z3382⟩,⟨⟨Z652,(R Z5259 u107 107),Z652,Z652⟩,⟨(R u63 Z1562 63),Z6374,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7772,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R (R Z5400 u26 26) u90 90),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u36 Z1831 36),Z6760,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2731,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4254 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5464 u107 107),Z964,Z964⟩,⟨Z1919,Z6834,Z1919,Z1919⟩,(R u126 Z2813 126)⟩,⟨⟨Z286,Z4562,Z286,Z286⟩,⟨(R Z1126 u94 94),(R Z5753 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2058,(R Z7029 u52 52),Z2058,Z2058⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),Z5097,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5974,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7564 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3449⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5325 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),Z6502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z7813 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4283 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z5504,Z997,Z997⟩,⟨Z1954,Z6866,Z1954,Z1954⟩,Z2864⟩,⟨⟨(R u7 Z306 7),Z4663,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R Z5790 u107 107) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z515 u12 12),Z5165,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,Z6050,Z1386,Z1386⟩,⟨(R u126 Z2388 126),(R Z7616 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5368 u26 26) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1726 36),Z6626,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2642,(R Z7844 u52 52),Z2642,Z2642⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4306 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),Z5630,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,Z2911⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R Z5814 u107 107),Z1203,Z1203⟩,⟨Z2183,Z7274,Z2183,Z2183⟩,Z3325⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u93 Z1487 93),Z6206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2418 63),Z7714,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3656⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6710 u52 52),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2665,Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4430,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u30 Z1081 30),(R Z5722 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2018 71),Z6951,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z366 71),(R Z5064 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5844,Z1224,Z1224⟩,⟨Z2248,Z7493,Z2248,Z2248⟩,Z3388⟩,⟨⟨(R u30 Z669 30),(R Z5277 u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1581 93),Z6398,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7781,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6774,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4262 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5473 u107 107),Z969,Z969⟩,⟨Z1923,Z6848,Z1923,Z1923⟩,(R u63 Z2827 63)⟩,⟨⟨Z290,(R Z4594 u107 107),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5759 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z7145,Z2071,Z2071⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z462 u12 12),Z5138,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z5994,Z1341,Z1341⟩,⟨Z2332,(R Z7586 u52 52),Z2332,Z2332⟩,Z3495⟩,⟨⟨(R u71 Z745 71),(R (R Z5344 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z6526 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7824,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4288 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,Z5606,Z1003,Z1003⟩,⟨Z1959,Z6871,Z1959,Z1959⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z4683 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5794 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z7241,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z520 76),(R Z5178 u114 114),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1391 u92 92),Z6082,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2394 126),(R Z7628 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1743,(R Z6646 u52 52),Z1743,Z1743⟩,⟨Z2646,(R Z7848 u52 52),Z2646,Z2646⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4330,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R Z5638 u114 114),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6894,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2923⟩,⟨⟨Z334,(R (R Z4950 u26 26) u90 90),Z334,Z334⟩,⟨Z1207,Z5820,Z1207,Z1207⟩,⟨Z2188,(R Z7288 u52 52),Z2188,Z2188⟩,Z3352⟩,⟨⟨(R Z625 u29 29),(R (R Z5203 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6226 u52 52),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7725 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3665⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z6727,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2710,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4443,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5729,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z6969 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5078 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1228,(R Z5853 u114 114),Z1228,Z1228⟩,⟨(R u36 Z2256 36),Z7518,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3417⟩,⟨⟨Z683,(R Z5298 u114 114),Z683,Z683⟩,⟨(R u93 Z1590 93),Z6422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2487 80),(R Z7792 u52 52),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3718⟩,⟨⟨Z940,(R (R Z5410 u26 26) u90 90),Z940,Z940⟩,⟨Z1879,Z6803,Z1879,Z1879⟩,Z2758,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4172,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z945,Z5438,Z945,Z945⟩,⟨Z1900,Z6811,Z1900,Z1900⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4459,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5739 u114 114),Z1108,Z1108⟩,⟨(R u36 Z2042 36),Z7012,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z404 1),(R (R Z5083 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1233,(R Z5860 u114 114),Z1233,Z1233⟩,⟨(R u76 Z2287 76),(R Z7544 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1608 30),Z6446,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2501 u128 128),(R Z7801 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4273 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),Z5486,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z6856,Z1937,Z1937⟩,Z2848⟩,⟨⟨Z295,Z4623,Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5777 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z7167,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3071⟩,⟨⟨(R u76 Z479 76),(R Z5151 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1351 28),Z6014,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2346 u125 125),Z7605,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5349 u26 26) u90 90),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1704 65),Z6598,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7830 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4294 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1015,(R Z5618 u107 107),Z1015,Z1015⟩,⟨Z1968,(R Z6879 u52 52),Z1968,Z1968⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4937 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5800 u107 107),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z7261,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z574 76),Z5184,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1412 28),Z6138,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2406,Z7669,Z2406,Z2406⟩,Z3611⟩,⟨⟨Z811,(R (R Z5378 u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1762 u100 100) u114 114),Z6678,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2655,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4346 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),Z5710,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1996 7),(R Z6899 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z5027 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1215,Z5832,Z1215,Z1215⟩,⟨Z2210,Z7373,Z2210,Z2210⟩,Z3373⟩,⟨⟨(R u93 Z641 93),Z5218,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6350,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7731,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3672⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5397 u26 26) u90 90) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1825 36),Z6756,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2717 u100 100),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4191 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z5459,Z952,Z952⟩,⟨Z1908,(R Z6816 u52 52),Z1908,Z1908⟩,(R u126 Z2806 126)⟩,⟨⟨Z268,Z4539,Z268,Z268⟩,⟨Z1121,Z5744,Z1121,Z1121⟩,⟨(R u36 Z2048 36),Z7022,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),Z5089,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z5954,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7553,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),(R (R Z5322 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6478,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z7809,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z5494 u114 114),Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6861 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2857⟩,⟨⟨(R u7 Z303 7),(R Z4651 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z5783,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z7213 u52 52),Z2083,Z2083⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z493,(R Z5158 u107 107),Z493,Z493⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨(R u126 Z2382 126),Z7613,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩,⟨⟨(R u80 Z794 80),(R (R Z5365 u26 26) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1720,Z6614,Z1720,Z1720⟩,⟨(R Z2635 u52 52),(R Z7840 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4302 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1021 u92 92),(R Z5626 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,Z2905⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R (R Z5805 u107 107) u114 114),Z1197,Z1197⟩,⟨Z2173,Z7267,Z2173,Z2173⟩,Z3322⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5195 u26 26) u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z6182,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨(R u63 Z2413 63),Z7707,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1767 36),(R Z6694 u52 52),(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2660,Z3837⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4359,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1077,(R Z5717 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6925,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z363 71),Z5049,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1221,(R Z5839 u114 114),Z1221,Z1221⟩,⟨(R u36 Z2244 36),Z7389,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3384⟩,⟨⟨Z657,(R Z5262 u114 114),Z657,Z657⟩,⟨(R u63 Z1563 63),Z6382,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7777,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3696⟩,⟨⟨(R Z913 u114 114),(R (R Z5401 u26 26) u90 90),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1833 36),Z6761,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2735,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4255 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R Z5467 u114 114),Z966,Z966⟩,⟨Z1920,Z6836,Z1920,Z1920⟩,(R u126 Z2818 126)⟩,⟨⟨Z287,Z4570,Z287,Z287⟩,⟨(R Z1127 u94 94),(R Z5754 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2059,(R Z7032 u52 52),Z2059,Z2059⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z436,Z5098,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5978,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z7566 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3488⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5341 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),Z6506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4284 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,Z5506,Z999,Z999⟩,⟨Z1955,(R Z6867 u52 52),Z1955,Z1955⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z314 7),Z4667,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5791 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z7223,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z517 u12 12),(R Z5172 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1388 u92 92),Z6066,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2390 126),Z7624,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3547⟩,⟨⟨(R u80 Z798 80),(R (R Z5369 u26 26) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1728 36),Z6634,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2643,Z7845,Z2643,Z2643⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4307 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5632 u114 114),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6890,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2914⟩,⟨⟨(R u71 Z331 71),(R (R Z4947 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1204,(R Z5817 u114 114),Z1204,Z1204⟩,⟨Z2185,Z7275,Z2185,Z2185⟩,Z3326⟩,⟨⟨Z599,(R (R Z5200 u26 26) u90 90),Z599,Z599⟩,⟨(R u93 Z1490 93),Z6214,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 Z2420 63),Z7715,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3658⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),Z6713,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2697,Z3858⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4431,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1082,(R Z5723 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6955,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5073 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1225,Z5845,Z1225,Z1225⟩,⟨(R u36 Z2250 36),Z7497,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3390⟩,⟨⟨(R u80 Z679 80),(R (R Z5279 u107 107) u114 114),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u93 Z1582 93),Z6406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2482,Z7787,Z2482,Z2482⟩,Z3712⟩,⟨⟨Z917,(R (R (R Z5406 u26 26) u90 90) u114 114),Z917,Z917⟩,⟨(R (R u36 Z1843 36) u52 52),Z6775,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4263 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5474 u107 107),Z970,Z970⟩,⟨Z1924,Z6849,Z1924,Z1924⟩,(R u63 Z2830 63)⟩,⟨⟨Z291,(R Z4595 u107 107),Z291,Z291⟩,⟨(R u7 Z1135 7),(R Z5768 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z7148,Z2072,Z2072⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5139 u107 107),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u28 Z1344 28),Z5998,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2336,Z7598,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u71 Z746 71),(R (R Z5345 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,(R Z7825 u52 52),Z2570,Z2570⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4289 u26 26) u90 90) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R Z5611 u114 114),Z1006,Z1006⟩,⟨Z1961,Z6874,Z1961,Z1961⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z318 71),Z4698,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5796 u107 107) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7245,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z522 76),(R Z5179 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1392 u92 92),Z6086,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2396,Z7629,Z2396,Z2396⟩,Z3582⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5374 u26 26) u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1756,Z6650,Z1756,Z1756⟩,⟨Z2647,(R Z7849 u52 52),Z2647,Z2647⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4331,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5640 u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z335 7),Z4962,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1209,Z5821,Z1209,Z1209⟩,⟨Z2194,(R Z7292 u52 52),Z2194,Z2194⟩,Z3353⟩,⟨⟨(R u93 Z628 93),(R (R Z5204 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6262,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z7727,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3666⟩,⟨⟨(R u65 Z856 65),(R (R Z5392 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1819 36),Z6740,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2713 u100 100) u114 114),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4446 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1093 30),Z5730,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2024,Z6976,Z2024,Z2024⟩,(R u121 Z2961 121)⟩,⟨⟨Z387,(R (R (R Z5079 u26 26) u90 90) u107 107),Z387,Z387⟩,⟨Z1229,(R Z5854 u114 114),Z1229,Z1229⟩,⟨(R u36 Z2259 36),Z7519,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3422⟩,⟨⟨Z687,Z5310,Z687,Z687⟩,⟨(R u93 Z1591 93),Z6430,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2489 80),Z7793,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3719⟩,⟨⟨Z941,(R (R Z5412 u26 26) u90 90),Z941,Z941⟩,⟨Z1893,(R Z6804 u52 52),Z1893,Z1893⟩,Z2761,(R Z4154 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33492 ok33492)
