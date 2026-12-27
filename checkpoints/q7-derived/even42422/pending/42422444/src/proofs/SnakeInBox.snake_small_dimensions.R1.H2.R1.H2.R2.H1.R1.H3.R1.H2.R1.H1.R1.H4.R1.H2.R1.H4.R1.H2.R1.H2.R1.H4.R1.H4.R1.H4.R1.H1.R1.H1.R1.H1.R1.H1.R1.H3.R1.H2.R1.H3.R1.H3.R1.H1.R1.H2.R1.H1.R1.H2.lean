import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s13905 : Store4 := (node (node (node (node (node (lf 1204357) (lf 13624713411) (lf 3547567) (lf 108861986177050)) (node (lf 101165137297544) (lf 188024407965784) (lf 8486529180390187106332) (lf 101165137297544)) (node (lf 3959791659) (lf 15503777959) (lf 8412616119798322495546) (lf 3959791659)) (node (lf 9076626847213796245654) (lf 8523800631) (lf 16845979680) (lf 9076626847213796245654))) (node (node (lf 13221798021) (lf 125908377182341) (lf 3391845) (lf 13557498022)) (node (lf 15944730714125) (lf 15101272265) (lf 109963377180726) (lf 15944730714125)) (node (lf 97318390292645) (lf 199018987405354) (lf 8412670170690432434248) (lf 97318390292645)) (node (lf 9224227824150620029098) (lf 16711884985) (lf 76974941011980) (lf 9224227824150620029098))) (node (node (lf 1695903) (lf 13490495625) (lf 3424627) (lf 1071975471858434136)) (node (lf 12819095703) (lf 140202833862863) (lf 136352327729216) (lf 12819095703)) (node (lf 12819226791) (lf 974965) (lf 9372062998708729348180) (lf 12819226791)) (node (lf 69823216705591) (lf 1720444884563640382) (lf 828743704692031500) (lf 69823216705591))) (node (node (lf 14295408787) (lf 14295916739) (lf 3539325) (lf 14295408787)) (node (lf 8338730055520019054755) (lf 15369789635) (lf 139653010145376) (lf 8338730055520019054755)) (node (lf 12282388643) (lf 1859763) (lf 16845832328) (lf 12282388643)) (node (lf 9371810785588751548574) (lf 3195149) (lf 7969759128750899150860) (lf 9371810785588751548574)))) (node (node (node (lf 1597587) (lf 14161600707) (lf 3391829) (lf 999917870841004064)) (node (lf 1269787) (lf 8120901717) (lf 105564659515436) (lf 1269787)) (node (lf 95669055742114) (lf 16711999717) (lf 9150539925943575281722) (lf 95669055742114)) (node (lf 136902151184567) (lf 17114800375) (lf 16443179174) (lf 136902151184567))) (node (node (lf 147337511141389) (lf 8412670170696942895236) (lf 3539301) (lf 999917875672891480)) (node (lf 121506572230805) (lf 23220437018) (lf 139650191573046) (lf 121506572230805)) (node (lf 103915460010125) (lf 1957999) (lf 8412724213885960978504) (lf 103915460010125)) (node (lf 9224227823600260169882) (lf 3113076) (lf 13288784008) (lf 9224227823600260169882))) (node (node (lf 11879456909) (lf 1663170) (lf 3375481) (lf 11879456909)) (node (lf 53330676293661) (lf 139653010940062) (lf 125357748158536) (lf 53330676293661)) (node (lf 4362477613) (lf 2023669) (lf 9371981942711529554020) (lf 4362477613)) (node (lf 106115691372703) (lf 140204310257855) (lf 828747003226963980) (lf 106115691372703))) (node (node (lf 14295408773) (lf 1531287650886656020) (lf 3441023) (lf 14295408773)) (node (lf 125905692565637) (lf 1603345245797105732) (lf 136354877866086) (lf 125905692565637)) (node (lf 837769598262853778) (lf 958565) (lf 16845979784) (lf 837769598262853778)) (node (lf 1581121) (lf 3293473) (lf 8191327223218675843084) (lf 1581121)))) (node (node (node (lf 10000343173) (lf 8338874188302428700867) (lf 3359063) (lf 7969759141945038684196)) (node (lf 102814874558611) (lf 53332287332425) (lf 125355869110316) (lf 102814874558611)) (node (lf 1417261) (lf 2040037) (lf 8265042170506912530496) (lf 1417261)) (node (lf 1531963) (lf 17114783927) (lf 16845947064) (lf 1531963))) (node (node (lf 85771571798148) (lf 113263121064130) (lf 3539303) (lf 999903583229689918)) (node (lf 846763051944411276) (lf 15101304989) (lf 123157785346106) (lf 846763051944411276)) (node (lf 8707709974640019669132) (lf 17114718415) (lf 8486529204579442917448) (lf 8707709974640019669132)) (node (lf 12953559213) (lf 2007277) (lf 972870987127914538) (lf 12953559213))) (node (node (lf 12013707411) (lf 13893198023) (lf 3506553) (lf 12013707411)) (node (lf 11476967587) (lf 6510338081) (lf 123159530176596) (lf 11476967587)) (node (lf 106114751766673) (lf 2056439) (lf 16845439008) (lf 106114751766673)) (node (lf 105015911309471) (lf 1148555360443547838) (lf 101164465258508) (lf 105015911309471))) (node (node (lf 100066162565266) (lf 117112149942421) (lf 9150359765465805717532) (lf 100066162565266)) (node (lf 125355869642884) (lf 15369789637) (lf 9150485880549023481910) (lf 125355869642884)) (node (lf 105015777091735) (lf 2007253) (lf 1103472078591655956) (lf 105015777091735)) (node (lf 175926222913568) (lf 3309873) (lf 7969687075554907602964) (lf 175926222913568)))) (node (node (node (lf 11074117765) (lf 55531042054213) (lf 3473755) (lf 891820489365291044)) (node (lf 102265185853586) (lf 123709622493385) (lf 8412616112101741101100) (lf 102265185853586)) (node (lf 26941055082509) (lf 136354878750920) (lf 9150539929242110165056) (lf 26941055082509)) (node (lf 1414164371814629402) (lf 206716307161204) (lf 134704671539288) (lf 1414164371814629402))) (node (node (lf 1302673) (lf 126457663250626) (lf 3457387) (lf 122059079745630)) (node (lf 990895282651824268) (lf 794719) (lf 116561118134336) (lf 990895282651824268)) (node (lf 12819243183) (lf 1958125) (lf 9150593983432754987092) (lf 12819243183)) (node (lf 1564735) (lf 1941693) (lf 13557612680) (lf 1564735))) (node (node (lf 14161240211) (lf 16040714439) (lf 3416479) (lf 14161240211)) (node (lf 12013854883) (lf 15101296856) (lf 139652204838996) (lf 12013854883)) (node (lf 864788446912544912) (lf 2056419) (lf 16845684872) (lf 864788446912544912)) (node (lf 140200551833775) (lf 3449251) (lf 7231862344203410636812) (lf 140200551833775))) (node (node (lf 12416360585) (lf 9003002018649834406036) (lf 9150422815860589019164) (lf 12416360585)) (node (lf 126456052433063) (lf 1612353545167495266) (lf 9371981917422762115126) (lf 126456052433063)) (node (lf 105015642841239) (lf 991351) (lf 16845979798) (lf 105015642841239)) (node (lf 106115624304816) (lf 3391803) (lf 972858889278324756) (lf 106115624304816))))) (node (node (node (node (lf 1335429) (lf 14161584323) (lf 3457357) (lf 972862187813208090)) (node (lf 118757323341960) (lf 1777753) (lf 9371972895929856196636) (lf 118757323341960)) (node (lf 102816082665643) (lf 131407143297191) (lf 9150485882748046737466) (lf 102816082665643)) (node (lf 9076653869361651826838) (lf 974951) (lf 134702523777060) (lf 9076653869361651826838))) (node (node (lf 109960827576452) (lf 1026937276696404162) (lf 3424613) (lf 118759605190744)) (node (lf 18143888187405) (lf 16711950553) (lf 116560447045686) (lf 18143888187405)) (node (lf 97318390292621) (lf 1941733) (lf 8486457146985404858440) (lf 97318390292621)) (node (lf 9224227824150620029082) (lf 1121531563521802424) (lf 108861047504908) (lf 9224227824150620029082))) (node (node (lf 1695919) (lf 14564270217) (lf 3473779) (lf 1695919)) (node (lf 14966579351) (lf 140202833862815) (lf 139650862661696) (lf 14966579351)) (node (lf 16040452263) (lf 958515) (lf 8486529217773582450784) (lf 16040452263)) (node (lf 106115691405495) (lf 1720444884563509310) (lf 891794099475218444) (lf 106115691405495))) (node (node (lf 117108525670547) (lf 14295916691) (lf 3359103) (lf 117108525670547)) (node (lf 1351717) (lf 15369789603) (lf 126459138850916) (lf 1351717)) (node (lf 12282388627) (lf 1728691) (lf 138001863737412) (lf 12282388627)) (node (lf 9371810785588751483038) (lf 3227925) (lf 7969786150348663422988) (lf 9371810785588751483038)))) (node (node (node (lf 1597603) (lf 15235342531) (lf 3424597) (lf 765703207124287524)) (node (lf 3959660571) (lf 6510288969) (lf 109962706092076) (lf 3959660571)) (node (lf 102266259734699) (lf 2040039) (lf 9150593969139103825978) (lf 102266259734699)) (node (lf 16711622839) (lf 16712130791) (lf 16845979814) (lf 16711622839))) (node (node (lf 95117487743109) (lf 1026937276495052932) (lf 3359079) (lf 7969786166841337839658)) (node (lf 121506572230797) (lf 23220437018) (lf 105565599039546) (lf 121506572230797)) (node (lf 130303739076749) (lf 8523735143) (lf 8486511190180933402696) (lf 130303739076749)) (node (lf 12953559227) (lf 2056429) (lf 84671522406426) (lf 12953559227))) (node (node (lf 11879456905) (lf 13826089154) (lf 3408249) (lf 11879456905)) (node (lf 158336117121052) (lf 1144037465621381278) (lf 126457259802696) (lf 158336117121052)) (node (lf 167130062790700) (lf 2007267) (lf 9372063007504822370404) (lf 167130062790700)) (node (lf 140200686117047) (lf 140203773386943) (lf 7231817308207136849932) (lf 140200686117047))) (node (node (lf 954848892909928580) (lf 1531287650685190164) (lf 3506559) (lf 954848892909928580)) (node (lf 94569074278532) (lf 1603345245797105700) (lf 139653412798566) (lf 94569074278532)) (node (lf 1396180759832092722) (lf 958549) (lf 134704671031384) (lf 1396180759832092722)) (node (lf 35738356162593) (lf 3522857) (lf 828747003763834900) (lf 35738356162593)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 3359067) (lf 7231916400593078714404)) (node (lf 86871888846994) (lf 66526963769429) (lf 136350985551916) (lf 86871888846994)) (node (lf 26941055131685) (lf 1876169) (lf 8412616123096857378880) (lf 26941055131685)) (node (lf 34638576050203) (lf 16577781943) (lf 134704671424600) (lf 34638576050203))) (node (node (lf 94567664820356) (lf 1035941177416278210) (lf 3359083) (lf 111063829250116)) (node (lf 990878240020267148) (lf 14832803997) (lf 125356808634426) (lf 990878240020267148)) (node (lf 8707709976289488437388) (lf 17114718383) (lf 9150611991234194735176) (lf 8707709976289488437388)) (node (lf 12953559197) (lf 2007261) (lf 13289062536) (lf 12953559197))) (node (node (lf 10403111059) (lf 14966972619) (lf 3219847) (lf 10403111059)) (node (lf 12013838499) (lf 123709958095064) (lf 125358553464916) (lf 12013838499)) (node (lf 12953460909) (lf 2023651) (lf 134701181370404) (lf 12953460909)) (node (lf 140200551866551) (lf 1148555359906676926) (lf 882782497342226444) (lf 140200551866551))) (node (node (lf 12416376969) (lf 121510599237829) (lf 109961632350236) (lf 12416376969)) (node (lf 100067236438178) (lf 15369789605) (lf 8486457137089800208438) (lf 100067236438178)) (node (lf 135802505339063) (lf 2023543) (lf 1103478675661520916) (lf 135802505339063)) (node (lf 106115691421881) (lf 3408183) (lf 101165002129428) (lf 106115691421881)))) (node (node (node (lf 13221601413) (lf 6778691653) (lf 3490139) (lf 972886382169751588)) (node (lf 1286173) (lf 15101272277) (lf 9150485875051465343020) (lf 1286173)) (node (lf 1351106279510458404) (lf 24294309986) (lf 8412724209487914467392) (lf 1351106279510458404)) (node (lf 105015911276715) (lf 1693419988264583256) (lf 138003609108574) (lf 105015911276715))) (node (node (lf 1433745) (lf 1646665) (lf 3482023) (lf 8191327250706466537534)) (node (lf 10671579287) (lf 8523620447) (lf 123158187999296) (lf 10671579287)) (node (lf 11745452199) (lf 16040960177) (lf 9371954912317672259668) (lf 11745452199)) (node (lf 35738356244535) (lf 1810621) (lf 118760544469080) (lf 35738356244535))) (node (node (lf 1220629) (lf 16040845519) (lf 3441021) (lf 1220629)) (node (lf 15235080355) (lf 6913040483) (lf 125359358771296) (lf 15235080355)) (node (lf 1466419) (lf 2056403) (lf 138000118906922) (lf 1466419)) (node (lf 140200551833759) (lf 3514795) (lf 909817294077853708) (lf 140200551833759))) (node (node (lf 14563844233) (lf 9002984002601856041108) (lf 9150449837458353291292) (lf 14563844233)) (node (lf 1035927981531652258) (lf 196820501061730) (lf 9372062982216054931510) (lf 1035927981531652258)) (node (lf 7010591510958326464662) (lf 8121147447) (lf 134704671146072) (lf 7010591510958326464662)) (node (lf 106115624272048) (lf 3375425) (lf 111063828971588) (lf 106115624272048))))) (node (node (node (node (lf 1597573) (lf 15235326147) (lf 3490125) (lf 882795691481792544)) (node (lf 118759605059720) (lf 6510288981) (lf 9372062967922403770396) (lf 118759605059720)) (node (lf 102815948431523) (lf 9076870067985174806694) (lf 8412670162993851039802) (lf 102815948431523)) (node (lf 9076653868811560468630) (lf 7986798647) (lf 1103489671851704356) (lf 9076653868811560468630))) (node (node (lf 1155085) (lf 954873085387358340) (lf 3457381) (lf 108864805847108)) (node (lf 86322065875085) (lf 1117015867454554312) (lf 123157516910646) (lf 86322065875085)) (node (lf 95119232770189) (lf 1941677) (lf 9150539933640156676168) (lf 95119232770189)) (node (lf 9224227824150619963546) (lf 2089211) (lf 693635715602530324) (lf 9224227824150619963546))) (node (node (lf 113261375897744) (lf 972888033719779464) (lf 3506547) (lf 113261375897744)) (node (lf 14966841503) (lf 139653010940110) (lf 116561655005256) (lf 14966841503)) (node (lf 16040583343) (lf 974899) (lf 9150621011627589025888) (lf 16040583343)) (node (lf 106115691405471) (lf 140204310388959) (lf 7969660049559096819724) (lf 106115691405471))) (node (node (lf 10537312389) (lf 116562394103954) (lf 3383707) (lf 10537312389)) (node (lf 6778363941) (lf 15504007363) (lf 136354743648356) (lf 6778363941)) (node (lf 12550824099) (lf 9224480056518695862450) (lf 16443293832) (lf 12550824099)) (node (lf 9371810785588483047582) (lf 3244315) (lf 111063023583244) (lf 9371810785588483047582)))) (node (node (node (lf 106663500726404) (lf 14161633475) (lf 3473749) (lf 828755800930730020)) (node (lf 155035032059931) (lf 8120967257) (lf 116559775957036) (lf 155035032059931)) (node (lf 102266125508770) (lf 1892553) (lf 9371954898024021098554) (lf 102266125508770)) (node (lf 16711688377) (lf 16712130743) (lf 138002266669098) (lf 16711688377))) (node (node (lf 95118293082253) (lf 1026937276696404100) (lf 3408231) (lf 972886382975057968)) (node (lf 103914386137229) (lf 2834458) (lf 109963645616186) (lf 103914386137229)) (node (lf 8707709976289488486564) (lf 17114718439) (lf 9150593976835685220424) (lf 8707709976289488486564)) (node (lf 12685107373) (lf 2056413) (lf 13288915080) (lf 12685107373))) (node (node (lf 96766755176584) (lf 565261) (lf 3424633) (lf 96766755176584)) (node (lf 1297089473536073756) (lf 139652943691934) (lf 136352864600136) (lf 1297089473536073756)) (node (lf 11879702701) (lf 2007251) (lf 9372063008604333998182) (lf 11879702701)) (node (lf 140200686117039) (lf 1148555360443678942) (lf 891797398010150924) (lf 140200686117039))) (node (node (lf 12282159251) (lf 119311307530437) (lf 3539327) (lf 12282159251)) (node (lf 125355869642914) (lf 13134604253569890156580) (lf 139654620758136) (lf 125355869642914)) (node (lf 105015777091763) (lf 2040053) (lf 138003205914712) (lf 105015777091763)) (node (lf 175926223028272) (lf 3457325) (lf 7231817312605183361044) (lf 175926223028272)))) (node (node (node (lf 13221568645) (lf 5704851525) (lf 3391835) (lf 7969786163542802956324)) (node (lf 102265185861787) (lf 66526426865737) (lf 139649520484396) (lf 102265185861787)) (node (lf 26941055131661) (lf 16711983305) (lf 9150485886046581620800) (lf 26941055131661)) (node (lf 32439015923739) (lf 2039929) (lf 138002266832958) (lf 32439015923739))) (node (node (lf 94568470151309) (lf 126457260597442) (lf 3391851) (lf 13557612728)) (node (lf 990895282651873428) (lf 123160135106716) (lf 136351925076026) (lf 990895282651873428)) (node (lf 11879702699) (lf 140203773452495) (lf 9150620998433449492552) (lf 11879702699)) (node (lf 12684992669) (lf 2007229) (lf 118759604944984) (lf 12684992669))) (node (node (lf 12013723795) (lf 16040714443) (lf 3375485) (lf 12013723795)) (node (lf 15235063971) (lf 15101313244) (lf 126458065109076) (lf 15235063971)) (node (lf 11879686289) (lf 2023635) (lf 137999716253732) (lf 11879686289)) (node (lf 140200551866543) (lf 9408965512754617893054) (lf 108861046652940) (lf 140200551866543))) (node (node (lf 14563860617) (lf 121510330671253) (lf 125354795368476) (lf 14563860617)) (node (lf 126455515504802) (lf 15369543845) (lf 9150593966940080570422) (lf 126455515504802)) (node (lf 101717107859607) (lf 8523817079) (lf 16443031702) (lf 101717107859607)) (node (lf 106115691389105) (lf 3522871) (lf 882786895388737556) (lf 106115691389105)))) (node (node (node (lf 11074183301) (lf 125908377182403) (lf 3514795) (lf 101166882275376)) (node (lf 18143888236565) (lf 14564368585) (lf 9150539918246993887276) (lf 18143888236565)) (node (lf 1351104630041640972) (lf 199018987405354) (lf 9150593972437638709312) (lf 1351104630041640972)) (node (lf 105015911276699) (lf 206716307144792) (lf 666609719791747084) (lf 105015911276699))) (node (node (lf 1695889) (lf 5973286981) (lf 3359091) (lf 8191327254005001420868)) (node (lf 12819095707) (lf 8523620447) (lf 125357211287616) (lf 12819095707)) (node (lf 12819226795) (lf 1958065) (lf 9150611997831264501844) (lf 12819226795)) (node (lf 69823350956091) (lf 1126034063100707004) (lf 122059079352414) (lf 69823350956091))) (node (node (lf 18522275861) (lf 1071978770998051014) (lf 3473789) (lf 18522275861)) (node (lf 12013887651) (lf 827491) (lf 126458870415456) (lf 12013887651)) (node (lf 3959873587) (lf 2056371) (lf 138000521560112) (lf 3959873587)) (node (lf 7084410014100092207262) (lf 3547567) (lf 7969732107153134878732) (lf 7084410014100092207262))) (node (node (lf 14564139157) (lf 9003002017000365523092) (lf 9150539909450900865052) (lf 14564139157)) (node (lf 19864616996) (lf 16040911047) (lf 7379562422871689527354) (lf 19864616996)) (node (lf 9076653869361651925158) (lf 8523800679) (lf 138002266538010) (lf 9076653869361651925158)) (node (lf 106115490054320) (lf 3408193) (lf 101165404782618) (lf 106115490054320))))) (node (node (node (node (lf 1335443) (lf 13624729795) (lf 3375445) (lf 107763280150560)) (node (lf 118759605043336) (lf 5973385289) (lf 100067101294636) (lf 118759605043336)) (node (lf 837765199746654370) (lf 1892581) (lf 8486457139288823463994) (lf 837765199746654370)) (node (lf 12953526455) (lf 974903) (lf 1103500666968145956) (lf 12953526455))) (node (node (lf 3020136461) (lf 1026930679425286276) (lf 3506533) (lf 118760544714840)) (node (lf 103914386186389) (lf 2834526) (lf 136351656640566) (lf 103914386186389)) (node (lf 97318390243469) (lf 15906676909) (lf 9371900862525073948744) (lf 97318390243469)) (node (lf 9224218816401005428890) (lf 2056379) (lf 81372987523092) (lf 9224218816401005428890))) (node (node (lf 9731940489) (lf 1687755) (lf 3252619) (lf 9731940489)) (node (lf 999903581552459926) (lf 123160269275294) (lf 123158724870216) (lf 999903581552459926)) (node (lf 1450033) (lf 1666396741098553394) (lf 9372063005305799114848) (lf 1450033)) (node (lf 140200686117051) (lf 140204310388927) (lf 111060741881868) (lf 140200686117051))) (node (node (lf 14295474325) (lf 1531287650886656068) (lf 3408255) (lf 14295474325)) (node (lf 125905692565667) (lf 1035953273856082082) (lf 139653278580836) (lf 125905692565667)) (node (lf 12550824083) (lf 991349) (lf 16845947016) (lf 12550824083)) (node (lf 9371806279240076607646) (lf 3211553) (lf 972886380559138828) (lf 9371806279240076607646)))) (node (node (node (lf 9463472261) (lf 15235375299) (lf 3490133) (lf 7231889378995314442276)) (node (lf 102815008792731) (lf 8120901705) (lf 123156845821996) (lf 102815008792731)) (node (lf 102266259726498) (lf 16711999689) (lf 7822320312737077985344) (lf 102266259726498)) (node (lf 136352328261814) (lf 17114783975) (lf 16443293880) (lf 136352328261814))) (node (node (lf 95118293049477) (lf 113812943986883) (lf 3457383) (lf 8191327243009885143088)) (node (lf 121506572181645) (lf 15101305045) (lf 116560715481146) (lf 121506572181645)) (node (lf 8707709976289488486540) (lf 16040911055) (lf 9371954905720602493000) (lf 8707709976289488486540)) (node (lf 12685107357) (lf 2056381) (lf 118758396985432) (lf 12685107357))) (node (node (lf 10403094675) (lf 22280699916) (lf 3449251) (lf 10403094675)) (node (lf 11208532131) (lf 1843297) (lf 139651399532616) (lf 11208532131)) (node (lf 12953460911) (lf 2007219) (lf 16442900616) (lf 12953460911)) (node (lf 140200686117023) (lf 1148555360443678910) (lf 7969687071156861091852) (lf 140200686117023))) (node (node (lf 12282224791) (lf 121510330785989) (lf 94568469331996) (lf 12282224791)) (node (lf 125355399856260) (lf 1603345245796859940) (lf 8412616117599299239990) (lf 125355399856260)) (node (lf 105015777091751) (lf 2007269) (lf 1103472078054785036) (lf 105015777091751)) (node (lf 175926223028256) (lf 3522861) (lf 891797398547021844) (lf 175926223028256)))) (node (node (node (lf 10000375941) (lf 6778593349) (lf 3440987) (lf 108864000524324)) (node (lf 102265051635858) (lf 66526963769417) (lf 7379535393577343860780) (lf 102265051635858)) (node (lf 24741897609229) (lf 2040009) (lf 8265096213702441074752) (lf 24741897609229)) (node (lf 1414164371814629418) (lf 1693419988264583256) (lf 16845979846) (lf 1414164371814629418))) (node (node (lf 94568470126724) (lf 126457663258823) (lf 3441003) (lf 118760544862296)) (node (lf 990895282651873420) (lf 1826911) (lf 109964048269376) (lf 990895282651873420)) (node (lf 11879702695) (lf 1144045712428351662) (lf 9372062992111659581512) (lf 11879702695)) (node (lf 864795044787617948) (lf 1941725) (lf 108864805601348) (lf 864795044787617948))) (node (node (lf 12013756563) (lf 14966972615) (lf 3391869) (lf 12013756563)) (node (lf 11476983971) (lf 15101313240) (lf 136353669906516) (lf 11476983971)) (node (lf 12953460881) (lf 2023603) (lf 16443031688) (lf 12953460881)) (node (lf 140200551866527) (lf 3318163) (lf 972854491231813644) (lf 140200551866527))) (node (node (lf 14564139159) (lf 9003002018649834406084) (lf 136349911810076) (lf 14564139159)) (node (lf 126456052375714) (lf 9003074083391570215076) (lf 9150620988537844842550) (lf 126456052375714)) (node (lf 135802102669463) (lf 8121147495) (lf 16443179158) (lf 135802102669463)) (node (lf 106115624304824) (lf 3359035) (lf 108861583523860) (lf 106115624304824)))) (node (node (node (lf 13221666949) (lf 125908377215173) (lf 3375461) (lf 13289062566)) (node (lf 18143888236557) (lf 16711885013) (lf 9372062976718496792620) (lf 18143888236557)) (node (lf 1351106279510409228) (lf 24294211626) (lf 8265096218100487585864) (lf 1351106279510409228)) (node (lf 105015911211163) (lf 16712130745) (lf 693631317556019212) (lf 105015911211163))) (node (node (lf 1433759) (lf 13490512009) (lf 3391859) (lf 8781650085962545086532)) (node (lf 14966579355) (lf 1040479) (lf 126456722931776) (lf 14966579355)) (node (lf 16040452267) (lf 15973843120) (lf 9150621005030519259220) (lf 16040452267)) (node (lf 69823350956087) (lf 1720444884563640414) (lf 675621317361434636) (lf 69823350956087))) (node (node (lf 10537312403) (lf 794697) (lf 3506557) (lf 10537312403)) (node (lf 15235113123) (lf 843875) (lf 136354475212896) (lf 15235113123)) (node (lf 12550856883) (lf 1859795) (lf 16443179144) (lf 12550856883)) (node (lf 9371810785588751548590) (lf 3383707) (lf 909820592612786188) (lf 9371810785588751548590))) (node (node (lf 14564139145) (lf 9003002018649834291348) (lf 9371954881531346681884) (lf 14564139145)) (node (lf 1400875) (lf 16040911015) (lf 7822320309438543102010) (lf 1400875)) (node (lf 9076653869361651925142) (lf 1040503) (lf 134701180551200) (lf 9076653869361651925142)) (node (lf 13356277955) (lf 3522881) (lf 882790193923620890) (lf 13356277955))))))
set_option maxRecDepth 524288 in
private def p13905 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x41e09a812101a2041a385c2dd05d91c2634d839a85cb04f4022405780ae0262010c02105ea03ba128c2e507260d92103c251040d1c1e0dc80ff03411c1602480328e07070c0af81a08e030b6c17546ff855e0ef213bc2af04ed1bf609e81e4840f081c11946fb883a10da37cc323077908b60da83250779088e111800504591bde1ac83bc8deb006c10082248de7103c22e46f188b61bbe21c831e8ddb105c226839888a3103c22883968dd70dd41cb46e9827a078a2c0c14d0b011b9e0d683bc8dcb0ccc02246e385360b4a370c2890db11b7e21c845a8dbb01f405a46db82a60cfa36cc69b072d0f661ec84168daf0b7418f46d5800203aa217c2f9085e110a369c01b00610f8615880b881970a8416b402980520f8406546b580960b2600a82c88d67006c019466f85660ef2105c39107990826105820906c919ae0c182248cbf0cc41e64659802e00ca2cac1e303ca06bc2ca459b802e00c21f3c04900320f9a2cbc1e50b2b057c33343e7824e00ca1f0c3e107cd095e12b82388b1b095c11b458b84ae08c2232c403049d04ae17e8238825304ac09483bc88c307fc118445f8016089a21ec1950879116600c803088af003c01843e388220a9a02ec3e300b9081600b803684070ea41ff81ee83070814101836482f705ec1ab8182889f0e9c3374447803a03aa220c03b0d6510ee1d3866a85db0da4176426b86d609aa134c36b04d10e661b38398873b0d9c1ce426786d6099a174c36905d10bae1b482ea8847113c220441d889e108a200c45908ad0f8e22383e287ff10041ff43ef88020fba1f5c40107d5106e20e841a881f10742074405883a101221cc43b087110be21d842e880710ec201442588761092219c465086510ae232842a875311841d4445d88be0ea222bc4570751116e22e83a8888b116c1d44347888a0d1a221c443068d15f609e81c7021d15e6159868287bb0e941ee43d5874a0f521e9c3a507a50f3e1d283ce83470e9c0d143cd874a0f321e8c3a507a109e61b8827885ef0dbc17b427f86e209fa13dc37104f509de1b8827684fb0dc413e43a386da0e8a0d4c3a7035106961d381a483430e9c0d043f1840e197a1f6c0130cb10c0e170821085ff10ec1f640b3836204b2058c0b3077602c20c9c193060615e2115c0090455064e0c9857c85a3033c0a182fe859b00e401e82cc8327064c2bc83f10b2d064e2ca858b0d6a16340c9859b057e0b421f8c0c307e11aae09f8336875f004c01143ab875e0eac1d386ab02151b4615082d88d9f08fc01146cd84ba011217fc2ff01e916060aa80448a1b096c16642d1875a0e941d382d50b020b4428641df8226077a365c255048d10fe22c843f068d1b260a981f88d8f034409746c58032049406880ea8d870e941d380bd0272078a343c3670d0d1b06325804f01711afe0de81ec8d7b0ebc1d583a70d7704cc0988135021d1ad61d386b487f311641fc46b982a603aa0a5c049024e0562088c11102951ad606b813b021d1ac609b80f28d430e6434dc3a90896116422b43db87b6103a343c3750731105622c8414889b113c2264651830e07da204c45908110fde0f6868707ed16461bf82bd07850c0e05d86a083bf19440ef8147075e0e941d381450d3605140ef8147074a010406083370d6a0c0c2c841e1809e1a920efc65103be0ca40dc849306ce0e940f0849483bf0e941d3818d0316077a328c1470d61114e23283f687c3114c1f0443d868e0ea4328843c87bf0f7c1e146b786ce0f7c34743f184ae0fc235ac3af074e0e941ae8351030207f40ef43f1874a0b321ebc3d707e11ace1d783a7074a00e434d46b187560cfa357c18703f91ab61d783ab074e04bc099813d0d511aae09986a981a2043a353c03902b11a9605e864a8d47119c21ac45908691a861d386a081e304f408540ed81da000c07846a180a6026234fc0390076079a34ec141019e03ca34dc1fd03c5112622483968d3307fc11a4697800a002c075469586fa118e1e083df88c60f7c22ac4550751192e1d3809883c30dd432541df83c200fc0ef43f5874e0e940a283370082078a1eec32d079d036e1ee83f481b3036406d83648d270e2414f836d031a0e8a1edc3db08a11a461bb83968d1f0dd41e143d987b211341cb468d86da062c1d1468b871a0db40c483a28d130354006468787be0fea342c38107851a0e03380b4888311041a3440b889e102a340c3a507120f3a209c1f5067e0edc1d082d8880f101c208c46508250a06140840708ca104233fc3a7034606940b281088cfb19f41b2415782ae053c022433986720ef233ec00700120b9a33dc0df027e042233cc1b3077919de09d81088ceb0dac14382668ce7000400482248ce3034c06886668cdf068c33380d10cdb04f4084466b838e068a334c251040e092a0d3c3a7035a069a333c3a7034d199601c803d058d198e1d281b107790bbe1b482ef0cc30ea4211844f08b5035606980d506c9197e12882308cbb094c125465b86da0e241d146598096008a164c24100450b1616480410589195e1d481ed08ae11641fe4655854e194e1d484130ca3119422a464f86ce0e64175864d8896108622c84208c970e641e0844988921926232846280b30164049439b86ce0dec1cd464784c2098c006464582ba06ec0cb40fb81ae04ec07d464385720a9a1cbc367072d) (ReplayFast.packedGroup 6 0xcac1be83be804b093c01282470492095410083070626100c26f87d7099a0aec10a863e88071bb4370424f804a13b42708293060e0c4c27584cf042a0f6c3484025804a100c27381ab06d61f4c27284df0dde0b7439382bb01fe105c20d870308d6129c34283810372093c211468f85ba0dd41b587270576105c20c841b084610e4235815b0dae1c1c34747d386ea1ebc16e86ed091e193e072864e8f5f1bb426d44e789ce13b42708293093f086c3e9840d04cd100e012842f08060dac24f871b080a123a24fc71b09b5100e12380430492002c084804106d61154208849f055a100c04481af0b2a19fa24fc54b080a127a3d2c7d9092911fe3c0824687b306e4127c15b0341009612781ad07b2139426f828500490f660d683d909b60a2401243d985260dd41ec44038f5e11fa127c1ad09ce13b42708293004b086c133840d084a100c21c85d7049e1b5c071802501fe04c23b8c7b9049115263dd8246895303fc3ee44538ee21bc42a4442f885e026c12382490086010412a8009012612a40d586db0cfe1ee422944a981360dac12387bb049200241238041008606b42cb80ff0f4a1bc4188830709d110be21784a88fbb02240ad8666885f06ac04d8669048e0924021804104aa002c004820f0db6042404987b90e06199c079815b06ae0c143e0842e89531f0425445978126165a3e7c4e30e4e1372254c36b049212a43dc87ce8953026c12380410492002404981ad0492080410782470082010c1b58445089a1f7418382f706261f7c0f281a5095203fc14a86f109951f7e0d6815f0eaa1e023eec36b0f9f139c3e4c2bf0ca9165e2cb81a4872b0b741b483950f9e111420e87c88fb703fc36b46b180061ac23ecc40509cd1bce1b586f28faf13b419584e88fab0e241e6473b86521cea3e2c38506d21a82394c7b90f890bb6127872905d91f4e21287308fa30ddc1cc47cf89aa1ddc3e347cd803200da3e5c3670d411f26395830d098911d623a840584360dac22e84450eda101420e824f022e175a3e3c45b0872138a3e2c7bb04951ee600580050f711eee021803d0f75138e16f832b0635114e0dc836b08a6086c3e1445389ce1394229830b09c51f0e16e871c8f83086c16e836b0e391e963b687a5061613923dfc1ab02be070c0d147bd827e0cfa3ddc1590f011ee610782010e9d1ede17b83130449080e06482028f6b086c17447b389be1ec612f84cc8dc30dac26f84e106ea1b823d7c2930f5d1936174864d0dd51ebe1b587688f5b0cac3cb47ab840200323b9c77306d61dc43d247a983a61e9e1c883d08f4b1bc427147a38436099a3bfc47504361dfa128c3a702be09422cbc0930b2d0aae04482aa8f4312e425184d109ae136415d81bf0d6d1e7e1b786e68f3b063c040479b85ba1e6633082ea8f2f0b7439d46e7874e1b9a3cac37f057e0f7a3c9c437083a1cc23c8c36706d213923c7c3790ec91e3610987308ddf139427686ef09bd0f560e983d48f17160419f43d587220f52343c40f084d0f661ec872688d31a1c23440538176014c04946ef8dde1c9a3c4c44b07391bc616f86f08ddb1c9c1ba86ec8f0f0e2432f4407855a101c133477f85ba1dfc17447838f06197a217c36b09ce138c16f837d065610ba3c2c00501dd1e0e1a483bc8ddf0b7437784188f03095419f477f8df60c7a190c2df06560c823bec423086e0c7a3bdc0d105ed19d610c867488a31144133477981d20bda343c44d0d0d1dde1b3836b09ad1dd6200844b0d0d1dce269877186d21db23b7c38907a11db616e86f08ed70dd436c47698d360e72254c6eb073612a23b3c291052613323b2c28d0db11b3e02586ce88830124220443b835610ea39ec00f0e79016605f80588ec7096c09f80448ec3019c13e475f82be05f23aec3d90c851d6e0e587408eb304dc07c4757800e0004077470b819e03da301c25b018a0f2c16545d784361c2a2e7c5cf0bae180a2a6c38306f20dfc2a64393872608d23aac6670242113a22bc04708ad11261ba84488cef035c33b420b83c6082c0ee475388de039423a422d856208b23a8c0c103c9112622483be8e9f03ac17b45cf814602742e7460186aa0d8c0c243e58ada0ef202ec05d07c917561af827c8b9b0eec16a455b835e024a1edc3db04cd077e0ef855a8b570b7417545a785b60ba22d2c5a50c0202842ea45a5814602742e645a186ea0efa2cfc59f0b4e167404f85a48b3f167c2d080a10b55167e051809d0b3d1d360d8815303f911b61ff846c8e970ef415982248e93071c0d581f88e8f0c440774745821e04240af8743835a068a3a0c391079d1cfe06c80f28e7b011c011473b88b610e418d473988721062381c1ab0e051cde1d381ab07791cd6196838f07991cce10c873185ba0ba2397c2b105a91cb61c881cb07a11cae10b82e88cb30ee41db80b70cb202d2394c405084d1c9e15d82a684570004115411f81ca052408f4725853e0e8a1eec38f07b91c8e15183a28e430de43704347868e1c7e20782668be70b1c1e945eb8be617ac04f85c08e3b116c21282e88dbf1b7c18e471b8576195238cc3f907e51bce37982668e2f0eec0fe45d78142175a38ac13b01ae03d234ac1370e25114e195869481bf040422a8453032d037606e80df06c91c4e06780f48e23012409180328e1f0df41e0470d84b208da09ac1350211)) (q (ReplayFast.packedGroup 6 0x94426d442f82be11bc3af41bf887e06bc0df863109c20efe1b487c8837f06bc0df815f06d2115420883be837f10fc1b4842f0976138425281bf0f290efe15683bf0ed910be217808906d2119a26ac76f0dde0b1a217c68f035e0db41c4842f02b6135416e843f062e0da425284d1098e0e1c1438219068d1bf614287a2863b0b7418e46f9827e1a02377c68104b61dba371c739063510fe371831704a210fa371c6e30ddb085c375c3690f851b8e18b86e306d2111420e84c50f1a152a371c31704a21f0421f44078436099c203840d011210e43ed86668db70a44229442f874e10bc33380070db51b8610482388db7002c13280dc8cff0da43cd45d786d619842eb446588ca1062336c3a70cd9194e19482b70fa9190e021813f0be517361b3876a84a7094c12342a988220aa229dc6670dfa068a28bc0070016099226ac1d309a909461888250894717342514451838e19fa09ac0d1026909461898250889f06bc29d42ab856e0aaa128c64304a2113c3d8864304a2113c147877704be1c24250439b8d360e6c251444f851e131c25284df09a208541bd845084a3190c3bb81af04a2152404487a9056e194c15442518c860a3c128877702be1174207841b035e0ab437982690112084c02d8517089e0bdc1db80b48c83085437942518c860c1c12845458006002c112453b8a92023c0e987a90e82149e19882c6852f14ec14b85268a2f0d84171842e8a1f143c28b41ed829207b2287c2970a1d14e62a3854506561902147c28f0ece0a3436d451f8d460682147c28f05121b82147c539051e147a370c2870a591b6e145852489f30dd41bd837709f11b2e005800505c21d3a318c389038e1934340825b0c620b1a35bc3670ed11a8e0b28167001919fe0d183570cfd1a860e381f68d1f06bc2bc468585721952318c0bf0c6119fe0e3867f034a04fc1e7467b82be074c1c8846f030919b60d0867b06c919360e383d08a970acc2a54643856606bc1b783a70df118fe03380b88c6300fc062867e8b9b0dec3b2459581aa03aa26ac38d02be06bc26a454b853e139a2a4c15f03a6068a2a1c15f03a6068226ac1a10cee1352275c2010491139e033827e89c70c9437344d583161d7a254c049067d120e04684dd09030aec35b447585661d82237c677034110be333866d034510561b386d888070abc37143c1803e089a127c3230f71083e0a48656811b0cac27186a30e1d0096123808d0f0e0c2c01284d909aa0afc127408d811a0e54107432186420422128c4d909a2094426a43958646091c12482550db61ee2107c08d0806009410742518576093a107c4d709b20e54269420d864a1b6a0f2c3770d41023601284d7078202340f2820f09a5079601287a909461cd43e284d4811b0f0401281e509a60c8c04683d883cb0b7401284d90782135c3bb82470492010c020820d0f5a135412882bf03c9094612883b3061a0b4c2628283042e19321e0c02509ae13441e0873509aa1f4422584150c850f0601284d109b20aec1e08307049e13521e0c02509a2136415d84d706ea1ddc26983df0eda1e8422e81b901fe057c20d82ab0351079626c84b9094607940df818f0c61093e27186a3049d00960128403078210bc107c36f06460f640d686e7048e092415880410cbe1e04004820f04020d5c049875505ed114e10c87330e3e109a217c3c1004a091c12480430016002421781090cbe0d5c22983b90cce02241b5846788ba106c15644538cbe0d5c02083a708a606bc158878288a7024c2e68666885f009412387350492197c1a483570782002402083250dce0ac404981a701fe1dca1ecc3230e510f061e0802507b21e1c12343d9804a0f64201c1c70d960f4a1ecc323004a1ea412382490f020024107820106260bdc0c783ed054a0f621e0c025048e095432f878707a60d5c1a48373038e0f021ecc7a900820216038808487830924002800b048e010c1b583c10212117420d87bb0772199c04482ac87830c940d686e7056a03bc1e082dd07b210dc36b80ff026202ac33343d9883a1ed21e0c4db09ca0a4c3ae4025804a0edc16a802507b20c2c19183c087b300941dc832506461e941ec8403082710142494403880a1a3c24743d98f5e1392190c2e30ef50096012842f08061dc41ec854903561cbc12382490086010412a800b00120c2c08480930cfe199c209835707460a0c24f8483064212021ecc30b07830c5c229432186d60b7c195837d09c60c8421b846708460f641e04403804a0db4217836b035a1b9c12382490086010412a800906221b6c18584030562165c07f876d0de21202201c1ad048e0924021804104aa002436d830b08061f041b5846f0f8e150a237c36b0e35114e20b845308de107c10d873088df104421987ce88a7136c21fc25f0991105e270805d84be133a012c02500ba1dc4046c36f035a1b9c15882470492010c02082550f02002410782010db6165c09082f680bb0174012842f0e5e11d4237405d882e009421781ad048e0924021804104aa002436d808d05620b4c141805d093e1392046c59701fe1dfa02ec1910dd6112c204841504d20ab402e808c882f009420b87c10a95105e1b5840108960e7414182d688070dac229845d01fe106c2cb82ad011216540d2432185be0dac20a8435087e0ab42548320877f022407f8666849f) (q (ReplayFast.packedGroup 6 0xf7c1a280de80df01740d9832300de0c1c04d82b1015e02d400d82250016043419181270d6502d6191873d05ee0b8c08680b50a1d04360a9812d01d707e4066c13d021d02d639e810d06f601dc14785b10eee1da4285849281370c8c0d981e90e7a026c1b783bd06b215842aa82f70dea064c0fa855d0aa203ac05a8125059e03341f483d7022203c607881de81d71bd40c986730d4901be02e873d00de0ac4075406f80ba06cc39e832306de01bc05783bd0ac2049603e828f0ad901be183805d03661cf4037815303f204943a681870736079a094c40907b61462092c145041901be191806e81d706cc191836f077a0e542b440ad8016001c04c86a50082092c0c9406f803205da02ec06f015a017415981af09e200bc09280e70c8e1d82056c05d056601bc191806704fa02b41af82f6815b00641b780ad00ba0acc037827d06b604a416a82cd006502b602e806f015a0494075836308e90496159832306de1bdc17b40eb80ba0acc037801901d6039c0a580a50c8e09f2075c01900ba01bc0758007019e052c159873d014a026413e827f017a02ec1aa81250101052e02e8579015b0174159806f060e0c8c05681b504fa09fc1aa835f06c6098413182f70032078c00c80eb019e08d439e8125010205f4038803f02960b2c0ff84c285970b1422641258596063a043c25f0935017602e83a706460dbc0d78413051e017403784f1074e0c8c1b781af0826049417b82e105c60a94017873d09ea021c05786e689eb1cf40c784f500be003227ac4f50019049602e84f1074e0c8c1b781af08260a9409281af0e7a14bc28a80868a5f049439e80a5034e057c0c785b48a2b063c041815f02e20682278c3a706460dbc0d78413037d017602e82b109e20a0c16c44f1860e13c427687770ed113c63bb82bf0b9a153426083df0a2a06f419bc4f10de50b2e03b818483db06f40f64255828a0cda119c2bb09bd07fe12a861c82ef00cc093c0490a2101762178307024e07fc24a81770646017424a417780920cf40ac8139051e010c119803f05960a942e68539057605da02ec33f06520a3c2e6805c892b0a5c1cec6b709d90d460de81ee83db07b42494255829212520ffc12700de0c8c36541eb8c1218ec0f5862e82ef11a40de863a824f01bc183832306de06d40bb81ff0562104c1ac82f70492049c12a833e84231ef40874177836a01bc183873d06460dbc17082f702ee07fc2098561056200240c782d906a21b7403b86a50c96061401f871283ff0a3c0ff87b282ef0c8c170806f05ee049c183847f02ed07fe2e6841682ef0d8c108870d067d021627083db073a07fa037c32306de01bc1d381af0cde0c1c03783a706460dbc0d78413010a06fa091c3a7031e057c152818302ee020a042c06f06460dbc17a801b0dea06bc39e8085067e05343888123015e02ac0d381a502be1d443ce451d831e05cc3a282c5011e1b32042c01b044a002c33986f5074e06bc209873d067a09541fa812d01561aac02082a5010a1d0c0c1853b02e60a3c311408582be063c042406f860e01ba28cc26709b1145628c81bd0a11078e019803b0072078a288c4f3067d142e08084b480df006c03787050a15143e152808685370a6c16c44bb89f21b620b0c1610975095612a83bc8a170c8c19f806f003613cc01944f580da020a279c03b007a0cda037c2f500dd12ee0b1800c87eb050c07a425587ea064a0ffc25f0a6d01be275806e824715a41de406f836a0c8c1b78123025a01bc1598067077a064c36180b480df06d41918123025a053400d82550e7a0dbc2b48413077a02bc00d8225001603d40ff802d0e7a12ec15b825d008a0a9403744bb854a0a3c16286288247048c00d8255090f0c8c19f4255836a0c8c12a833d02590956191836f027e1aac087804104aa002c37481930e95018e1598647001a018c13c4407880e147214bc4bb090e0a5a037c087031e01bc04144f189e2142202ec4df05760172278c2150a050f6e26c8215099d0e761ce83db09b10a5629b825f0a8d0a4e14985150a320a4428e42938a1e0a541498510897714dc2a082910a8d121e14a82930a5d11be0b4818288d3142c12f8502889313c412f84f4880f097c28a405d8892017420387b08893137c22484e0889b0afc31c442f8976097c25b439986f20e62209c2b10779101e23485a0873703041bdc2a5010505460da802d02a204ba155c2ab037e0dd615882d8855706fc14d82aa868f0b7418d42ab87360aac0af815b06ea0b741b4821b080a121c1bd834687370aac0af837506d20e6a155c40705560dd41b4876b09b10aae1558407835e101a155c2ab037e06bc158867b0722074c237842e85570dd40d783690e121174222845b0836113421c86910dae13cc07f87350556199a1bac3750826135a318c2b109470a8c16c41d583aa0ccc1e7446f80ee0b621bac1bf05620b6415181be84a31ce415641bf86ea094426d81bf089f0d9c3c741bf84a20dd40df443f856e19521bac46f091e113c21f8375094510fe1b4843f0d1e0224233443f88de10fc270444f88de113a251c2dd0c9d11be1b48684887f11bc128843f09a60d9c390446f887e09440dfc1bf09c911563c9831c887f10fc268844f06d21c82227c1bf09bd10fe21f8285093d10fe0df84d7089e0da425143e387c6107a0dfc1bf087e) (ReplayFast.packedGroup 6 0xdb40a982bb031e05d414b857a8577155c2c480730ae90a6e03b855e802f005c0354299803e01aa14bc3b305b2078a149c59303c70db41b881e3050a0a3426b41e386da0a4c0f1423984b208e214ac36d031e157a149c28909bd0a060d380bd034109a605f809484cf012c00ac0150045092615886d0813f173c04f423385320b62113c6e3054d08961b48796833f16940cf4211801600240b44201864e08843bc41ff826200c6024803083db086c26b41eb89b6039424740db81b610c20f4c36f002603bc06880ed076a0ec439e83ed025d078e1b884d083c30b6c38e41df87660b620e4c38505f106d61b881b50cdd0716001845e822302fc08841c38562024a019c3b7077604ba007c00f0065070616e821b07c60ba20ccc28104cd065e0e08197033107060518198816f0e1405b41a58c8a06ec1fb40a1834a028404e85d2834b172c05185fe833f067c2e1409f8b8a17c404f85f8834717b404f85f4833f17dc04f85ee8333174404e85c8832f02842fe419381ca13920bec0130b2905ce000817282ef05740cc41738012089a09dc00b001211ba079c2af0535035e06b813b01e502ce19280b28287050c07c416b877609e20a6c1c903f5052e0c381fa814f0b742128439014e0baa092c1b10d9103de06c80f682470a7c32d411b864a198a083c46d06a1041619e81f8820705740b540f1856619e205dc36106a6060205bc15d037605aa05ac421086a1c04053c31d01c603fc09640a58baa0bda04cc38d03161c8a046c369080101b619886e480c70b0432f405f839e0734022404f83561a82023c06d030100ce0238032804b06f4256401b8036018c0da8025056618fa012c30700c606d400d8323004a04bc09980d10206017c031801b064606d4012812f014e013c1b7814b054a0a3c05b819f052a0b1420382bf03d5017e158806300360c8c0da8025025e1c540538295054a0a3c16282bf0c51009603181b500360c8c1b78025011a026408d805f07da018c0da832301e10266191836f0dce02ea046c2b1014e0a54012801b054a0a3c16282bf0169009617a8063036a006c191836f004a1b9c0924025804a0c8c031801b036a0bc405286ba804b018c0128323003606d40988105056219cc027836f05e21ad4152828f0b6a026404640f186de0a9414783e4814f018c0da801b06460dbc0538123020e017e20983e1016e03c402f809b008204a61238192820f006c03181b5014e048c09280e706460dbc152828f020604bc1f683e48207041c081412581760c8c1b782f1014a1af41de4123814e018c08dc3230f3d045e17180a4804b094c01240a785620a3c15885cd052e029a081c211025d02ee191813102660bdc0a682e3021d02a6048805f0161029e09487888133063c0af82b1075a06d4002818302e6068c054812300460554288408d84ca018c00d8323036a04cc0aa81310206013c0c7815f05620eb41b78365067a0e4c28e4063860e0dbc191804f00c602140a5808d09d9021e0de83de810b0d9c34d839880cf040408d4063824a018c276828d09c1018e0df804f024a0a0c042806309ce021a031c1bf009e049408b808704420874092801b00c6019c058406385060264003806281330a0c0538099007202ec0118082822f06fc0278125010a006c31f80878526021c08b4125860e0e74027812506de0c8c0a585cd011b130425a81bd011a13a20a5c3a7035e104a092c39d037e013c2e684c1022f12d40de81ed07fa0fec2008649068208cc1e140a586460292089c05b067d044606281a2821b043431585e3022e1852086c10d022604642f0410d8bba045430840f1877a1b0405b405b8086016a075c101032d021e1b38775052d02161598087009e0ac424a842f051e02140de85cd066e1422056c03f0d4d021e15881be80b700f40ac404f80360c8c1b781b300b60ac420980b70172013c0f086c880b706cc00d832306de016c15983bd010e0c8c159804e80df093c125404f86de06cc1de83590e6e013c03782f6810f054c35681f880df06cc05b80b9015a111a02dc06f0036016c04381b30646054c09780e701d5021e147808681bf02c404dc0bd0131021e02d81b30eee0c1c04381f70372026a043c777030e021c25d8294815f001c36a405b8366006c19181bf02a61d3409781f9033e02c402d807d051e070c0578295060e13e41cb844b081209a426c40af803606e403780af05ea137c1068603057602d62f4824d0c7902be1838482809f02dc05c80ad009e078400f87ab032502ae12482e104020bda037c1b300de07dc0dc828f0eee026e05580858eee026c24087b080df0a3c037808481571da414a406f830e01ba052c00300161eda037c323003606cc02e806f010f1ddc04d80870eee1daa04dc76b09bd021e3bb808708d20704224406f8646006c0d981bf00bb054c099401b80ba06cc00d836f06461cdc055806f01360e9c20983070372105c24187b281370c8c0d181f906c2054c02486b305ed01be00d805d06460dbc39b80ab0f7e02bc15981b3074e104c39e86c50cce06940e2837b02ce01c200dc05d03661cf4191836f00de0acc1de835901360bdc00d8395032602942aa82b3036607d42ae80f1021a02b434140a58e9a1104019409b80ba0dbc19181b300de0acc1de868306b60acc05282f504f9021e04382bb08d2)))) (q (q (ReplayFast.packedGroup 6 0x362067c0cf091d05fe0d881f682f70e341b6817f02f5125606e82c70e5907861b481e088a70a1c229428589be0a1426b44838722120a247c3f50d2a0cfa241c1d30ebd02460488666882f105c240c00b0f09047e013811e81e30e94078447583960492239c1b102a61aba237c0070125117e332876282c3088410e826d07220e941b7816105e20d920a5c75b03960cf40a544498d3213ac12e44018a8a053a0fbc1cb03ed0d2e1a5810a87e70eec099401b8626006a0ccc2150331013619e804c81c30d940708646850309342ed404d809a01b20f2c32507920f2c0f242518502024a05bc40107e602da072c0e50885022e0458250887f0b7405a843e83c3086c0f04387870e0e0c27b41a38892117a050c0a103460aea04ac095017a02fc1e842f985b60be2236c36903c1119e1dd827c889f0a1c23e444d8a7e0cac2a041ff83fe04b2224c217042a14f2221c3690f310e6615c8398884b0c8c17b435985ea0c62123c24704a6197a0a7c32305c60bda09ac14f03ea04241ac401f803e08a2090c121026910462c6870d0fa91036072806687731cf409941c985be0cac0e440a587760ee4052428d8e7a1ad4099428985120a3426843f78eb2050c19f435184760c620e8c0e5091106d61d281b4834b07440d24179874e0d4209ec19b027901860bc806081b70e1406d436786ce11da0bbc35502ed0f8619283e0872f007405840c1818603041e8433b8072073c1cb8345017e0cec1e9415d82ba0fda182c15306090ea61d4812c84ab017c12a4195817e0652205c101004e177a203c23904ae0f32024c0490b350ffe00c801d01710fae061818483b307641998740875b0ac433c41f383e60ef21d4c459025d06f60de879487270edc368417f82fe03621bdc1b1080d09e61b88365075a09e20f8c12d06f604ba06ec72d04b61d6a023c163008d027604e839d0d2603720ddc1c70c9a09ac05f8125085d06960af80c3017e0ba40c240fd86d21c7206ec09d01ba0e9407e81a506a213242638473096e0da406483a907fe07c40a4848a834b0e7404e829f072503f61ce809d01ba0e9419281b5035a0f8426484b706d206b41928473098e080c22d81b90d020ca419e80a681bb0e7404e8431096e03740d280fd09420da40dd820f091503f61b484fd092e03940a483a907d603f20d2c0dd013a0e7428985010932102c0a481010349037604e839d074a06d4218830b094211cc256808b096e0374265440b886213ba1fbc1010ef903c61b880f0873b02142664351836a06fa18ec10106390c6e319824d0bc906060b0818082ef0d7c1b1817684d7071c135864c85530f3c1ab835c832b016404981670cd90276262809d032a132418d8445083a102c154830b08210aa61ce85a6832b0274147849f032909ae29383ce832b0fdc04ec35106160264221819509920e240ea822308920adc10d809d04d6103421285a70995027607c84cb0b4e181c20f809d0551112615182d688870d443188472887f10b40e44351899a132418d844508160d4221ec4a90069104637e852a87ef14cc2278528844b072c1fb40678b56019c21441e580c61e2a0cac19506360794290843f044a1f520f2c195063611b40f2843f0e69079629882df0e7610fc3ea4195889a0c6c21e81950a4a117420d81e50a461cd415b82a6832b0c6c0ca4225865208920cac21b05ba07043988449056e107c2128329079a10442198373055a0c7c0ca8442887b113418d853308ce195415b87350a620ddc16f843d0de11136280850309fe086c22686f288db086c0e08653089107f60d881fc88d30ddc3e5445f8a4a086c29944518f6a1a1c3d1444d851213fa225c0b30afa04921c5c38b074508ce1578232827b04f403442b3856609fa224c7310df60d1a033c3ef00cd0afe15f8484888f06b40d0400d801a09ea220c5fb049a171a21ac01301dd10c60c5838d0e490dee00c80ee8417082c1e941a986f606a21aec1c706b306ac0d04305838e0d120bbc2090609037606e8719016d01ae004800500d503760dd817680d30d5c1a7835d06c60372030c05505c10036030806900190d2e01f843085970d2c1ac42a180960b2a059c1530165077e15081de829b061c0a6405d864a0172218c1cd0c8501760d8805c885f06ac228442181da03bc0688032882f007434444138b7608f42db435986a60d841ac839a8283050407c43d787ae04ca0dac32503690bee1c382db05f510260dc8124880f0c940a983d700b90fee16d872a87ef06cc32843e986fe06f435f846d07850f9604c807087c70da416d86610e550f861b886fe86d70edc16c431b86d20dac290425184a20c6a1efc1bd0b210f6e0ab834487af03b407783250d8d079e0c381e6866b03141e5850c84630e3c1608335079908261048230873b132410d84c4822b046408a860e8207046408a860a81b7040c06d81c88737082411a4399857e151a1cbc3250cb10e4e15782d886f7156c0d0417f86aa0d8c0bf435185121e8a1a2c1b303f10d060c783a101050cde1e5825481b3036407a42eb821e1d0c08442e98e8619dc0d440dd81ba043a15dc5bf05761672170c0c100e10b36025804485971ac401142bb80e6170214bc06d067d065e0cb85ea85271614126856e850306b414041758526153c0ba807f0aee0a4e0ba8075053505d61d982d90526) (q (ReplayFast.packedGroup 6 0x3c03f8181057d01be2d980770b51003619183070022044c1ec80690086013418882f7029e003419f83f50b5a003c03a807f01760afa006c35f001901a60088323060e044c188804d006e002c034806f001e1acc2d6833f0cca050c07283d080df0c1c191811306b2021400584cd092605c4145849680d30e9401b836f04da0c44183801102c2063c07b83de809b00dc008800b067a016c05682c7079900d6042803509d100de00883d9071e0e441c483230626044c0c78634806b0b7c16a40118022087c110800b074a0dbc183831105e20d6401a835506c6044401f834b01c203e43ad8495067a053201ac035060e0c4400882f1043e021434c832301e2088401b821d00160e941b7803f009a0d94034806f012a01f2037c1ab038e147a026c011043e0c1c0058035009a00fc1d2836f072208e434c85ac809b0bc425d86b5078e07ec0fc807f02d500d619180f100220c44042836f04ea1cdc0058221006e0d2c27582fa8023002c01f81cd066201bc1918321037600440e78157074a025c183836f03960844078809507ee0c4401a8717014a01e4102804c814b010c1918717014a0bdc0a7835f001a01fc2d640a58f9a021403ec19f08ed010e1308302806b0e94008836f064607cc0e583070155004618981cd00160c8c01f8321066206ec04b83d1058e030c18382510cca00440788035012a0c4419e81fb03f20eec03e827d04fe1804141824d082a010a03ec1cd060e1c3403e8413073900461d78023002202940824097864603c4005803f064207340dd830706aa0d4c1e383c507120c4c212870d015e0cf404b87cd010a133406381fb03f201e423340c7882616cc03b80c7009906ee1ae835703750736191800b007e0c840e681c705510736191833f039a073c0fa83d2839b0734212830706261a5c11a815703ea0e5412e41f5801600fc19181cd084a0f9c18880f10642093c04282fa839b0d4c1e6824f079e073c005832301e2199414b81f5087a0c6a021c59f08ed00fe01f8043039a0ccc2f9435b82820e840fd434d839e049205ec0bd017e1dba187c3a10b650b0e16183a105ad0a3639e828c855b0e841ef4133826610d2088c64d04d606ac088421b84361194156402788ee009c24942fb88ee12d4205849285ab089c29642c980160ad2099c6c702650afe0c7831a84a303d4389814e81cb05bc2d940d385b60392068c0d301a20944338418d8b160c3c12b4141831a0502146c133002610820a0c68b07160f7c0a0875903f504e61c881ad0a92074c2a187a9017e117c1e7406d80da01141e78139067d09ce17e858b0fa909a620885b282ef0d340bb4253862e0272126c379070d015e05e8056832b065413441e585860792120c241051905de1ad8176846f1d5c049420b85ea1b4c02e42078e1603ec059418984e6088a0bfc18902fd05c60b88197810a137a0b8c0c506161372090c1b90909031606281970242129416f817109b61cac20f842b05f505c618880c48243031418882df018a136c09084d10f6a109c2078171032f0c5c26341718cea1342090c4310189035e0ed8580818b11a426f40ab87ee0f7a050c13b0781010606b869d025900c6188801a8017031405582c90e5e0c1c0b88207046a1a64002803106360c1c0b880ab018a0b2416b823504a61cbc191824d046e0afc00580050d72010c0358311024200c4020800905060b541dd8197028e063c05083d50415028604985970d6e167c05042c9890e09360b884a88157065c055833d064611fc2dc40ab86460cfc0cb85b9015613ac1f385b7049a168a129c0c5080501861d283d100c20d920e1c2e10f39065e0b880c506461cf40cb82f507da0b5c23f807f0635065e188808502e21cf406282d501e60b5c397807b00fe094c16486730072070c0cb847684a7031416b807f064602ac0b881998e7a0c6a0b8c0cb018b0c4404280c5056e0c1c24784e8818b0c1c189858d018a094c31a40c587fe0fa4042831101e6063c18384e906260adc2c68383018a04e40b8819905820b342d44199895a0664226438386520c1c1ff8085062203cc0c784e906261d0422684ad056e06661c1828703310ffe18883e9010a0ffc18387d687ff0b04161815687d30ca424342cb865613b2127c24f0cb90afe055825d08920b2c17b40a1857e0fa204fc09f047a02821fcc1930b050e160f580c903a106a60e9815f035108e607c838f0e7d084611c82110dc10dde1bb8384866f096c19b4289855e088a13bc27700d50a16144828487bf187c334862086f71a5c057826481d70fe407540698d4601a2105c0410582082a0d9c2b1036601741ff837a870b0e141be84fa8327064c2494129800a04a42b486690acd04a61d283a7004600f434f8128820f041c1ef448582be111a23cc3690991009601284b687d311e424283e908f512ee189832309760bdc35a833e89770fb419f44ad8a6a0cac29b41d183a212f2085c1bf021500860e2802083bb00ec01c81dc89530bf4386409d8622027202bc19d00ad035628b80d4873f00ec01c81dd09a90e6e209839f07351266323827a892f179c30d81190c590b8e0a081430d010ae62c6870d0799058e0b1867c822708dc386811281cf0c9c17180e705ed08061af82010c8d089e15c8226891f0b7c113438d85be1b7a0c0c01300ea06020fbc0f50a2e) (ReplayFast.packedGroup 6 0x1b604284a680d702142764063810a124a02fc08508ed0156042847c80a70e440e987a7034a0f740af83a50e8600d402c80c30125014639e83ed0265012e11d838905160ae402f403d8c6203cc124803100fa00c412480f3044602ac0d9873d0ac500a614380248043097c012401f87ba0f441e784e9056e0ca4247400f84e2007a004c2150049001e1518007062e0c440674007862e001c32d82c305ae18c401d818d0952002405083e50105001e010865b000e0e241d282cf001e08fc012873d00f212a415c83f10d0208c41848273014a001402b813d06ea027c3678753007a184c2ec8605022a00a2007c2d907760ac416b80510582001c007836b0cb60b0c1c4806d00f2012c0cf833f079602b2028c00700a20c443a94051804200ac037403d8ea60a02015c61b047a1862010c007062203b2003c021000e00ac240818d01121f52015c309062a1042010c02b000e0a8c01d82f500de08ec010403b88260914012402b800e0a8c1c483a500260b6415780c50e8d005e313823d0c49001e00383890546196c16180630b01001e00380d30945001e151865b09460edc1dd812d0586001c06b82c105ad001e151865b09460b0c1db83bb025a0ac401d803d002e014c1f2800700aa0baa00bc4a305620abc22b82a3061600ac00b8082807b079416b401785ae196c161845707120e9400b806b0132014412b803d004a027406340d7808a0b9437c40d580060004002807702d2099403f40d3876e0fca067c28905b102863ea82c1082209cc180846102ee09da01ec3150282091411583e505320d0200dc03d003500de01b80a0819b00dc19c40c7806e0e6a062c03701a9030e01b8162817700dc06c40b9806e07da057c037082d02b601b8194815700dc11640a5806e0822051c0370275027601b866a812f00dc0c14095806e0ef203fc03706c901de001800505cd01be18b802480d30864012404d89c600de04b804d006e090c034804d006e08fc2cc4069809a077c0f1404d806e01a41da83b100de0ee4026406f83d200da026c0370e7a00dc026807900fe009404283b3076a0db41b880b900de01dc04a857f0ade161c051844e80ef01a42b8857302320aea037c36d092501360268037047e163a026c4a90b1d00de037806907620cfc19a83b300de01a41d8833f04b6013403b834f076a07e436882c7058a00dc14a409780d20ec419f4077809a01a41da83b1067e0c341688715025a01da04ac36f06da0182026c56500d20ec4026406f80de153c14d856a811b0bf418c408984b204aa037c3b305060b4c0f1406980de0dbc1b6831902ea01a42ab836f01da01bc1b682670e7a0184149406980de05d409b83010aca012c1508159010a061c034407d810a068a03bc36f06da01842a9406f80ee05d4042806e80ef05d403e83b30da201da03ec08500d101de039824303c615ea037c36f06da03b40c9855280d30dbc1b680ed07f101860428192804b0e7418584cb073a0c440128061065601a41be84790812118a012c06f085a009403081c9094101be1ce8311011a1322012c06106fa01a41ce8311099211e416d806f0dbe009423180ff024101be1958060804b0094231406180c2133a034c39d06221324069848a80c302741ce405f855a189a02ec4d1010a14f412f8252804f01841c48391010a0e3c274805f05be00cc02e877706e60d5c25384e500d201bc01381b1041a054c194843e804f124c013815d043612d4044843a80df13942298393099901a61a483a5075a1cbc19d83c905820f6a030c389072202141c784e900be0b7c019805d09ca07b422984cd00c209240c9802705d90186192818f0155017e005803280bb0e2402dc08509ad00ce042805b0712135c1c48171071e13a401984e505b6114202dc38905090136254833e806f0e4401b40438e82035c19f4035860e0c4404284e900160314188808500670c4c3d84031841a00d417a805d006600c41838327024e082a01ac3130e9a0c9c0a98033006a04fc01881b100160dbc073804300fe01e439e805d075603a41de84990569010e1898035060e1c5438685ac807f1cf402e40358066054c0d88327016604bc1838031024e1162019c125038e0c9c021830702a6002c1898125006a081c01f81b1067e1c341e3833700660bd412085ac80670c1c1938153067e1c341b7811b01ce112c087820105e600cc030873d0b51010e026800b007e054c1938305067e0c4c198834500be010c0a8404d86de0b2408d4043819a1aa4200403d836a003201ac47500230c4401a800d074a0e441b7801100d20bcc1bd836480230c4c1c883a506de0d8c1b0803d097605f40218331002100f6189800b06460134006828f00b600f42da816d058e1e9a034c323009a016c01e801080b70764022829701ba016a026c39100160c4c183800d051e07641d2836f0072076c3d380c303ee06141b085af00870ebc00a8424806f076c1f587a6806b002c00683130549004601c803b001a0c4c0058311051e0a941838117010a03d40848011001e0b34086849d0c82126a008c28f054a16ba006c313009a0c4401b80110646002c183811307b201a4021800d015e0cfc067832906660c8401a806f0826003c1d780390cca0f440dc82bf00ee06a403c809b0566067c1b3808508f6083c23840778826003c18d406f80de))) (q (ReplayFast.packedGroup 6 0xca419e80a70eee116a015c02b010600340038019037e0894001402b801a00ac01b830502fe000a01bc02b001a06d418b8025000e12e401b86db02e100de18b8311004a001c12f851a80570c440068007002a076400b814b005600dc0e880ed021612f4380842907de12ac244810100ce183408e816f020500de00a814b062212f400a801702960c443a0832900560744380841f086612ac18e84888057004c25f4017801a001c0df4015801a001c0df8002801b00e401b80170056005400980070632063c006802705720a941478636807300dc01280170026001c171804b02e100de00a801306260c5c019c099003b0214030801c8057005c0018015038e10bc0158749067a0f3c1e98357017e11bc09a402b802e013c0014017802a004c0088033006e0cf400b81cb06b60c6200bc017074a00dc0668033002a004400981b706321ea40af81d30066005400881d90722004c1d2802b0742120c1748059017500de0038013002a0044019874103a61d6c0128351037200e401d81d10ea600dc1c2834303de124425980eb07f900ee076839103160ae430b4039800e005400887410eb606e41b4867f006f07ac0e882030ea500ce00a80110065005e00a8011002e00ce18b800f801e021200bc013002a004400b831880570e443468318803f076400983a5074205ea00bc00708620ad200ac013002a0d5c1c883890006000400c844701f600fa00ac01f0006013400382b5003e000c0038015069a09aa00ac01f000600ac18b8025002610440ea80f9009a00d4019833d02aa0f3c0eb8015053e005a00ac173031209d400a8071006d00ce0038325003e000c0d6802b062e00940098411009a00d41d2828d007600e426a803d0066010c0cd81f08087062413a826f012e0b9c13c403b864a000c0d68317067e0cc401a804d051a0094009841103aa0114060803d031209d401bc341074500ae192801f000606b401a8013000e000418c83cf07a20cf4015866501fe0ea200fc03500920214009809908da084c0038035009202143c8801308ea015c18c803700760a0c14e801f093e06e402a403780a601240098099006a001c192831900be0b7c203822f00860ca4045803680af091c22b831b00e61102024c03500260c5c15c84310316196c111824700ad00de11384b080670c5c0e2402b8652004c18b80990f220e32007c0610cfd000e0198389000e01241d280130622000c06a839f062e00942088023007a0e9404040038066048c019829f00660e24003800f09aa030405e876f0cca004c18b841100920c4400183a5002a00da007c03300fa01240ee831706220224131826105c2026c0158015001e0d02015c013062e104418880038a96009401d845700f20ebc011819f04fe00ac00183b707761aec3a94089806601f400983170822022413d80790075022601983890092077418b8311074a00540b982e1006f00dc1a040498066050414f80488103028c114404980660e240248081048e0c440a083a10e7a088c18d4081806601240098141074209a203ec29f0065015e0cc830e80a30094011803c80930c5c019403d861e104a019c035002602643c8803300c20064036806f016e020a019c0850026026400ec2db0885004e1858007032e0c340104007800e004c013801d079a0adc00580850382016a00ec0070026009c00f800b010a0ca419683cb068e026421b841d07f6032c0124013800e002c04282330dda0092000c019064a06b40288013006a00740eb81d3036a00cc096813103fe115c0248001038500ce1d381b5010a038c019836306ae059c1778213042e009414e80af04f500ce0d6808c803b00f40504013803206b41928051002604b40a3807c8027014401e81b90032038c02b81d703a600cc01a8095035a0e9c00c809100e20314077818f003a004c04040578126015c0444093803206e401e80e3006a025402881a7012600bc1cb409182ce024204ac0850eee175c02a4093806a05940774089806a021416e803d035a022404f407d8eee01f2046c2370ccd015602a84d080fb06e432b808280a3014401280350dda021202ac4b904060152028c30d0e2a026401a879101fe0064028809d071901460e9803f831e0f7a01ec1ad001602141d383e105ba024c07e4031864a0f5a00cc12500620294020807d007e00f419281b102a60cfc0a2808d007207f402880b3025e006418c80ef0eae0cb406881e680a3054c192833f065200c40288084811b054c192833f065200c4052804100fa00fc01e808503620ea4028c0ff08a900fe052803f008200c40a9832504460a94046403f836200c41928051007d023619f808d0075010623981b1012a0f8405281250362054c19286ad00821cf42ac4095814a06c40a98031064a049419f8319065a0bf419780ad012a04a4356824b015502b630181b1051a02242de40ab8e7a15a2052c20d02a607f409281b900620214194830d01320b740c380a509e61d2403780db00d90296186812502a607f40c38031010a0ca40d88325013202d4216825506620ddc17c40a1806a1e440504087810601ac0b8806f06fe0af404340a18112195204fc2a700d6106420d837f087211ac1e18707063d021604284e4803f021400f409d810a0b2a04cc08509d1024e04281ec811302141cc4083810a1302037c0850969) (q (ReplayFast.packedGroup 4 0x1bf404283130025000602d80030001005602f845b05fe047a000c00100c6002c20280848027016c147800880230044042800505560a0c1ba4011800a06fa004c0090de500360108170800f000c035400580060006000806f00d600640028791037a020a002c001001600143bb8019010d0016005801902e201bc03580830036017c0648106800300d4042879105ba116c21c800101fe0c7a000c0030f22021422282dd00d600040d681a102b6057c03683810845000e00b80050006003400a8011000e0c4418b81790446004c017802d08220142002c00d000e005c001817900220c441c48013074a02a400f800500ca01dc058808f04ca13540ce807e803f003400b8003035e00441888015000e05e418b82230026009401881550046104401e401783b2004418b8389001a004c1d280170322009c0da818b0cb6104405c85b300ea007c023873d00f6037a013c03300220c44003802708620172013c0330022009c218848c804f00ac00b81490819005e0198011004e005c21884ae804f004418b80250622003400981b5004e14141f185068067004418b802500660a443204033800e05c2013c007027100460138003006e00440098032806f00340da805b006a021400981e10131009e0068007035e05e40138017064a00d40008085079e) (ReplayFast.packedGroup 2 0x1000a000c01a800709a5000e0028003077e000426c80690dd5001e0148008800b0004079800c80030c5c000800b001a0c4c000c007000a0044000808506d206f40374005800a018c0428369002a00060418013000201040074013860e00d404c800100820072000c0010eee117402d840f02e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13905 : (runProg 5 (evenMask 217) (s13905,get4 s13905 0) p13905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h3 h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R (R (R u3 Z3910 3) u26 26) u90 90)
  have u20 := (R (R (R (R u3 Z4125 3) u26 26) u84 84) u90 90)
  have u43 := (R (R (R (R u3 Z4277 3) u26 26) u90 90) u107 107)
  have u45 := (R (R (R (R u3 Z4281 3) u26 26) u90 90) u109 109)
  have u53 := (R (R (R (R u3 Z4297 3) u26 26) u90 90) u117 117)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u37 := (R u53 (R u45 (R u38 Z1879 38) 45) 53)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s13905 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u65 Z1692 65),Z3620,(R (R Z7300 u35 35) u80 80)⟩,⟨(R (R u76 Z593 76) u80 80),(R u43 (R (R Z2210 u35 35) u41 41) 43),Z5042,(R (R u76 Z593 76) u80 80)⟩,⟨(R u53 Z1032 53),(R u116 Z2649 116),Z5526,(R u53 Z1032 53)⟩,⟨Z1391,(R u57 Z3031 57),(R (R Z6328 u37 37) u80 80),Z1391⟩⟩,⟨⟨(R u65 Z71 65),Z1758,Z3776,(R (R (R Z7591 u19 19) u28 28) u37 37)⟩,⟨Z657,(R u76 Z2286 76),(R (R Z5315 u26 26) u90 90),Z657⟩,⟨Z1103,(R (R u53 (R Z2745 u37 37) 53) u61 61),Z5666,Z1103⟩,⟨Z1495,(R u116 Z3117 116),(R (R Z6716 u4 4) u80 80),Z1495⟩⟩,⟨⟨(R u71 Z331 71),(R u116 Z1860 116),Z3837,(R Z7829 u35 35)⟩,⟨(R u71 Z748 71),Z2435,(R (R Z5350 u26 26) u90 90),(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),(R u57 Z2933 57),Z5788,(R u71 Z1172 71)⟩,⟨Z1566,(R (R Z3233 u61 61) u64 64),(R Z6891 u28 28),Z1566⟩⟩,⟨⟨(R u76 Z470 76),(R u121 Z2117 121),Z3879,(R u76 Z470 76)⟩,⟨Z859,(R u121 Z2541 121),(R (R Z5402 u26 26) u90 90),Z859⟩,⟨(R u121 Z1276 121),(R u121 Z2962 121),(R (R Z5992 u4 4) u28 28),(R u121 Z1276 121)⟩,⟨Z1602,Z3373,Z6978,Z1602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1700 65),Z3708,(R Z7483 u80 80)⟩,⟨Z599,(R u43 Z2245 43),(R (R Z5195 u26 26) u90 90),Z599⟩,⟨(R (R Z1072 u69 69) u117 117),(R u116 Z2694 116),Z5549,(R (R Z1072 u69 69) u117 117)⟩,⟨Z1427,(R u121 Z3045 121),(R (R Z6410 u19 19) u28 28),Z1427⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z1762,Z3783,(R Z7627 u19 19)⟩,⟨Z685,(R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61),(R (R Z5326 u26 26) u90 90),Z685⟩,⟨Z1119,Z2825,Z5687,Z1119⟩,⟨Z1499,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z6757 u4 4) u11 11) u35 35),Z1499⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z3858,(R u71 Z363 71)⟩,⟨Z774,(R (R Z2450 u107 107) u109 109),(R (R Z5357 u26 26) u90 90),Z774⟩,⟨(R u20 Z1193 20),(R u121 Z2949 121),Z5856,(R u20 Z1193 20)⟩,⟨Z1585,Z3256,(R Z6922 u28 28),Z1585⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z2159 u41 41) u46 46),Z3883,(R u76 Z481 76)⟩,⟨Z909,(R (R Z2581 u52 52) u54 54),(R (R Z5410 u26 26) u90 90),Z909⟩,⟨(R Z1282 u90 90),(R u62 (R u57 Z2970 57) 62),(R (R Z6008 u4 4) u37 37),(R Z1282 u90 90)⟩,⟨Z1606,Z3473,Z7031,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1706,Z3716,Z7508⟩,⟨Z631,Z2253,(R (R Z5202 u26 26) u90 90),Z631⟩,⟨Z1076,(R u120 (R u116 Z2703 116) 120),Z5591,Z1076⟩,⟨Z1447,(R u121 Z3057 121),(R (R Z6544 u28 28) u35 35),Z1447⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z1813 u67 67) u107 107),Z3792,(R Z7738 u28 28)⟩,⟨(R Z699 u80 80),(R u126 Z2390 126),(R (R Z5333 u26 26) u90 90),(R Z699 u80 80)⟩,⟨Z1127,(R u120 Z2859 120),Z5693,Z1127⟩,⟨(R u126 Z1541 126),(R u126 Z3204 126),(R Z6825 u4 4),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2016 71),Z3863,(R u65 Z421 65)⟩,⟨(R u65 Z843 65),(R u40 Z2463 40),(R (R Z5375 u26 26) u90 90),(R u65 Z843 65)⟩,⟨Z1222,(R u121 Z2954 121),(R (R Z5972 u4 4) u80 80),Z1222⟩,⟨Z1591,(R Z3260 u128 128),(R (R Z6936 u28 28) u80 80),Z1591⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z2171,Z4935,(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z916 u84 84) u90 90),(R u116 Z2589 116),Z5452,(R (R Z916 u84 84) u90 90)⟩,⟨Z1373,(R u126 (R u121 Z2997 121) 126),Z6114,Z1373⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3550,Z7064,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1726,Z3738,(R Z7539 u35 35)⟩,⟨(R (R Z651 u69 69) u109 109),Z2279,Z5252,(R (R Z651 u69 69) u109 109)⟩,⟨Z1088,(R u116 (R Z2716 u84 84) 116),Z5615,Z1088⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6638 u35 35),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1817 u67 67) u107 107),Z3806,(R (R Z7751 u28 28) u35 35)⟩,⟨(R Z704 u80 80),(R u45 (R u43 Z2402 43) 45),(R (R Z5342 u26 26) u90 90),(R Z704 u80 80)⟩,⟨(R u71 Z1163 71),(R u120 (R u116 Z2905 116) 120),Z5772,(R u71 Z1163 71)⟩,⟨Z1553,(R u126 Z3208 126),(R (R (R Z6863 u4 4) u35 35) u37 37),Z1553⟩⟩,⟨⟨(R u65 Z431 65),(R u71 Z2022 71),Z3875,(R u65 Z431 65)⟩,⟨(R u65 Z851 65),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5381 u26 26) u90 90),(R u65 Z851 65)⟩,⟨(R Z1229 u84 84),(R u121 Z2958 121),(R (R Z5980 u4 4) u19 19),(R Z1229 u84 84)⟩,⟨Z1597,Z3333,Z6951,Z1597⟩⟩,⟨⟨(R u76 Z586 76),Z2185,Z4977,(R u76 Z586 76)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z2635 u19 19) u52 52),Z5502,(R (R Z968 u67 67) u84 84)⟩,⟨Z1379,(R u57 (R u43 Z3021 43) 57),(R (R Z6212 u11 11) u37 37),Z1379⟩,⟨(R (R Z1656 u80 80) u128 128),Z3591,(R Z7078 u80 80),(R (R Z1656 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u65 Z1694 65),Z3675,(R Z7303 u80 80)⟩,⟨(R (R u76 Z594 76) u80 80),Z2242,Z5046,(R (R u76 Z594 76) u80 80)⟩,⟨Z1051,Z2658,Z5530,Z1051⟩,⟨Z1392,(R u57 (R u43 Z3032 43) 57),(R Z6362 u28 28),Z1392⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z1759 u102 102),Z3778,(R (R Z7593 u19 19) u28 28)⟩,⟨Z663,(R u76 Z2287 76),(R (R Z5317 u26 26) u90 90),Z663⟩,⟨Z1105,(R u126 (R u120 Z2809 120) 126),Z5667,Z1105⟩,⟨Z1496,(R Z3120 u128 128),(R (R Z6724 u4 4) u35 35),Z1496⟩⟩,⟨⟨(R u71 Z332 71),(R u116 Z1864 116),Z3839,(R u71 Z332 71)⟩,⟨(R u71 Z749 71),Z2437,(R (R Z5351 u26 26) u90 90),(R u71 Z749 71)⟩,⟨(R u71 Z1174 71),(R u57 Z2937 57),Z5838,(R u71 Z1174 71)⟩,⟨Z1580,(R (R Z3234 u61 61) u64 64),(R Z6894 u35 35),Z1580⟩⟩,⟨⟨Z473,(R u121 Z2119 121),Z3880,Z473⟩,⟨Z864,(R u121 Z2542 121),(R (R Z5403 u26 26) u90 90),Z864⟩,⟨(R u121 Z1277 121),(R u121 Z2963 121),(R Z6000 u4 4),(R u121 Z1277 121)⟩,⟨Z1603,Z3415,Z6988,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1701 65),Z3710,(R Z7489 u19 19)⟩,⟨(R u45 Z609 45),(R u43 Z2247 43),(R (R Z5196 u26 26) u90 90),(R u45 Z609 45)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u120 (R u116 Z2697 116) 120),Z5570,(R (R Z1073 u69 69) u117 117)⟩,⟨(R u76 Z1430 76),(R u121 Z3046 121),(R (R Z6428 u19 19) u37 37),(R u76 Z1430 76)⟩⟩,⟨⟨Z285,(R Z1763 u102 102),Z3784,Z7639⟩,⟨Z687,(R (R (R u45 (R Z2319 u37 37) 45) u46 46) u61 61),(R (R Z5327 u26 26) u90 90),Z687⟩,⟨Z1121,(R u53 Z2836 53),Z5688,Z1121⟩,⟨(R u126 Z1530 126),(R u126 Z3197 126),(R (R Z6764 u4 4) u80 80),(R u126 Z1530 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3859,(R u71 Z366 71)⟩,⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z2451 u109 109),(R (R Z5358 u26 26) u90 90),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R u121 Z2951 121),Z5862,(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨Z1586,Z3257,Z6924,Z1586⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z2161 u41 41) u46 46),Z3885,(R Z491 u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2582 u52 52) u54 54),(R (R Z5411 u26 26) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1363 u19 19) u28 28),(R u62 (R u57 Z2971 57) 62),(R Z6014 u4 4),(R (R Z1363 u19 19) u28 28)⟩,⟨Z1614,Z3515,(R Z7058 u28 28),Z1614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,Z3733,Z7514⟩,⟨(R (R Z647 u69 69) u109 109),Z2254,(R (R Z5206 u26 26) u90 90),(R (R Z647 u69 69) u109 109)⟩,⟨Z1077,(R u120 (R u116 Z2704 116) 120),Z5592,Z1077⟩,⟨Z1461,(R u121 Z3059 121),(R Z6554 u28 28),Z1461⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1814 u67 67),Z3801,(R (R Z7742 u28 28) u37 37)⟩,⟨(R Z700 u80 80),(R u126 Z2393 126),(R (R Z5334 u26 26) u90 90),(R Z700 u80 80)⟩,⟨Z1128,(R u120 Z2860 120),Z5696,Z1128⟩,⟨(R u126 Z1542 126),(R u126 Z3205 126),(R (R (R Z6841 u4 4) u28 28) u35 35),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2018 71),Z3868,(R u65 Z424 65)⟩,⟨(R u65 Z845 65),(R (R Z2501 u104 104) u128 128),(R (R Z5376 u26 26) u90 90),(R u65 Z845 65)⟩,⟨(R u120 Z1223 120),(R u121 Z2955 121),(R Z5974 u4 4),(R u120 Z1223 120)⟩,⟨Z1592,(R Z3261 u128 128),(R Z6938 u80 80),Z1592⟩⟩,⟨⟨(R u76 Z580 76),Z2173,(R (R Z4940 u26 26) u90 90),(R u76 Z580 76)⟩,⟨(R (R Z964 u67 67) u84 84),(R u116 Z2590 116),Z5468,(R (R Z964 u67 67) u84 84)⟩,⟨Z1374,Z3018,Z6126,Z1374⟩,⟨Z1633,Z3574,(R (R Z7072 u28 28) u80 80),Z1633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u38 Z1729 38),Z3739,(R Z7548 u35 35)⟩,⟨Z652,(R u76 Z2281 76),Z5256,Z652⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),Z5632,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1484,(R (R Z3094 u28 28) u64 64),(R Z6664 u37 37),Z1484⟩⟩,⟨⟨(R u71 Z321 71),Z1818,Z3830,Z7791⟩,⟨(R u71 Z742 71),(R u45 Z2404 45),(R (R Z5345 u26 26) u90 90),(R u71 Z742 71)⟩,⟨(R u71 Z1167 71),(R u120 Z2908 120),Z5773,(R u71 Z1167 71)⟩,⟨Z1554,(R u126 Z3209 126),(R (R Z6865 u4 4) u35 35),Z1554⟩⟩,⟨⟨Z440,(R u71 Z2023 71),Z3876,Z440⟩,⟨(R u65 Z853 65),(R u57 Z2509 57),(R (R Z5397 u26 26) u90 90),(R u65 Z853 65)⟩,⟨Z1235,(R u121 Z2959 121),(R Z5984 u4 4),Z1235⟩,⟨Z1598,Z3337,(R Z6953 u37 37),Z1598⟩⟩,⟨⟨(R u76 Z587 76),Z2186,Z4989,(R u76 Z587 76)⟩,⟨(R Z969 u67 67),(R (R (R Z2637 u19 19) u35 35) u52 52),Z5508,(R Z969 u67 67)⟩,⟨Z1388,(R u57 Z3022 57),(R Z6218 u11 11),Z1388⟩,⟨(R (R Z1657 u80 80) u128 128),Z3614,(R (R Z7266 u11 11) u37 37),(R (R Z1657 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u65 Z1695 65),Z3677,(R Z7403 u80 80)⟩,⟨(R (R u76 Z597 76) u80 80),(R u43 Z2243 43),Z5056,(R (R u76 Z597 76) u80 80)⟩,⟨Z1054,Z2665,Z5545,Z1054⟩,⟨Z1393,(R u57 Z3033 57),Z6370,Z1393⟩⟩,⟨⟨Z247,(R Z1760 u102 102),Z3780,(R (R Z7605 u19 19) u35 35)⟩,⟨Z683,(R Z2289 u107 107),(R (R Z5320 u26 26) u90 90),Z683⟩,⟨Z1108,(R u126 (R u120 Z2813 120) 126),Z5670,Z1108⟩,⟨Z1497,(R u126 (R u121 Z3151 121) 126),(R Z6732 u4 4),Z1497⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1866 u104 104),Z3840,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z751 71),(R (R Z2448 u107 107) u109 109),(R (R Z5353 u26 26) u90 90),(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),(R u57 Z2941 57),Z5845,(R u71 Z1175 71)⟩,⟨Z1582,Z3254,Z6897,Z1582⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z2131 u107 107) u109 109),Z3881,(R u76 Z477 76)⟩,⟨(R u20 Z877 20),(R u121 Z2547 121),(R (R Z5406 u26 26) u90 90),(R u20 Z877 20)⟩,⟨(R u121 Z1279 121),(R u121 Z2964 121),(R (R Z6002 u4 4) u35 35),(R u121 Z1279 121)⟩,⟨Z1604,Z3445,(R (R Z6995 u28 28) u37 37),Z1604⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u65 Z1703 65),Z3712,(R Z7502 u28 28)⟩,⟨(R (R (R Z620 u5 5) u9 9) u15 15),(R u43 Z2248 43),(R (R Z5198 u26 26) u90 90),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u120 (R u116 Z2698 116) 120),Z5571,(R (R Z1074 u69 69) u117 117)⟩,⟨(R u76 Z1439 76),(R u121 Z3048 121),(R Z6472 u37 37),(R u76 Z1439 76)⟩⟩,⟨⟨Z287,(R Z1764 u102 102),Z3786,(R Z7714 u35 35)⟩,⟨Z695,(R (R (R u45 (R (R Z2320 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z5328 u26 26) u90 90),Z695⟩,⟨Z1124,(R u120 Z2856 120),Z5691,Z1124⟩,⟨(R u126 Z1535 126),(R u126 Z3198 126),(R (R (R Z6811 u4 4) u19 19) u35 35),(R u126 Z1535 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R u40 (R u38 Z1937 38) 40),Z3860,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z782 u8 8) u15 15),(R (R Z2453 u107 107) u109 109),(R (R Z5361 u26 26) u90 90),(R (R Z782 u8 8) u15 15)⟩,⟨(R u120 Z1212 120),(R u121 Z2952 121),Z5868,(R u120 Z1212 120)⟩,⟨Z1588,(R Z3258 u128 128),(R Z6925 u35 35),Z1588⟩⟩,⟨⟨(R u76 Z522 76),Z2164,Z3886,(R u76 Z522 76)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2585 u54 54),(R (R Z5417 u26 26) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1368,(R u126 (R u121 Z2992 121) 126),(R Z6016 u4 4),Z1368⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3531,Z7060,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u38 Z1723 38),Z3735,Z7518⟩,⟨(R (R Z649 u69 69) u109 109),Z2256,(R (R Z5207 u26 26) u90 90),(R (R Z649 u69 69) u109 109)⟩,⟨Z1079,(R u116 Z2706 116),Z5596,Z1079⟩,⟨Z1464,Z3071,(R Z6580 u37 37),Z1464⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z1815 u67 67) u107 107),Z3803,(R (R (R Z7748 u28 28) u35 35) u37 37)⟩,⟨(R Z701 u80 80),(R (R Z2396 u102 102) u109 109),(R (R Z5338 u26 26) u90 90),(R Z701 u80 80)⟩,⟨(R u71 Z1158 71),Z2868,Z5700,(R u71 Z1158 71)⟩,⟨(R u126 Z1546 126),(R u126 Z3206 126),(R (R Z6844 u4 4) u28 28),(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z427 65),(R u71 Z2019 71),Z3873,(R u65 Z427 65)⟩,⟨(R u65 Z847 65),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5377 u26 26) u90 90),(R u65 Z847 65)⟩,⟨(R u120 Z1224 120),(R u121 Z2956 121),(R Z5976 u4 4),(R u120 Z1224 120)⟩,⟨Z1594,Z3263,(R (R Z6939 u35 35) u80 80),Z1594⟩⟩,⟨⟨(R u76 Z581 76),Z2180,(R (R Z4946 u26 26) u90 90),(R u76 Z581 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R u116 Z2602 116),Z5492,(R (R Z966 u67 67) u84 84)⟩,⟨Z1375,(R u57 Z3019 57),(R (R Z6182 u11 11) u19 19),Z1375⟩,⟨Z1637,Z3579,(R Z7074 u80 80),Z1637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1746,Z3763,(R (R Z7578 u19 19) u28 28)⟩,⟨Z653,(R u76 Z2283 76),Z5275,Z653⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R u53 Z2741 53) u54 54) u61 61),Z5636,(R (R Z1101 u30 30) u54 54)⟩,⟨Z1485,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6713 u4 4),Z1485⟩⟩,⟨⟨(R u71 Z322 71),(R u40 Z1829 40),Z3833,Z7812⟩,⟨(R u71 Z745 71),(R u43 Z2407 43),(R (R Z5346 u26 26) u90 90),(R u71 Z745 71)⟩,⟨(R u71 Z1169 71),(R u120 (R u116 Z2911 116) 120),Z5777,(R u71 Z1169 71)⟩,⟨Z1557,(R (R u126 Z3210 126) u128 128),(R (R Z6866 u4 4) u35 35),Z1557⟩⟩,⟨⟨(R (R (R (R Z461 u2 2) u9 9) u12 12) u26 26),(R Z2024 u104 104),Z3877,(R (R (R (R Z461 u2 2) u9 9) u12 12) u26 26)⟩,⟨(R u65 Z854 65),(R u57 (R u53 Z2512 53) 57),(R (R Z5398 u26 26) u90 90),(R u65 Z854 65)⟩,⟨(R u57 Z1248 57),(R u121 Z2960 121),(R Z5988 u4 4),(R u57 Z1248 57)⟩,⟨Z1600,Z3339,Z6955,Z1600⟩⟩,⟨⟨(R u76 Z588 76),Z2187,Z5019,(R u76 Z588 76)⟩,⟨(R (R (R u20 (R Z992 u19 19) 20) u28 28) u52 52),(R u116 Z2645 116),Z5509,(R (R (R u20 (R Z992 u19 19) 20) u28 28) u52 52)⟩,⟨Z1389,(R u57 Z3029 57),(R Z6272 u37 37),Z1389⟩,⟨(R (R Z1658 u80 80) u128 128),Z3615,(R (R Z7297 u28 28) u80 80),(R (R Z1658 u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u65 Z1698 65),Z3707,(R (R Z7415 u19 19) u80 80)⟩,⟨(R (R u76 Z598 76) u80 80),(R u43 Z2244 43),(R (R Z5193 u26 26) u90 90),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1070 u69 69),(R u120 (R u116 Z2693 116) 120),Z5546,(R Z1070 u69 69)⟩,⟨(R u76 Z1426 76),(R u57 (R u43 Z3034 43) 57),Z6386,(R u76 Z1426 76)⟩⟩,⟨⟨(R u38 Z267 38),(R Z1761 u102 102),Z3782,(R (R Z7614 u19 19) u35 35)⟩,⟨Z684,(R (R (R u45 (R (R Z2316 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z5325 u26 26) u90 90),Z684⟩,⟨Z1114,(R u126 Z2816 126),Z5671,Z1114⟩,⟨Z1498,(R u126 (R u121 Z3157 121) 126),(R (R Z6733 u4 4) u80 80),Z1498⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z3854,(R u71 Z361 71)⟩,⟨(R Z754 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z5356 u26 26) u90 90),(R Z754 u80 80)⟩,⟨Z1182,(R (R u57 (R Z2948 u41 41) 57) u61 61),Z5852,Z1182⟩,⟨Z1583,Z3255,(R (R Z6911 u11 11) u37 37),Z1583⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z2157 u41 41) u46 46),Z3882,(R u76 Z479 76)⟩,⟨Z897,(R Z2556 u117 117),(R (R Z5407 u26 26) u90 90),Z897⟩,⟨(R u121 Z1280 121),(R u62 (R u57 Z2966 57) 62),(R (R Z6004 u4 4) u35 35),(R u121 Z1280 121)⟩,⟨Z1605,Z3470,(R Z7018 u35 35),Z1605⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1704 65),Z3713,Z7504⟩,⟨Z628,(R u43 Z2250 43),(R (R Z5201 u26 26) u90 90),Z628⟩,⟨(R (R Z1075 u69 69) u117 117),(R u116 Z2700 116),Z5588,(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z3055 121),(R (R Z6542 u28 28) u35 35),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z290,Z1792,Z3789,Z7727⟩,⟨Z696,(R u126 Z2386 126),(R (R Z5330 u26 26) u90 90),Z696⟩,⟨Z1126,(R u120 Z2857 120),Z5692,Z1126⟩,⟨(R u126 Z1536 126),(R u126 Z3199 126),(R (R Z6814 u4 4) u19 19),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R u38 (R Z1949 u37 37) 38) u46 46) u54 54),Z3861,(R u65 Z418 65)⟩,⟨(R u65 Z840 65),Z2454,(R (R Z5362 u26 26) u90 90),(R u65 Z840 65)⟩,⟨(R u120 Z1217 120),(R u121 Z2953 121),(R (R Z5962 u4 4) u11 11),(R u120 Z1217 120)⟩,⟨Z1589,(R Z3259 u128 128),Z6928,Z1589⟩⟩,⟨⟨(R u76 Z525 76),Z2167,(R (R Z4921 u26 26) u90 90),(R u76 Z525 76)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2586 u52 52) u54 54),Z5448,(R (R Z914 u84 84) u90 90)⟩,⟨Z1372,(R u126 (R u121 Z2996 121) 126),Z6046,Z1372⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3534,(R Z7061 u35 35),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u38 Z1724 38),Z3737,(R (R Z7524 u28 28) u35 35)⟩,⟨(R (R Z650 u69 69) u109 109),Z2259,Z5223,(R (R Z650 u69 69) u109 109)⟩,⟨Z1082,(R u120 (R u116 Z2709 116) 120),Z5610,Z1082⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z3092 u52 52) u64 64),(R (R Z6632 u35 35) u37 37),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z1816 u67 67) u107 107),Z3805,(R (R Z7750 u28 28) u35 35)⟩,⟨(R Z702 u80 80),Z2401,(R (R Z5340 u26 26) u90 90),(R Z702 u80 80)⟩,⟨(R u71 Z1161 71),(R Z2877 u117 117),Z5707,(R u71 Z1161 71)⟩,⟨(R Z1547 u90 90),(R u126 Z3207 126),(R (R Z6856 u4 4) u35 35),(R Z1547 u90 90)⟩⟩,⟨⟨(R u65 Z430 65),(R u71 Z2021 71),Z3874,(R u65 Z430 65)⟩,⟨(R u65 Z849 65),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5380 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R u120 Z1228 120),(R u121 Z2957 121),(R (R Z5978 u4 4) u19 19),(R u120 Z1228 120)⟩,⟨Z1595,Z3326,(R Z6942 u80 80),Z1595⟩⟩,⟨⟨(R u76 Z582 76),Z2183,(R (R Z4950 u26 26) u90 90),(R u76 Z582 76)⟩,⟨(R (R Z967 u67 67) u84 84),Z2611,Z5501,(R (R Z967 u67 67) u84 84)⟩,⟨Z1377,(R u57 Z3020 57),(R (R Z6194 u11 11) u28 28),Z1377⟩,⟨(R (R Z1655 u80 80) u128 128),Z3589,(R (R Z7075 u35 35) u80 80),(R (R Z1655 u80 80) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1752,Z3775,(R (R (R Z7590 u19 19) u28 28) u35 35)⟩,⟨Z654,(R u76 Z2284 76),Z5312,Z654⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R u53 (R Z2744 u37 37) 53) u54 54) u61 61),Z5665,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1487,(R u116 Z3106 116),(R Z6715 u4 4),Z1487⟩⟩,⟨⟨(R u71 Z330 71),(R u116 Z1854 116),Z3835,Z7816⟩,⟨(R u71 Z746 71),(R u45 (R u43 Z2413 43) 45),(R (R Z5347 u26 26) u90 90),(R u71 Z746 71)⟩,⟨(R u71 Z1171 71),(R (R u120 (R Z2928 u104 104) 120) u128 128),Z5781,(R u71 Z1171 71)⟩,⟨Z1560,(R (R Z3232 u61 61) u64 64),(R Z6884 u11 11),Z1560⟩⟩,⟨⟨(R u76 Z467 76),(R u40 (R u38 Z2041 38) 40),Z3878,(R u76 Z467 76)⟩,⟨(R u65 Z856 65),(R u57 (R u53 Z2518 53) 57),(R (R Z5401 u26 26) u90 90),(R u65 Z856 65)⟩,⟨(R u121 Z1274 121),(R u121 Z2961 121),(R (R Z5990 u4 4) u28 28),(R u121 Z1274 121)⟩,⟨Z1601,Z3341,(R Z6976 u37 37),Z1601⟩⟩,⟨⟨(R u76 Z592 76),Z2188,Z5041,(R u76 Z592 76)⟩,⟨Z1023,(R u116 Z2646 116),Z5522,Z1023⟩,⟨Z1390,(R u57 (R u43 Z3030 43) 57),(R Z6294 u80 80),Z1390⟩,⟨(R u65 Z1689 65),Z3619,(R Z7299 u80 80),(R u65 Z1689 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13905 ok13905)
