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
private def s29764 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848888949997596) (lf 155653) (lf 155653)) (node (lf 516145) (lf 9150485882748046737466) (lf 516145) (lf 516145)) (node (lf 14564368585) (lf 1103475377529241626) (lf 14564368585) (lf 14564368585)) (node (lf 3359031) (lf 6272586620770541846548) (lf 3359031) (lf 3359031))) (node (node (lf 774698310208405636) (lf 139646433181736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015911276699) (lf 1035937872303800392) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400242012121219142) (lf 1103500667102363686) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359091) (lf 8191327230915257237530) (lf 3359091) (lf 3359091))) (node (node (lf 118759605059732) (lf 12214517814) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161633475) (lf 136347495776346) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 1130534363252768862) (lf 2007267) (lf 2007267)) (node (lf 139647037456424) (lf 882806693175001126) (lf 139647037456424) (lf 139647037456424))) (node (node (lf 88255274378863047984037892) (lf 15301689444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565261) (lf 134699569905676) (lf 565261) (lf 565261)) (node (lf 1126034063100707004) (lf 8191237149027105013768) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 1008922874092453972) (lf 7969885257028256448574) (lf 1008922874092453972) (lf 1008922874092453972)))) (node (node (node (lf 1335443) (lf 1144000075715657756) (lf 1335443) (lf 1335443)) (node (lf 105564995944592) (lf 8486511182484352008250) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826911) (lf 134701583253536) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7231862348601457147924) (lf 3227975) (lf 3227975))) (node (node (lf 96766755176584) (lf 139649520484396) (lf 96766755176584) (lf 96766755176584)) (node (lf 35738356244535) (lf 1144024264971468872) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876169) (lf 1103500667370799146) (lf 1876169) (lf 1876169)) (node (lf 3391869) (lf 108863999754272) (lf 3391869) (lf 3391869))) (node (node (lf 837756402512576650) (lf 12483117114) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026930679425286276) (lf 1117019159479009382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958549) (lf 7305577260705321746440) (lf 958549) (lf 958549)) (node (lf 13422878792) (lf 8191327237512327004198) (lf 13422878792) (lf 13422878792))) (node (node (lf 100066766635142) (lf 9150422830154240180278) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371)) (lf 136348502523994))) (node (node (node (lf 13221568645) (lf 868392) (lf 13221568645) (lf 13221568645)) (node (lf 11437512780695877238806) (lf 954868679890862144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338081) (lf 1103475378200330276) (lf 6510338081) (lf 6510338081)) (node (lf 3490133) (lf 891795194289324054) (lf 3490133) (lf 3490133))) (node (node (lf 1243008891726479364) (lf 9371810775139363586092) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140200551866527) (lf 9150621005030519259220) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693613) (lf 134703329247300) (lf 7315693613) (lf 7315693613)) (node (lf 10470088732) (lf 6494019616045590200356) (lf 10470088732) (lf 10470088732))) (node (node (lf 990895282651873428) (lf 125357748158536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4899528773) (lf 137997836353544) (lf 4899528773) (lf 4899528773)) (node (lf 16712130791) (lf 891787497707929608) (lf 16712130791) (lf 16712130791)) (node (lf 17046757502) (lf 8781559999676346351658) (lf 17046757502) (lf 17046757502))) (node (node (lf 94569476931722) (lf 9371846809433940754486) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406084) (lf 1130507970007253012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 7969687071156861091852) (lf 3195149) (lf 3195149)) (lf 136348770959466))) (node (node (node (lf 1188989886728839172) (lf 116554273030184) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653869361651925142) (lf 1008911876761583680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 1103512761596231716) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 101165404782618) (lf 3391845) (lf 3391845))) (node (node (lf 10671546515) (lf 94565114265644) (lf 10671546515) (lf 10671546515)) (node (lf 869299194305118384) (lf 1144039658134208598) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941681) (lf 1130534361105285182) (lf 1941681) (lf 1941681)) (node (lf 94567328481320) (lf 7969849213937586257956) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1335331) (lf 15435874390) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 1103490769484300296) (lf 13490512009) (lf 13490512009)) (node (lf 1007723) (lf 828755799051681800) (lf 1007723) (lf 1007723)) (node (lf 1116998269764829248) (lf 909834889216999492) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 97318390292621) (lf 1144014369366818870) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 134702523662358) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326235) (lf 7305658327697637818380) (lf 3326235) (lf 3326235)) (lf 125354795368476)))) (node (node (node (node (lf 1161964990027153412) (lf 1026906483659063324) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 909355) (lf 9150539925943575281722) (lf 909355) (lf 909355)) (node (lf 16711885001) (lf 138001058578458) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 7305604288900155785236) (lf 3359035) (lf 3359035))) (node (node (lf 1187975) (lf 139646433312808) (lf 1187975) (lf 1187975)) (node (lf 9224227824150620029082) (lf 109958277054536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007335) (lf 1103512761730449446) (lf 15504007335) (lf 15504007335)) (node (lf 3506547) (lf 882795691481792544) (lf 3506547) (lf 3506547))) (node (node (lf 50029725442067) (lf 126456051843126) (lf 50029725442067) (lf 50029725442067)) (node (lf 4899512387) (lf 1026943867457142880) (lf 4899512387) (lf 4899512387)) (node (lf 2023651) (lf 6051162634893771505672) (lf 2023651) (lf 2023651)) (node (lf 837764098019508268) (lf 999900283486847014) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 125355869642914) (lf 136354877866086) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902529086) (lf 8191246156226359771144) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 9060434006) (lf 8781541999571487998020) (lf 9060434006) (lf 9060434006)))) (node (node (node (lf 1089541) (lf 94564040146984) (lf 1089541) (lf 1089541)) (node (lf 12550856883) (lf 1026922976736215098) (lf 12550856883) (lf 12550856883)) (node (lf 69825364451415) (lf 134702925594656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490121) (lf 828753600833699860) (lf 3490121) (lf 3490121))) (node (node (lf 1812127763) (lf 7379535393577343860780) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 116555346788436) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030211084363) (lf 134702523875376) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506557) (lf 999903577189629984) (lf 3506557) (lf 3506557))) (node (node (lf 15944730714125) (lf 12885606464) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 137998776573974) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 6272568599774962565128) (lf 2023543) (lf 2023543)) (node (lf 1138774) (lf 7969786166841337839658) (lf 1138774) (lf 1138774))) (node (node (lf 1035927981061849222) (lf 864791190053584950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 1103466581033435156) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907)) (lf 1026943869403299936))) (node (node (node (lf 11074183301) (lf 900822184887795752) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 9150539929242110165056) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958095064) (lf 134702523777060) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277145) (lf 7305658333195195957270) (lf 3277145) (lf 3277145))) (node (node (lf 117108525670547) (lf 9150485875051465343020) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287689374) (lf 125351037190230) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15906676909) (lf 138002266783818) (lf 15906676909) (lf 15906676909)) (node (lf 954848891969896476) (lf 7305676355290286866468) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (node (lf 4899528713) (lf 747672313188892680) (lf 4899528713) (lf 4899528713)) (node (lf 16577781943) (lf 828752500516749320) (lf 16577781943) (lf 16577781943)) (node (lf 100064886964278) (lf 7305766433879904206896) (lf 100064886964278) (lf 100064886964278))) (node (node (lf 1417261) (lf 1035927976699150390) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 1130514567077117972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195157) (lf 101164465258508) (lf 3195157) (lf 3195157)) (lf 837755296490520604))) (node (node (node (lf 1155211) (lf 116555346772008) (lf 1155211) (lf 1155211)) (node (lf 12953526455) (lf 1035933474525855808) (lf 12953526455) (lf 12953526455)) (node (lf 13134604257418382426148) (lf 1103478676869480486) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3539301) (lf 972862187813208090) (lf 3539301) (lf 3539301))) (node (node (lf 10134659209) (lf 1008900881645305900) (lf 10134659209) (lf 10134659209)) (node (lf 106115490054320) (lf 1144050653250650198) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007735) (lf 1103512763743715396) (lf 1007735) (lf 1007735)) (node (lf 100064886702120) (lf 8191246171619522560036) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 11476967587) (lf 15033172058) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 1103500665089097736) (lf 14564270217) (lf 14564270217)) (node (lf 2056379) (lf 7969759126551875895304) (lf 2056379) (lf 2056379)) (node (lf 109960223211592) (lf 909835988728627270) (lf 109960223211592) (lf 109960223211592))) (node (node (lf 103915728511117) (lf 864793388808405050) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769431) (lf 1103490770423824406) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7305703363693911605260) (lf 3244321) (lf 3244321)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335429) (lf 8486511165991677591580) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 102261695627322) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002698) (lf 1130512368456482842) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522875) (lf 765693303332274196) (lf 3522875) (lf 3522875))) (node (node (lf 1695883) (lf 116559775957036) (lf 1695883) (lf 1695883)) (node (lf 12953559227) (lf 1008916274808094792) (lf 12953559227) (lf 12953559227)) (node (lf 131407143297191) (lf 138001058709546) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 882796790993436704) (lf 3424633) (lf 3424633))) (node (node (lf 1270064574820999186) (lf 105565599039546) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 55531042054213) (lf 9371981940512506298464) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403)) (node (lf 94567328989228) (lf 7305793449980110340134) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 138001058463756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140204310388927) (lf 666609712812425228) (lf 140204310388927) (lf 140204310388927)) (node (lf 126452897726550) (lf 8191327255104513048646) (lf 126452897726550) (lf 126452897726550)))) (node (node (node (lf 4630585349) (lf 12885426216) (lf 4630585349) (lf 4630585349)) (node (lf 12550824083) (lf 1144016568390074426) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 134703730999328) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211601) (lf 7305703368091958116372) (lf 3211601) (lf 3211601))) (node (node (lf 14161191059) (lf 837764095804915756) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 1026937269984641108) (lf 106115691405495) (lf 106115691405495)) (node (lf 109412288176133265261609002) (lf 1130514568956166192) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408255) (lf 972886377069330464) (lf 3408255) (lf 3408255))) (node (node (lf 103914386186389) (lf 126456722931776) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229558448218178) (lf 1130480481410842632) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 8121147447) (lf 693629111553441800) (lf 8121147447) (lf 8121147447)) (node (lf 15033524320) (lf 909828291207708714) (lf 15033524320) (lf 15033524320))) (node (node (lf 26940786647049) (lf 7822320307239519846454) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308434414017740820) (lf 1103473178103300116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 6051225687487578062860) (lf 3383707) (lf 3383707)) (lf 1144037459715145824))) (node (node (node (lf 1122439) (lf 1116998268757737512) (lf 1122439) (lf 1122439)) (node (lf 135802102669479) (lf 105560230510656) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101296856) (lf 1130507971080994852) (lf 15101296856) (lf 15101296856)) (node (lf 3440987) (lf 7305703369191469744150) (lf 3440987) (lf 3440987))) (node (node (lf 954848892909928580) (lf 954857686116761644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 139646433181782) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114718439) (lf 134706147819630) (lf 17114718439) (lf 17114718439)) (node (lf 85771235835932) (lf 828759099465662500) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1103478674856214536) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307161204) (lf 828753600028393480) (lf 206716307161204) (lf 206716307161204)) (node (lf 1144014369970962486) (lf 7969885249331675054128) (lf 1144014369970962486) (lf 1144014369970962486))) (node (node (lf 59926403964941) (lf 1144014369366687798) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 137998775877654) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 972854491231813644) (lf 3211543) (lf 3211543)) (lf 774704903854850076))) (node (node (node (lf 1155085) (lf 123151745466408) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 954873077937373256) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789637) (lf 101166210834470) (lf 15369789637) (lf 15369789637)) (node (lf 3457383) (lf 828753601236353050) (lf 3457383) (lf 3457383))) (node (node (lf 14563860617) (lf 9371972904725949218860) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 1117015860944044122) (lf 5033746499) (lf 5033746499)) (node (lf 1007715) (lf 1130525565549002822) (lf 1007715) (lf 1007715)) (node (lf 116557292929064) (lf 7305676356389798494246) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 12013854883) (lf 16643981402) (lf 12013854883) (lf 12013854883)) (node (lf 13826089098) (lf 1103512759717183496) (lf 13826089098) (lf 13826089098)) (node (lf 2056413) (lf 7969786148149640167432) (lf 2056413) (lf 2056413)) (node (lf 1026930675532202056) (lf 972888582535184458) (lf 1026930675532202056) (lf 1026930675532202056))) (node (node (lf 6936768500368374268044) (lf 864793390150582330) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426865737) (lf 1130525562327777302) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407)) (lf 9371783744745506291740)))) (node (node (node (node (lf 1597575) (lf 1026906484061798428) (lf 1597575) (lf 1597575)) (node (lf 106114751766673) (lf 1035930175722438714) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305045) (lf 1130525562596212762) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 891794094777696276) (lf 3440961) (lf 3440961))) (node (node (lf 927828394321723526) (lf 125355869110316) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953559197) (lf 9150611991234194735176) (lf 12953559197) (lf 12953559197)) (node (lf 2040039) (lf 1130512369530224682) (lf 2040039) (lf 2040039)) (node (lf 3539321) (lf 909820588183601184) (lf 3539321) (lf 3539321))) (node (node (lf 6862900449933387776138) (lf 12482986042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377215173) (lf 9371981942711529554020) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728691) (lf 6124985639985762959368) (lf 1728691) (lf 1728691)) (node (lf 12214951990) (lf 7969885243834116915238) (lf 12214951990) (lf 12214951990))) (node (node (lf 56628540137507) (lf 837769592289312822) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839167571) (lf 1103492968776024076) (lf 5839167571) (lf 5839167571)) (node (lf 1148555360443678910) (lf 6493920523659648335884) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 136348770959446))) (node (node (node (lf 4630683653) (lf 737320) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 8265042170506912530496) (lf 34638307581975) (lf 34638307581975)) (node (lf 139652943691934) (lf 138003608223776) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375445) (lf 8781541973183208931348) (lf 3375445) (lf 3375445))) (node (node (lf 14161240211) (lf 8265006130714777223212) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 9150593983432754987092) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315742821) (lf 1130525564072607792) (lf 7315742821) (lf 7315742821)) (node (lf 3539327) (lf 828753601907441700) (lf 3539327) (lf 3539327))) (node (node (lf 103914386137229) (lf 116561655005256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035937878814244998) (lf 1130485978969063432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798679) (lf 765686706262507528) (lf 7986798679) (lf 7986798679)) (node (lf 1106026) (lf 7453376411968333201450) (lf 1106026) (lf 1106026))) (node (node (lf 7181017131) (lf 8412616117599299239990) (lf 7181017131) (lf 7181017131)) (node (lf 121510599237829) (lf 1130500273425743892) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 828747003226963980) (lf 3260681) (lf 3260681)) (lf 1144039659006836836))) (node (node (node (lf 1122313) (lf 109958276907048) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 1116998268757950528) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024035) (lf 1130514568150859812) (lf 6913024035) (lf 6913024035)) (node (lf 3440993) (lf 8191327228716233981974) (lf 3440993) (lf 3440993))) (node (node (lf 152837887811602) (lf 1116987273641639980) (lf 152837887811602) (lf 152837887811602)) (node (lf 106115691421881) (lf 1144037459110920278) (lf 106115691421881) (lf 106115691421881)) (node (lf 139654017630414) (lf 1130514569895690302) (lf 139654017630414) (lf 139654017630414)) (node (lf 85771235967004) (lf 882806693040783396) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 158333969637404) (lf 139652204838996) (lf 158333969637404) (lf 158333969637404)) (node (lf 13490512069) (lf 1103486371437723656) (lf 13490512069) (lf 13490512069)) (node (lf 16711884985) (lf 7969741112153366380552) (lf 16711884985) (lf 16711884985)) (node (lf 900825487650652224) (lf 972881985465417790) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 11068532857727317475340) (lf 1026920777712959542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 1130494776001740822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 7453223273088327909388) (lf 3326231) (lf 3326231)) (lf 105563585773596))) (node (node (node (lf 95118293082253) (lf 139646433148968) (lf 95118293082253) (lf 95118293082253)) (node (lf 11585104751532957909034) (lf 9371900862525073948744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074083391570215076) (lf 1103490771497566246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441003) (lf 7453250302382673575962) (lf 3441003) (lf 3441003))) (node (node (lf 14564139157) (lf 102266795671606) (lf 14564139157) (lf 14564139157)) (node (lf 15235326147) (lf 1117018059967332442) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987)) (node (lf 125353654517800) (lf 7305703377987562766374) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 8338730055520019054755) (lf 15033253984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 893003) (lf 1103464381473275916) (lf 893003) (lf 893003)) (node (lf 2007229) (lf 1071957875511640072) (lf 2007229) (lf 2007229)) (node (lf 1144024265575612488) (lf 1071975470918910040) (lf 1144024265575612488) (lf 1144024265575612488))) (node (node (lf 8707709974640019669132) (lf 8265042167208377647162) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691900407449987498056) (lf 137999044313114) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3522857) (lf 8191327223218675843084) (lf 3522857) (lf 3522857)) (lf 900805693421453340))))) (node (node (node (node (node (lf 286725) (lf 9150539909450900865052) (lf 286725) (lf 286725)) (node (lf 909361) (lf 9371846811632964010042) (lf 909361) (lf 909361)) (node (lf 16711885013) (lf 1130496975293464602) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 828747003763834900) (lf 3408183) (lf 3408183))) (node (node (lf 774704907479523466) (lf 1026943867054456872) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015911211163) (lf 1144024264971305032) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219110) (lf 1130522264866586662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 747687700647411744) (lf 3391859) (lf 3391859))) (node (node (lf 118759605059720) (lf 12214550582) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235375299) (lf 139646433312858) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 5460866824533992112136) (lf 2007251) (lf 2007251)) (node (lf 11543830572) (lf 891813892429758502) (lf 11543830572) (lf 11543830572))) (node (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254454881517580) (lf 137998104789004) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2089087) (lf 8781532959386884407304) (lf 2089087) (lf 2089087)) (node (lf 1026937272333533268) (lf 8191327250706466537534) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 1597587) (lf 9372062967922403770396) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1008908578226700346) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 138000118136864) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743))) (node (node (lf 1204243) (lf 7379517379178834346028) (lf 1204243) (lf 1204243)) (node (lf 4362592315) (lf 9372062992111659581512) (lf 4362592315) (lf 4362592315)) (node (lf 16711983305) (lf 1130525563669954602) (lf 16711983305) (lf 16711983305)) (node (lf 3416479) (lf 118759604551712) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1144040757645885542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040053) (lf 7969660047360073564168) (lf 2040053) (lf 2040053)) (node (lf 14228185172) (lf 828759099868315690) (lf 14228185172) (lf 14228185172))) (node (node (lf 126455045701766) (lf 7379562420672666271798) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916691) (lf 1103512759985618956) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075)) (lf 136348770959450))) (node (node (node (lf 10000375941) (lf 16643981352) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503480342) (lf 954868680159297600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288929) (lf 1130496975964553252) (lf 6510288929) (lf 6510288929)) (node (lf 3359063) (lf 999881586956828694) (lf 3359063) (lf 3359063))) (node (node (lf 10182981046450943836164) (lf 900814489514475564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200551833759) (lf 1117009263874359380) (lf 140200551833759) (lf 140200551833759)) (node (lf 892973) (lf 134703463465030) (lf 892973) (lf 892973)) (node (lf 10470121500) (lf 828755800930730020) (lf 10470121500) (lf 10470121500))) (node (node (lf 990895282651873420) (lf 126457259802696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964805) (lf 1103472077786349576) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130743) (lf 972852292208558088) (lf 16712130743) (lf 16712130743)) (node (lf 837769595577647158) (lf 855785096081817648) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 102266125508746) (lf 8486457137089800208438) (lf 102266125508746) (lf 102266125508746)) (node (lf 9003002018649834406036) (lf 1103489670777962516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 738667307118886924) (lf 3244301) (lf 3244301)) (lf 139647305891946))) (node (node (node (lf 145140367032329) (lf 1008922871206674472) (lf 145140367032329) (lf 145140367032329)) (node (lf 9076626847213796245654) (lf 9150593972437638709312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 1130534359360454692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 855768595756744730) (lf 3424613) (lf 3424613))) (node (node (lf 12282159251) (lf 1116987273641672748) (lf 12282159251) (lf 12282159251)) (node (lf 106115624304824) (lf 1117019159478976598) (lf 106115624304824) (lf 106115624304824)) (node (lf 15973843120) (lf 1103490773510832196) (lf 15973843120) (lf 15973843120)) (node (lf 1105960) (lf 7305793448880598712356) (lf 1105960) (lf 1105960))) (node (node (lf 2617548835) (lf 868438) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1130512367248523272) (lf 14564270277) (lf 14564270277)) (node (lf 1007707) (lf 7010528434717234380808) (lf 1007707) (lf 1007707)) (node (lf 1144019867529101376) (lf 972885284000301124) (lf 1144019867529101376) (lf 1144019867529101376))) (node (node (lf 95119232770189) (lf 9372062982216054931510) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 1103486372377247766) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845)) (lf 10469851164)))) (node (node (node (node (lf 1106053) (lf 1035913683048022044) (lf 1106053) (lf 1106053)) (node (lf 516135) (lf 9371900854828492554298) (lf 516135) (lf 516135)) (node (lf 1117015867454554312) (lf 1103486372645683226) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391803) (lf 7969687075554907602964) (lf 3391803) (lf 3391803))) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (node (lf 9224227824150619963546) (lf 1117002666804461640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 891802890870751264) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 12214681654) (lf 50031738724379) (lf 50031738724379)) (node (lf 6778560579) (lf 9150612004428334268512) (lf 6778560579) (lf 6778560579)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635)) (node (lf 94567328858156) (lf 1071957877524906022) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 1026915284114751620) (lf 139653412798566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 1130496974353940492) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544902398014) (lf 8191327221019652587528) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 123154362794070) (lf 8191327254005001420868) (lf 123154362794070) (lf 123154362794070)))) (node (node (node (lf 872488965) (lf 1144008871808172072) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 9371972912422530613306) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862863) (lf 138001460477984) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457357) (lf 7305658332095684329492) (lf 3457357) (lf 3457357))) (node (node (lf 10134659219) (lf 837764094731173932) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 1117009263874195540) (lf 4228341815) (lf 4228341815)) (node (lf 61030076801099) (lf 1130507971886301232) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 891820483057057824) (lf 3539325) (lf 3539325))) (node (node (lf 18143888187405) (lf 12885639232) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 137999716098084) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523817079) (lf 7231799291609604079624) (lf 8523817079) (lf 8523817079)) (node (lf 1106010) (lf 855785095679164458) (lf 1106010) (lf 1106010))) (node (node (lf 26940786663461) (lf 8412580088802280210486) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308436063486623812) (lf 1130488178797658132) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251)) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 954865381221548072) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 9371900858127027437632) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095064) (lf 101166076616740) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342681) (lf 7969741119849947774998) (lf 3342681) (lf 3342681))) (node (node (lf 10537312389) (lf 954857684774584364) (lf 10537312389) (lf 10537312389)) (node (lf 1144019871287656606) (lf 126450683035734) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1957999) (lf 134704671424600) (lf 1957999) (lf 1957999)) (node (lf 954848892238331932) (lf 7453250307880231714852) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 12819095707) (lf 14227783764) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144050661371723958) (lf 7231862342004387381256) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 100064886997046) (lf 7305793455477668479024) (lf 100064886997046) (lf 100064886997046))) (node (node (lf 26941055131685) (lf 1116992771199778870) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 1103500665894404116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 855760899175350284) (lf 3227925) (lf 3227925)) (lf 1008892084880736284))) (node (node (node (lf 1269899) (lf 1117009263874179112) (lf 1269899) (lf 1269899)) (node (lf 136902151184567) (lf 9371981922920320254016) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134604253569890156580) (lf 1130500274633703462) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359079) (lf 6272631660065350516762) (lf 3359079) (lf 3359079))) (node (node (lf 12416376981) (lf 9150593961442522431532) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 1026943867054456922) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 1130514570432561222) (lf 974947) (lf 974947)) (node (lf 102263909990440) (lf 8781541981979301953572) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 12013838499) (lf 15301640282) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 1130522262853320712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007725) (lf 828759097586614280) (lf 1007725) (lf 1007725)) (node (lf 1008916276754251848) (lf 972886383511928902) (lf 1008916276754251848) (lf 1008916276754251848))) (node (node (lf 130304007577741) (lf 864793389076840506) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 7969786150348663422988) (lf 3277089) (lf 3277089)) (lf 7379535384781250838556)))) (node (node (node (node (lf 1597573) (lf 9150593952646429409308) (lf 1597573) (lf 1597573)) (node (lf 4362477609) (lf 1116994970223034426) (lf 4362477609) (lf 4362477609)) (node (lf 12765696389844703002650) (lf 1130514567479771162) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 101165002129428) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 11543429164) (lf 1302663) (lf 1302663)) (node (lf 12685107373) (lf 9150593976835685220424) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 891803990382395424) (lf 3449251) (lf 3449251))) (node (node (lf 1270064576834265106) (lf 109963645616186) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 6778691653) (lf 1117015860944126048) (lf 6778691653) (lf 6778691653)) (node (lf 2056371) (lf 5682263782215928414216) (lf 2056371) (lf 2056371)) (node (lf 1116987274916986924) (lf 7969876236634862157862) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 3691323431) (lf 7379535399074901999670) (lf 3691323431) (lf 3691323431)) (node (lf 794697) (lf 1130507969470382092) (lf 794697) (lf 794697)) (node (lf 140204310257855) (lf 6051198665889813790732) (lf 140204310257855) (lf 140204310257855)) (node (lf 126453166162006) (lf 8191327257303536304202) (lf 126453166162006) (lf 126453166162006)))) (node (node (node (lf 1409392645) (lf 13422362664) (lf 1409392645) (lf 1409392645)) (node (lf 837769598262853778) (lf 9372062984415078187066) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139653010940062) (lf 138002265882656) (lf 139653010940062) (lf 139653010940062)) (node (lf 3244369) (lf 7305793440084505690132) (lf 3244369) (lf 3244369))) (node (node (lf 10403111059) (lf 7379562415175108132908) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405471) (lf 116555346821204) (lf 106115691405471) (lf 106115691405471)) (node (lf 109412288167125515646877738) (lf 1103500667773452336) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441023) (lf 999907975236206624) (lf 3441023) (lf 3441023))) (node (node (lf 121506572230805) (lf 12885770304) (lf 121506572230805) (lf 121506572230805)) (node (lf 113812943986883) (lf 666607519493423112) (lf 113812943986883) (lf 113812943986883)) (node (lf 8523800679) (lf 6272586614173472079880) (lf 8523800679) (lf 8523800679)) (node (lf 15301927012) (lf 999900283755282474) (lf 15301927012) (lf 15301927012))) (node (node (lf 1333091880732508196) (lf 900819986804178998) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119311307530437) (lf 1130494775867523092) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761)) (lf 1144037459983581280))) (node (node (node (lf 1237127) (lf 954873077803057192) (lf 1237127) (lf 1237127)) (node (lf 135802102669463) (lf 1144019866924793920) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913040483) (lf 1103489671851704356) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 7305793441184017317910) (lf 3473755) (lf 3473755))) (node (node (lf 1237015) (lf 9150539918246993887276) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 1026943867054456918) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911055) (lf 138004682702958) (lf 16040911055) (lf 16040911055)) (node (lf 1008892087498440732) (lf 7231916400593078714404) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (node (lf 5973286921) (lf 1130500272620437512) (lf 5973286921) (lf 5973286921)) (node (lf 1693419988264583256) (lf 7010510420318724866056) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1008908580441292858) (lf 7969903263730184568880) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 26941055082509) (lf 8412724203990356328502) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927)) (lf 774704904928591900))) (node (node (node (lf 3020136461) (lf 125351037157416) (lf 3020136461) (lf 3020136461)) (node (lf 1531963) (lf 8265096218100487585864) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 138001058676774) (lf 15369789605) (lf 15369789605)) (node (lf 3539303) (lf 7453232287984164061210) (lf 3539303) (lf 3539303))) (node (node (lf 14564139159) (lf 1116987273641803820) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 1144037459110920282) (lf 13356277955) (lf 13356277955)) (node (lf 1007699) (lf 1130522267282505802) (lf 1007699) (lf 1007699)) (node (lf 9060401192) (lf 7453250308979743342630) (lf 9060401192) (lf 9060401192))) (node (node (lf 15235080355) (lf 17046683738) (lf 15235080355) (lf 15235080355)) (node (lf 13624688778) (lf 1130534357481406472) (lf 13624688778) (lf 13624688778)) (node (lf 2056381) (lf 882806691161735176) (lf 2056381) (lf 2056381)) (node (lf 1035937874518523976) (lf 999910180299456586) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 8707709976289488486564) (lf 7822320309438543102010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 1103512760656707606) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 972878683977744396) (lf 3260711) (lf 3260711)) (lf 864776896402423836)))) (node (node (node (node (lf 1204363) (lf 9150611967044938924060) (lf 1204363) (lf 1204363)) (node (lf 12953460909) (lf 102261695660090) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 1130534358689366042) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 972858889278324756) (lf 3522881) (lf 3522881))) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 9371972920119112007752) (lf 12684992669) (lf 12684992669)) (node (lf 1892553) (lf 909820591069544490) (lf 1892553) (lf 1892553)) (node (lf 3187075) (lf 972870983906312224) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 123157785346106) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1117018059967381604) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224480056518695862450) (lf 6493920521460625080328) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 12483354682) (lf 8191246172719034187814) (lf 12483354682) (lf 12483354682))) (node (node (lf 6912663591) (lf 8412553067204515938358) (lf 6912663591) (lf 6912663591)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443547838) (lf 828743704692031500) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139647037456470))) (node (node (node (lf 9463472261) (lf 15033172008) (lf 9463472261) (lf 9463472261)) (node (lf 11437260579116744491030) (lf 8412616123096857378880) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 138004682096672) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 693636808134836246) (lf 3391829) (lf 3391829))) (node (node (lf 7748434236364146507923) (lf 8412580083304722071596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 9371954912317672259668) (lf 140200686117023) (lf 140200686117023)) (node (lf 893035) (lf 1130534360165761072) (lf 893035) (lf 893035)) (node (lf 85771235426332) (lf 7305658340891777351716) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 121506572181645) (lf 13422477384) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177416278150) (lf 1103466580228128776) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7986798647) (lf 792708304429383688) (lf 7986798647) (lf 7986798647)) (node (lf 1138794) (lf 8781541985277836836906) (lf 1138794) (lf 1138794))) (node (node (lf 58827831877675) (lf 8486403093894271664182) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 134702523645972) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 7010456379322219577356) (lf 3293449) (lf 3293449)) (lf 126453166194790))) (node (node (node (lf 145138219294724) (lf 1117002666804314152) (lf 145138219294724) (lf 145138219294724)) (node (lf 135801968320663) (lf 1144019866924826688) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504023779) (lf 1103500666968145956) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 738675003700281370) (lf 3490145) (lf 3490145))) (node (node (lf 1252047979033059346) (lf 1008900880974168108) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115691421873) (lf 1035953265466703958) (lf 106115691421873) (lf 106115691421873)) (node (lf 1958125) (lf 1103500668712976446) (lf 1958125) (lf 1958125)) (node (lf 1116978478555529244) (lf 891813892295540772) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 158336117121052) (lf 737366) (lf 158336117121052) (lf 158336117121052)) (node (lf 110514274869385) (lf 1130507969201946632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1121531563521802424) (lf 8191102041038283653128) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 105562176667712) (lf 999903583229689918) (lf 105562176667712) (lf 105562176667712))) (node (node (lf 11068532859376786243596) (lf 9371972910223507357750) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151126) (lf 1103475377260806166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 7969732107153134878732) (lf 3162395) (lf 3162395)) (lf 109961632350236))) (node (node (node (lf 95118293049477) (lf 123151745499176) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104751532957909018) (lf 109957203279944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 7969759136447480545306) (lf 3457387) (lf 3457387))) (node (node (lf 14564139145) (lf 105565330604086) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 1144039658134208602) (lf 13624729795) (lf 13624729795)) (node (lf 111830139851395718072385586) (lf 1103503968992739416) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 126452897726504) (lf 7453277330577507614758) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 614413) (lf 1130485979237498892) (lf 614413) (lf 614413)) (node (lf 1941725) (lf 7969849198544423469064) (lf 1941725) (lf 1941725)) (node (lf 116557292945492) (lf 1071978769453793374) (lf 116557292945492) (lf 116557292945492))) (node (node (lf 8707709976289488437388) (lf 8412616119798322495546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709622493385) (lf 1103472078994309146) (lf 123709622493385) (lf 123709622493385)) (node (lf 3457325) (lf 5682272796012252938260) (lf 3457325) (lf 3457325)) (lf 8265042150715703230492))))) (node (node (node (node (node (lf 548869) (lf 1116978477548617756) (lf 548869) (lf 548869)) (node (lf 352295) (lf 8412670162993851039802) (lf 352295) (lf 352295)) (node (lf 15101272265) (lf 1130500273828397082) (lf 15101272265) (lf 15101272265)) (node (lf 3424567) (lf 7010456383720266088468) (lf 3424567) (lf 3424567))) (node (node (lf 774704907278172292) (lf 1117015860944044072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816351084699) (lf 1008916274136957000) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400238163494748198) (lf 1103503965637296166) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424627) (lf 765702099425329184) (lf 3424627) (lf 3424627))) (node (node (lf 118759605043336) (lf 123157516910646) (lf 118759605043336) (lf 118759605043336)) (node (lf 8338874188302428700867) (lf 1144050653250650202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 5682227753418909384712) (lf 2007219) (lf 2007219)) (node (lf 11543863340) (lf 909828290939273254) (lf 11543863340) (lf 11543863340))) (node (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 69826438225983) (lf 7453376393276635529224) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035944471588290644) (lf 7969885260326791331908) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 1597603) (lf 954857684640038952) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 138000520839200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 7969732111551181389844) (lf 3342663) (lf 3342663))) (node (node (lf 1543675923) (lf 7822239236948668891180) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 116554273046612) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040009) (lf 1103512761998884906) (lf 2040009) (lf 2040009)) (node (lf 3441021) (lf 891817184522125344) (lf 3441021) (lf 3441021))) (node (node (lf 18143888236565) (lf 109964048269376) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 9372063008604333998182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 8191020976244990836744) (lf 2007269) (lf 2007269)) (node (lf 14228217940) (lf 7305703380186586021930) (lf 14228217940) (lf 14228217940))) (node (node (lf 1035927981061849222) (lf 7822284278442500816950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 116562394103954) (lf 1130534357749841932) (lf 116562394103954) (lf 116562394103954)) (node (lf 3195139) (lf 7969660049559096819724) (lf 3195139) (lf 3195139)) (lf 139647037456474))) (node (node (node (lf 11074117765) (lf 17046683688) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 8265096213702441074752) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315872) (lf 1103478676735262756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 6272631657866327261206) (lf 3424599) (lf 3424599))) (node (node (lf 10537312403) (lf 8412616112101741101100) (lf 10537312403) (lf 10537312403)) (node (lf 864796144299327646) (lf 9372062998708729348180) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1941733) (lf 138001998348358) (lf 1941733) (lf 1941733)) (node (lf 819740903416971292) (lf 7010528450110397169700) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 8117414155484147122316) (lf 13422641224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783975) (lf 6272631650169745866760) (lf 17114783975) (lf 17114783975)) (node (lf 900819990092513334) (lf 891813893100847152) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 837764100167843978) (lf 9371900852629469298742) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9002984002601856041108) (lf 1103490770289606676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 747674506507845644) (lf 3260685) (lf 3260685)) (lf 1144050653854679160))) (node (node (node (lf 13490069641) (lf 1026937269984591912) (lf 13490069641) (lf 13490069641)) (node (lf 9076653869361651826838) (lf 1026926275271098432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 1103475378334548006) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 882790193923620890) (lf 3457381) (lf 3457381))) (node (node (lf 12282224791) (lf 1144008871808548908) (lf 12282224791) (lf 12282224791)) (node (lf 106115624304816) (lf 1144040757645852758) (lf 106115624304816) (lf 106115624304816)) (node (lf 974965) (lf 1103492972534120516) (lf 974965) (lf 974965)) (node (lf 1138728) (lf 7969876235535350530084) (lf 1138728) (lf 1138728))) (node (node (lf 2885984291) (lf 16643981398) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1103492968507588616) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007675) (lf 7305676339897124077576) (lf 1007675) (lf 1007675)) (node (lf 109960223178824) (lf 999906881764573252) (lf 109960223178824) (lf 109960223178824))) (node (node (lf 103915728511141) (lf 7379562422871689527354) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426882133) (lf 1130507970141470742) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785)) (lf 136349911810076)))) (node (node (node (node (lf 1138821) (lf 85769021243420) (lf 1138821) (lf 1138821)) (node (lf 909351) (lf 102260621885498) (lf 909351) (lf 909351)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 738671705165398036) (lf 3440955) (lf 3440955))) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 9224218816401005428890) (lf 1144024264971337800) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16040911015) (lf 1130500274902138922) (lf 16040911015) (lf 16040911015)) (node (lf 3375481) (lf 792724797103849504) (lf 3375481) (lf 3375481))) (node (node (lf 50031738707987) (lf 136351656640566) (lf 50031738707987) (lf 50031738707987)) (node (lf 5704851525) (lf 9371972933313251541088) (lf 5704851525) (lf 5704851525)) (node (lf 2023603) (lf 6493884492663606050824) (lf 2023603) (lf 2023603)) (node (lf 1008900883859898412) (lf 7305766428382346068006) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 125355399856260) (lf 16643981418) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 1130500272888872972) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544365527102) (lf 5534689831825006821388) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 123154631229526) (lf 8781650085962545086532) (lf 123154631229526) (lf 123154631229526)))) (node (node (node (lf 1409359877) (lf 12214255656) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 9371981919621785370682) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862815) (lf 134703328296992) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490125) (lf 7453250299084138692628) (lf 3490125) (lf 3490125))) (node (node (lf 10403094675) (lf 8264979109117012951084) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 1144030862041071700) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076604459) (lf 1103490772168654896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 972885277557686304) (lf 3359103) (lf 3359103))) (node (node (lf 1279038238836817932) (lf 123158187999296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687883331) (lf 134704670924888) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147495) (lf 7305586267904576503816) (lf 8121147495) (lf 8121147495)) (node (lf 1138778) (lf 882806693443436586) (lf 1138778) (lf 1138778))) (node (node (lf 22542605918217) (lf 8486367065097252634678) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486623764) (lf 137998641659924) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795)) (lf 123154631311456))) (node (node (node (lf 13221798021) (lf 102260353220648) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 105559156768832) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101313244) (lf 138001058660388) (lf 15101313244) (lf 15101313244)) (node (lf 3359067) (lf 8191102048734865047574) (lf 3359067) (lf 3359067))) (node (node (lf 14295474325) (lf 954857685043019820) (lf 14295474325) (lf 14295474325)) (node (lf 1144019321196298398) (lf 7114276950) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69826438324327) (lf 134705074077790) (lf 69826438324327) (lf 69826438324327)) (node (lf 85770967367708) (lf 7969759141945038684196) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 14966579355) (lf 14227816532) (lf 14966579355) (lf 14966579355)) (node (lf 5973286981) (lf 1103475376321282056) (lf 5973286981) (lf 5973286981)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929)) (node (lf 1026920779927552054) (lf 7969876242132420296752) (lf 1026920779927552054) (lf 1026920779927552054))) (node (node (lf 26941055131661) (lf 1144014369366655030) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1130488178931875862) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 882782497342226444) (lf 3277077) (lf 3277077)) (lf 1116978477548240924))) (node (node (node (lf 1400971) (lf 1144030862041055272) (lf 1400971) (lf 1400971)) (node (lf 16711622839) (lf 1116998268758081600) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076771388835266596) (lf 101166210785318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408231) (lf 6493992588950267789338) (lf 3408231) (lf 3408231))) (node (node (lf 14563860629) (lf 1026915280154820652) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 1035951066443415642) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 1103500669249847366) (lf 974931) (lf 974931)) (node (lf 109960223064104) (lf 8191327236412815376420) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 15235063971) (lf 15435874394) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103503963624030216) (lf 1663051) (lf 1663051)) (node (lf 208915397509228) (lf 7231916385199915925512) (lf 208915397509228) (lf 208915397509228)) (node (lf 1008916277022687304) (lf 999907981276201030) (lf 1008916277022687304) (lf 1008916277022687304))) (node (node (lf 103915460010125) (lf 8412580091001303466042) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287332425) (lf 1103500666028621846) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 882806691430170636) (lf 3326241) (lf 3326241)) (lf 837755298638151708)))) (node (node (node (node (lf 1204359) (lf 9371954881531346681884) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 1144016568389910586) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844702937114) (lf 1103500666297057306) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375425) (lf 855765297221861396) (lf 3375425) (lf 3375425))) (node (node (lf 1695879) (lf 11543461932) (lf 1695879) (lf 1695879)) (node (lf 12685107357) (lf 9371954905720602493000) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 1130511270018580522) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 972868784883023904) (lf 3473785) (lf 3473785))) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853827) (lf 1144037459111002208) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859795) (lf 666607513789169672) (lf 1859795) (lf 1859795)) (node (lf 1144008872681259052) (lf 8191237165519779430438) (lf 1144008872681259052) (lf 1144008872681259052))) (node (node (lf 6912548903) (lf 7822257256844736544822) (lf 6912548903) (lf 6912548903)) (node (lf 22549364808) (lf 1103489670241091596) (lf 22549364808) (lf 22549364808)) (node (lf 140203773386943) (lf 6124985642184786214924) (lf 140203773386943) (lf 140203773386943)) (node (lf 9329000534) (lf 8781650096957661364312) (lf 9329000534) (lf 9329000534)))) (node (node (node (lf 2483134469) (lf 14227767336) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 1144037465621381278) (lf 134704670638112) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260753) (lf 7453367392674450538516) (lf 3260753) (lf 3260753))) (node (node (lf 12013723795) (lf 864785692227010604) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 1117009263874228308) (lf 140200686117051) (lf 140200686117051)) (node (lf 109412288176132714901618730) (lf 1130522265537675312) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473791) (lf 999917870841004064) (lf 3473791) (lf 3473791))) (node (node (lf 103914386186381) (lf 136352327729216) (lf 103914386186381) (lf 103914386186381)) (node (lf 927851487757353094) (lf 1103463281693196296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523800663) (lf 738665108095631368) (lf 8523800663) (lf 8523800663)) (node (lf 15301959780) (lf 7453340383171314171946) (lf 15301959780) (lf 15301959780))) (node (node (lf 1333091880732491784) (lf 900819987072614454) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510330785989) (lf 1103475377126588436) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529)) (lf 1035953267949748324))) (node (node (node (lf 1368199) (lf 1008916274136809512) (lf 1368199) (lf 1368199)) (node (lf 105015642841239) (lf 1008911876090445888) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 1103490771363348516) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 7453367393773962166294) (lf 3490139) (lf 3490139))) (node (node (lf 47832446984211) (lf 94564040491052) (lf 47832446984211) (lf 47832446984211)) (node (lf 175926223028256) (lf 123152416637014) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114718415) (lf 1130511271360757822) (lf 17114718415) (lf 17114718415)) (node (lf 1026906486276390940) (lf 7305703376888051138596) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 999903581552459926) (lf 14227947604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101460469257547055112) (lf 134702523547656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 206716307144792) (lf 7231871349203642138632) (lf 206716307144792) (lf 206716307144792)) (node (lf 102263910383674) (lf 8191327243009885143088) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 59926403915789) (lf 9150593966940080570422) (lf 59926403915789) (lf 59926403915789)) (node (lf 65427317907479) (lf 1130493676490096662) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277079) (lf 7231862344203410636812) (lf 3277079) (lf 3277079)) (lf 9150359765465805717532))) (node (node (node (lf 1206988891270258692) (lf 7114244136) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 34638576050203) (lf 8412670170690432434248) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 1130507971215212582) (lf 15906676901) (lf 15906676901)) (node (lf 3359083) (lf 6494019610548032061466) (lf 3359083) (lf 3359083))) (node (node (lf 12416360585) (lf 1144008871808679980) (lf 12416360585) (lf 12416360585)) (node (lf 13624713411) (lf 1035953265466703962) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091)) (node (lf 9328869416) (lf 7969759143044550311974) (lf 9328869416) (lf 9328869416))) (node (node (lf 12013887651) (lf 125359358771296) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 1103463281961631756) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007277) (lf 891813890416492552) (lf 2007277) (lf 2007277)) (node (lf 1117002667811340360) (lf 1071967774337515594) (lf 1117002667811340360) (lf 1117002667811340360))) (node (node (lf 8707655931444491223180) (lf 900822185827434554) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691792317210438565960) (lf 1130534358420930582) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309863) (lf 7305793435686459179020) (lf 3309863) (lf 3309863)) (lf 864776897476165660)))) (node (node (node (node (lf 1335435) (lf 9371972895929856196636) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 1116994970223067194) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 134701180551200) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 6125057704176870785044) (lf 3547567) (lf 3547567))) (node (node (lf 11879456909) (lf 11543593004) (lf 11879456909) (lf 11879456909)) (node (lf 864795044787617948) (lf 9150620998433449492552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16711999689) (lf 909820591472197674) (lf 16711999689) (lf 16711999689)) (node (lf 3219847) (lf 891809487940616224) (lf 3219847) (lf 3219847))) (node (node (lf 837756402579759242) (lf 125356808634426) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1026937276696404162) (lf 1144039658134257764) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 991349) (lf 7010429355525432049672) (lf 991349) (lf 991349)) (node (lf 12483387450) (lf 8781541983078813581350) (lf 12483387450) (lf 12483387450))) (node (node (lf 10847144912192706764834) (lf 8486340043499488362550) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6107619411) (lf 1103500665357533196) (lf 6107619411) (lf 6107619411)) (node (lf 1148555359906676926) (lf 7010429357724455305228) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 123154631229530))) (node (node (node (lf 10000343173) (lf 15301640232) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578662) (lf 9150485886046581620800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338137) (lf 1103473179177041956) (lf 6510338137) (lf 6510338137)) (node (lf 3424597) (lf 828747003898052630) (lf 3424597) (lf 3424597))) (node (node (lf 1220629) (lf 8486367059599694495788) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 1026937270387376212) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315742765) (lf 134702926594110) (lf 7315742765) (lf 7315742765)) (node (lf 774704906874748956) (lf 7969741127546529169444) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 846763051944411276) (lf 13422510152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177349128326) (lf 1130488177992351752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986667575) (lf 101164196823048) (lf 7986667575) (lf 7986667575)) (node (lf 16644104312) (lf 7969903260431649685546) (lf 16644104312) (lf 16644104312))) (node (node (lf 7181131819) (lf 900819988146356278) (lf 7181131819) (lf 7181131819)) (node (lf 119311307415701) (lf 138001058529300) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7231817308207136849932) (lf 3326217) (lf 3326217)) (lf 1117019160485757030))) (node (node (node (lf 145140366778372) (lf 1144024264971190312) (lf 145140366778372) (lf 145140366778372)) (node (lf 7010591510958326464662) (lf 8412724209487914467392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 1103503965503078436) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 747682203089240090) (lf 3514795) (lf 3514795))) (node (node (lf 152837888065559) (lf 1026915279752085548) (lf 152837888065559) (lf 152837888065559)) (node (lf 106115691389105) (lf 125351439925334) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040960177) (lf 1130525565012131902) (lf 16040960177) (lf 16040960177)) (node (lf 1116978478823964700) (lf 972878685588357156) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1297089473536073756) (lf 15033172054) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 14564270279) (lf 1103489669972656136) (lf 14564270279) (lf 14564270279)) (node (lf 2056315) (lf 8781397851398063046664) (lf 2056315) (lf 2056315)) (node (lf 1035933476472012864) (lf 1071961177267748926) (lf 1035933476472012864) (lf 1035933476472012864))) (node (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 1130496975025029142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 6272640659568023879692) (lf 3195163) (lf 3195163)) (lf 10469687324))) (node (node (node (lf 6346382602072256233604) (lf 7114276904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105016045559979) (lf 1008916274136924232) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029808365639) (lf 1103492970520854566) (lf 61029808365639) (lf 61029808365639)) (node (lf 3285391) (lf 828759098794573850) (lf 3285391) (lf 3285391))) (node (node (lf 101165137297544) (lf 109963377180726) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161600707) (lf 126450951569498) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 1103512765085892696) (lf 2023669) (lf 2023669)) (node (lf 9329000488) (lf 7969786164642314584102) (lf 9329000488) (lf 9329000488))) (node (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033730061) (lf 1103466580496564236) (lf 5033730061) (lf 5033730061)) (node (lf 1941693) (lf 7305793433487435923464) (lf 1941693) (lf 1941693)) (node (lf 116557561413716) (lf 7305793463174249873470) (lf 116557561413716) (lf 116557561413716))) (node (node (lf 401451) (lf 8486403096093294919738) (lf 401451) (lf 401451)) (node (lf 136904298930389) (lf 1130493676758532122) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522861) (lf 6051225691885624573972) (lf 3522861) (lf 3522861)) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 548883) (lf 1008892084881145884) (lf 548883) (lf 548883)) (node (lf 516139) (lf 8486457139288823463994) (lf 516139) (lf 516139)) (node (lf 16711950553) (lf 134702523695130) (lf 16711950553) (lf 16711950553)) (node (lf 3522871) (lf 7231817312605183361044) (lf 3522871) (lf 3522871))) (node (node (lf 1187979) (lf 136347495776296) (lf 1187979) (lf 1187979)) (node (lf 9224227824150620029098) (lf 1026930672914874440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13208400242012120989734) (lf 1130525563401519142) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473779) (lf 792723697592205344) (lf 3473779) (lf 3473779))) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 630578716770140168) (lf 2056439) (lf 2056439)) (node (lf 819749699509993516) (lf 972878685722574886) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 94569074278532) (lf 15435907174) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 1103473177566429196) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902529118) (lf 7969885227341442498568) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 1117009264881107028) (lf 8191246189211708604484) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 7158066364012550996100) (lf 94563771711528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405347) (lf 9371954898024021098554) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701911) (lf 16443179040) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457353) (lf 6494001592850987663380) (lf 3457353) (lf 3457353))) (node (node (lf 1812111379) (lf 9150404810258172526636) (lf 1812111379) (lf 1812111379)) (node (lf 4362592311) (lf 1008922871206690900) (lf 4362592311) (lf 4362592311)) (node (lf 136354878750920) (lf 1130534359763107882) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473789) (lf 972881979022753824) (lf 3473789) (lf 3473789))) (node (node (lf 18143888236557) (lf 116561118134336) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276696404100) (lf 1144050653250650218) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007253) (lf 8781316786604770230280) (lf 2007253) (lf 2007253)) (node (lf 1106006) (lf 7453277332776530870314) (lf 1106006) (lf 1106006))) (node (node (lf 126456052375686) (lf 864791189785149494) (lf 126456052375686) (lf 126456052375686)) (node (lf 1744981) (lf 1103464382010146836) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 8191020978444014092300) (lf 3219847) (lf 3219847)) (lf 139647305891930))) (node (node (node (lf 13221601413) (lf 900819985864507432) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 954868681233039424) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025212121) (lf 1130500274499485732) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490135) (lf 828753600967917590) (lf 3490135) (lf 3490135))) (node (node (lf 14295408787) (lf 900814490588217388) (lf 14295408787) (lf 14295408787)) (node (lf 1144019871287689398) (lf 123151745499222) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1941677) (lf 134703731900490) (lf 1941677) (lf 1941677)) (node (lf 900805696709787676) (lf 7231889378995314442276) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 990895282651824268) (lf 136352864600136) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5973286983) (lf 1103473177297993736) (lf 5973286983) (lf 5973286983)) (node (lf 17114783927) (lf 6493992579054663139336) (lf 17114783927) (lf 17114783927)) (node (lf 100064618528822) (lf 972878686393663536) (lf 100064618528822) (lf 100064618528822))) (node (node (lf 102266058326154) (lf 100061598629942) (lf 102266058326154) (lf 102266058326154)) (node (lf 9003002017000365523092) (lf 1103492969312894996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178773) (lf 765688905285763084) (lf 3178773) (lf 3178773)) (lf 10469310492))) (node (node (node (lf 900799099506311300) (lf 1035944469373550632) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653868811560468630) (lf 9371972915721065496640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13134604257418382426180) (lf 1130496976098770982) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506533) (lf 891797393312579610) (lf 3506533) (lf 3506533))) (node (node (lf 819742003734659206) (lf 8412724198492798189612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115624272048) (lf 136347495776342) (lf 106115624272048) (lf 106115624272048)) (node (lf 958515) (lf 1103500669115629636) (lf 958515) (lf 958515)) (node (lf 100064618266664) (lf 7969885242734605287460) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 11208532131) (lf 17046683734) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 1130514566271811592) (lf 13490495625) (lf 13490495625)) (node (lf 2089211) (lf 7453250292487068925960) (lf 2089211) (lf 2089211)) (node (lf 109960491614280) (lf 1071964475802632260) (lf 109960491614280) (lf 109960491614280))) (node (node (lf 97318390243469) (lf 7822284280641524072506) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1103489670912180246) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 7969759128750899150860) (lf 3211553) (lf 3211553)) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 1116978477548650524) (lf 1204357) (lf 1204357)) (node (lf 909375) (lf 1008908577555529786) (lf 909375) (lf 909375)) (node (lf 50033349713947) (lf 1103489671180615706) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473723) (lf 747678904554356756) (lf 3473723) (lf 3473723))) (node (node (lf 1302667) (lf 109962706092076) (lf 1302667) (lf 1302667)) (node (lf 9224227823600260169882) (lf 8486511190180933402696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 134702523826218) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 101166210138144) (lf 3408249) (lf 3408249))) (node (node (lf 1270046982634954770) (lf 139650191573046) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 6778593349) (lf 9150621011627589025888) (lf 6778593349) (lf 6778593349)) (node (lf 2056419) (lf 7305541231908302716936) (lf 2056419) (lf 2056419)) (node (lf 1035922481624170540) (lf 7969849215037097885734) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 125355869642884) (lf 17046683754) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 140204310388959) (lf 5682263784414951669772) (lf 140204310388959) (lf 140204310388959)) (node (lf 125353386082390) (lf 8781560015069509140550) (lf 125353386082390) (lf 125353386082390)))) (node (node (node (lf 2483101701) (lf 12482723880) (lf 2483101701) (lf 2483101701)) (node (lf 12550824099) (lf 1116994970223198266) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940110) (lf 134703462531104) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178833) (lf 7969759133148945661972) (lf 3178833) (lf 3178833))) (node (node (lf 12013707411) (lf 8486340038001930223660) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 1008922871206723668) (lf 8523341883) (lf 8523341883)) (node (lf 109412288176133265261609034) (lf 1130512369932877872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3383707) (lf 999906875724562464) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468220762355195970) (lf 1103458883646619656) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8121147479) (lf 7969669054559328321544) (lf 8121147479) (lf 8121147479)) (node (lf 15033491552) (lf 891813892698193962) (lf 15033491552) (lf 15033491552))) (node (node (lf 26940786663433) (lf 864791191127326774) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974708232082422267924) (lf 1103472078591655956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3547567) (lf 7453160222693544607756) (lf 3547567) (lf 3547567)) (lf 1117015861950873696))) (node (node (node (lf 7231862348606289805445) (lf 102261695397928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107859607) (lf 1008911876090413120) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101313240) (lf 1103486373316771876) (lf 15101313240) (lf 15101313240)) (node (lf 3391835) (lf 7453250300183650320406) (lf 3391835) (lf 3391835))) (node (node (lf 14295408773) (lf 8412670155297269645356) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 136347495645270) (lf 1581121) (lf 1581121)) (node (lf 8523735147) (lf 138003608961118) (lf 8523735147) (lf 8523735147)) (node (lf 85771235803164) (lf 8781415881189735350308) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 1130496974085505032) (lf 4899512329) (lf 4899512329)) (node (lf 1693419988264583256) (lf 7969732104954111623176) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 100064887128118) (lf 7453376415266868084784) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 24741897609229) (lf 1116992771199811638) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 134700240994326) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 891789696731185164) (lf 3162391) (lf 3162391)) (lf 94568469331996))) (node (node (node (lf 1663115) (lf 6040502312) (lf 1663115) (lf 1663115)) (node (lf 16711688377) (lf 1144019866924957760) (lf 16711688377) (lf 16711688377)) (node (lf 13134604257418382180388) (lf 134702523793446) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424615) (lf 6272640667264605274138) (lf 3424615) (lf 3424615))) (node (node (lf 12416376969) (lf 9150611975841031946284) (lf 12416376969) (lf 12416376969)) (node (lf 5033730115) (lf 123152416637018) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 1103503967784779846) (lf 974899) (lf 974899)) (node (lf 109960491499560) (lf 828755801064947750) (lf 109960491499560) (lf 109960491499560))) (node (node (lf 11476983971) (lf 868442) (lf 11476983971) (lf 11476983971)) (node (lf 7181393995) (lf 1130525561388253192) (lf 7181393995) (lf 7181393995)) (node (lf 2056429) (lf 7305703361494888349704) (lf 2056429) (lf 2056429)) (node (lf 1026930675263766600) (lf 1071965575314260038) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 130303739076749) (lf 8486367067296275890234) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 1103503964563554326) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 891813890684928012) (lf 3195173) (lf 3195173)) (lf 9150422815860589019164)))) (node (node (node (node (lf 1335431) (lf 8486529180390187106332) (lf 1335431) (lf 1335431)) (node (lf 1369129474381414440) (lf 1008908577555562554) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12765696388194831515674) (lf 1130522264061280282) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408193) (lf 882786895388737556) (lf 3408193) (lf 3408193))) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (node (lf 12953559213) (lf 1026930673317609544) (lf 12953559213) (lf 12953559213)) (node (lf 16711999717) (lf 1103490771766001706) (lf 16711999717) (lf 16711999717)) (node (lf 3506553) (lf 891806189405683744) (lf 3506553) (lf 3506553))) (node (node (lf 102814874558611) (lf 12482953274) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 9372063005305799114848) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859763) (lf 6051198663690790535176) (lf 1859763) (lf 1859763)) (node (lf 12214919222) (lf 7453376409769309945894) (lf 12214919222) (lf 12214919222))) (node (node (lf 56628540153895) (lf 837769592020877366) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 1103490769752735756) (lf 1728595) (lf 1728595)) (node (lf 1148555360443678942) (lf 6272559594774731063308) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 136348502523990))) (node (node (node (lf 2483200005) (lf 704552) (lf 2483200005) (lf 2483200005)) (node (lf 34638307680279) (lf 900825484362317888) (lf 34638307680279) (lf 34638307680279)) (node (lf 1144037465621381278) (lf 134705073340448) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342673) (lf 7969885233938512265236) (lf 3342673) (lf 3342673))) (node (node (lf 12013756563) (lf 864785692495446060) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 8412724220483030745172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1941613) (lf 1103503966308384816) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 6272640672762163413028) (lf 3506559) (lf 3506559))) (node (node (lf 121506572230797) (lf 139650862661696) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 1103464381204840456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523800631) (lf 747672307484590088) (lf 8523800631) (lf 8523800631)) (node (lf 15436144742) (lf 7453367404769078444074) (lf 15436144742) (lf 15436144742))) (node (node (lf 1400875) (lf 8265042165009354391606) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 1103478675661520916) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 6493947545257412608012) (lf 3227913) (lf 3227913)) (lf 125353654567012))) (node (node (node (lf 1630343) (lf 1026930672914726952) (lf 1630343) (lf 1630343)) (node (lf 100617327796375) (lf 105560230543424) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 1103492970386636836) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163))) (node (node (lf 152835740327954) (lf 1026915279752052780) (lf 152835740327954) (lf 152835740327954)) (node (lf 175926222913568) (lf 1117015860944044118) (lf 175926222913568) (lf 175926222913568)) (node (lf 140203773452495) (lf 1130512370872401982) (lf 140203773452495) (lf 140203773452495)) (node (lf 1035913685531148316) (lf 7969786163542802956324) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 138001058430984) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712130745) (lf 7305658325498614562824) (lf 16712130745) (lf 16712130745)) (node (lf 1116994971498381370) (lf 882809992917844030) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 11068532859376786292772) (lf 8486529194683838267446) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 1103473178237517846) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 7305649320498383061004) (lf 3293463) (lf 3293463)) (lf 100066027552796))) (node (node (node (lf 95117487743109) (lf 136347495612456) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439015923739) (lf 9150539933640156676168) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 1103489671985922086) (lf 15369543845) (lf 15369543845)) (node (lf 3391851) (lf 828755800259641370) (lf 3391851) (lf 3391851))) (node (node (lf 14563844233) (lf 9372062976718496792620) (lf 14563844233) (lf 14563844233)) (node (lf 14161584323) (lf 125351439925338) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 1103512764146368586) (lf 811059) (lf 811059)) (node (lf 123154362794024) (lf 828759099599880230) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (node (lf 614469) (lf 1130484879725854732) (lf 614469) (lf 614469)) (node (lf 2007261) (lf 972878683709308936) (lf 2007261) (lf 2007261)) (node (lf 1117002668079775816) (lf 999917876880851032) (lf 1117002668079775816) (lf 1117002668079775816))) (node (node (lf 8707709976289488486540) (lf 900822186095870010) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900403601495457864) (lf 134700509429786) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3457321) (lf 7969885229540465754124) (lf 3457321) (lf 3457321)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597579) (lf 1116978477548781596) (lf 1597579) (lf 1597579)) (node (lf 12953460881) (lf 1144016568389943354) (lf 12953460881) (lf 12953460881)) (node (lf 123160135106716) (lf 137999849668640) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162439) (lf 6493992585651732906004) (lf 3162439) (lf 3162439))) (node (node (lf 11879456905) (lf 136350985551916) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 1117002666804592712) (lf 1564735) (lf 1564735)) (node (lf 2040037) (lf 1130514568553513002) (lf 2040037) (lf 2040037)) (node (lf 3375485) (lf 972874282441244704) (lf 3375485) (lf 3375485))) (node (node (lf 837755303000948874) (lf 126456320278586) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 954873085387358340) (lf 9372063007504822370404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 958565) (lf 7231790284410349322248) (lf 958565) (lf 958565)) (node (lf 12886007872) (lf 8781559997477323096102) (lf 12886007872) (lf 12886007872))) (node (node (lf 127005875298467) (lf 837769593363054646) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 1103503963892465676) (lf 5839151123) (lf 5839151123)) (node (lf 9408965512754617893054) (lf 7231790286609372577804) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 9329000538))) (node (node (node (lf 11074084997) (lf 15435874344) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578646) (lf 9371846814931498893376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 1130494776941264932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473749) (lf 747680004065984534) (lf 3473749) (lf 3473749))) (node (node (lf 46731190509587) (lf 864785693569187884) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200551866551) (lf 9150611997831264501844) (lf 140200551866551) (lf 140200551866551)) (node (lf 893029) (lf 138001461477438) (lf 893029) (lf 893029)) (node (lf 774704907143184412) (lf 8191102056431446442020) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 134699301470216) (lf 1646665) (lf 1646665)) (node (lf 17114800375) (lf 882780298318970888) (lf 17114800375) (lf 17114800375)) (node (lf 16644137080) (lf 8191264189316566958122) (lf 16644137080) (lf 16644137080))) (node (node (lf 102815948431523) (lf 9150485880549023481910) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510330671253) (lf 1103486372243030036) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7305604284502109274124) (lf 3178765) (lf 3178765)) (lf 1144040758250029158))) (node (node (node (lf 1188989886728839172) (lf 116554004594728) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076653869361651925158) (lf 8486511185782886891584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 765696601867157530) (lf 3375461) (lf 3375461))) (node (node (lf 1252047979033059346) (lf 1035922479141044268) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115557171377) (lf 1117018059967332438) (lf 106115557171377) (lf 106115557171377)) (node (lf 1958065) (lf 1103512763341062206) (lf 1958065) (lf 1958065)) (node (lf 1144000076588236828) (lf 7305766427282834440228) (lf 1144000076588236828) (lf 1144000076588236828))) (node (node (lf 158336117375009) (lf 15301640278) (lf 158336117375009) (lf 158336117375009)) (node (lf 119310502125705) (lf 1130511267736879112) (lf 119310502125705) (lf 119310502125705)) (node (lf 1040507) (lf 6494019600652427411464) (lf 1040507) (lf 1040507)) (node (lf 105562176831552) (lf 891820490707484740) (lf 105562176831552) (lf 105562176831552))) (node (node (lf 103915728511147) (lf 9371981917422762115126) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777753) (lf 1130500273559961622) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315)) (lf 10469720092))) (node (node (node (lf 702640716170477700) (lf 136347495645224) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015911276715) (lf 1026930672914841672) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023))) (node (node (lf 118757323341960) (lf 116560447045686) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235342531) (lf 1117019159478976602) (lf 15235342531) (lf 15235342531)) (node (lf 2056437) (lf 1103512765488545886) (lf 2056437) (lf 2056437)) (node (lf 136348770959400) (lf 855785095410728998) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 10773096719422698307588) (lf 126459138850916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315480589) (lf 1130488178260787212) (lf 7315480589) (lf 7315480589)) (node (lf 1810621) (lf 7969876220142187741192) (lf 1810621) (lf 1810621)) (node (lf 1008922873824018516) (lf 7969876249829001691198) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 401447) (lf 900822187169611834) (lf 401447) (lf 401447)) (node (lf 15101272277) (lf 1130494776270176282) (lf 15101272277) (lf 15101272277)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337)) (lf 9371846795140289593372))))))
set_option maxRecDepth 524288 in
private def p29764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42de8508c09108203ec59e81af17fe09241008c0ca0df01a483750b58ae615c40a087c1103e2eb4837c09d03ce41ba859d09b0c3142c621d842ea15f1544856c56d0d1e1a8c35050ab8cfe17dc0d950a7828e047a850c90b214e42842b382ad131d42a62b980eb05c516b62d68640a14f15a449050a18ad2428449050a58ace15a416e82c6a143428448550a38a56154256ac43f079a10842258ad48c9f1a8c32750a1a13e1574851900121421ac2851c96f0852258a850c6a30c1622da84fc567131d42761348260a1371a4c348509984d20b8a84bc6470cba1ada31dc6a30c7540162b38569116223d415288be93c32ffc60685130a0e15a45e68267047227844cf4a6f85ba30224f0c56713c20a841568a6e93c3159c4f082a5135d182616990050c11162e29a84270b15063e035818ea10f052c166482b829220aa460c06b0ad22302818c06b0ad200ac0168b9317822306056812f023d22de11282ad04f51ab635786ad202522d660184ad1825209e84382110ae6159c2b48827206110ce2198b3c904f421c10885730ace054c17488b5199e084c41348b58ace230445b88b50852333a84ac1fd212707fc63350659946326483280dea123159c2b4814f04960b32847c0ad208d423624684d8975b2eb48468b77024a2dfa846c12b024e2eaa5d6cbad17f204a45c15087a10e422c84650898ace15a4844508d89960a7c44f851d0aba159c7d288a0a117159c2b4826f04da0b1a844c2cd04d20b22843c21119a5421606b80a9014a2eaa841cc9f1fae3262840c5e920ff1a2c2db5075835e41d283ec6af0c1141ee04b82cca0f301bc1b8507780d2020283ac02d00b541ce34e85c09f5b13ec2b68fad0d0116c62d8858aa0e314742d89012a08711a427d90430cbd41be022807ca0db0e2c834506b81d20502310c68b0c4141a62b38438a0cf00840e3482b80d620aa832c0a30152411c601506380b6000406b50618d16174a82ec69b0b9d415601d849b00cd037e1e980dea09315cc2b48567011640c2669c56f09c530ee2b490548b4715cc2b785692092168c0348c3b1976334c0f9905582de071a669ccbb19a641062b4856705ba09241634cbb9916168c8249055197607841028ca69877168c82481e303ce329c0fe8cba974b01a403f45f18d3617c22d3c26905d1168e2d1808f2081168e5d28c3b0ae615c482e8ca720c241040498153029e052c6808bf51836050c09380a90ace081464581a1046a035c2e785d10b46169c2f285dd02b604440878425037a2082820d04920b615a42b3904105914186824905d194e15cc2b781f902ce0814645505f8d3a177282ecba52092416c61d81c90ad2159c0ee81c718c600840128035208e306c09380750b7e168c2ed905d0592025c0a9814f06ea34045fa8cf901521034088505da092410482dc5730ade15a40fb81fb20af01b482b505983f6415e0b481c6a0ab07fc64550538d36187a824d04919a541462f2815aa09f15a4826c06b023920a6289850700a601541318828a09315a42b3904919760b74164904b81160882824d03f03fa329a823c14b204541162e7869b0b65172634e85c8a0871abc340504185ba334a81fc569207b01b40e14fbd80de3ef281dc6b10cef1a8c33b482b8ad220aa0c7c569038506260c48011031d20ae0598120905315a42b380930599209e41588290852209a81cc5690ace40de04582cca06b01540b381a0a06701540b381a2a0630ba4164502f8a561624816cfa30a9d40ae02b82f3067140a60098025030d409e29990258b1216c635685b10d3f1a7c2b650238ad2408603581209f4b14ac7d2501f8ad2159c26c80970591181e26885988b5f16bc303501d82e205cc28d4e4b832e392a80dc53f2033100c80bc52304de156a2d6c5ad0d2d4056296854ea02714ac7fe46598cb216ae2d586910a9d404634885ab0c320b4a807c53906560f62806c5432017148c136855aa013150c291826b0ab5401e0b68026a00b16c430a500382d201140c550018a6e162a300c6af0c013ffe06681409ffb157c2c54ffb832e08f2342c68509f518f6349863c9ff3159c29f85989fef0b74271857b0ab211427fac6390c9b1abc3264ff38c9a1abc3464ff187b218e4321c6af0c853fbe2b48289051608bc0e04fed9fd2146a7f5c21f0131136e26d85809fd3008401184629fcf05dc0e04fe5853216027f1c52107c60e641d54fe1801e008c18f4fdf82d605a47ea4fdd9faa3f6e036816903813f6615a82889faf01bc1c282fb06e90a362b4829305193f562b4828c9fa7022c04684309fa30e2c0a884309f9f159c14b85809f9b015c19a4fcb800a00041a383cf065e03647e4c6231f8f19f42ea4fc582a210bc2a380e69f87024404a802688df147c2378fc18ada198c34986a482db05ac0b6851a9f7f015c1c283349f7b0e1c1ba4fbb871e0262058c0b107493ee6291853f0ab53ede028809f00cd3ed6028836700cd10ce5b3840d16dd10be2198097085d3ece2b682d30d421a8c30b4fb18ac60dbc25d84111f5f15b43268fad8d5e1a7a7d5c51d0aa211a47d4c68f0cc31a8c3304fa78ac60dbc20b4fa58aa216247d1c68d1f431abc35640b98172046a7cfc51d0a62154a7cec3a10746009a7cdc565044a0a8413c41a982de06a27ccc56308460e742084f97832e06ca2a7c51d0a9d) (ReplayFast.packedGroup 6 0x41bc1108b89039200ac2e04003831e025c04781ff0006301408e82a317fa422426f8c1b06e222d2151c18f012e159c0d681630b76083432b8c1b0bea304a001c1ff05461a442e7869b0b66000c5c689d1005606b402d40038d22175433e85f30b9e1a6c2d980970ace08145fa805b041a000c01782af1827067423d84d897eb06b410684df055d17060938074855f329c8448c6285470abc34885cf0baa1a6c33e85b30be617040d781ad13a242fc85e82051885064616781910ae615c40c78143055e1a442e7869b0b66175433e85f30b8206b40d785d30d16177c054812305460444087840d1182311c65c81b702a6428a460d0bf217a317c6218153219231422e0c0970ace016c0ff8205041a000c0178c47033a42fc23d84d9194d0abe0c781ff040a301485f8c028547048c0c78567054619f42ea85eb0d2203740ad8c1308763f5c2178c1107a63062151c5b9054617cc2b98571031e050c04b808f06e200bc0018c590b8206bc15745c1812e159c0ce820b041a11ec66c84d919750a8e2b98571031e050c02d81af035a0a8c62c82afa17a32c2151c097011e0dc20c8c18f0246025c0478bff01521a442e9868b0bbe043c088819106e231fa0c8c40d190e054c1518c74831f023c28985070ad220ac0a5814d03222fd42e082af04ce31d46438c1f21aa435c633818f038e0724010811f02462304168899918d6436485f867d1712171403a48c1a1aa05645d585eb214e19f45d985c5118201d45c442afa1be427c5fa814d0296438c649909f1846025c2b885670ad2083c65384d90922113464c844107a62b641578a0ea1cb081c0fe8caaa1c7437c5fa8107023a05340a580970ae2159c2b48207041206f46158ce109b212442268cd721c311041e98a0ea1bf427c0a6814b19ba436e1038ca2a19f124426c45c18322052c0478569219e31d460f90d521ae319c0c781c70392008408f812321b61a742e080751712437685f820118d5436e2f382a702b1435e0c8814b040e31d286ac02b005a2e244608bb2a19f427c0a590cf192608248188ce0a19f427c1039031211b083c653506388820e525fac82b03222f6484f8bdd020e047404b808f20622fd4256837117d540c604b85d78ace42320c8c14b1056434c2eb8191035e06b44e8c205188d175e86a8191841606422ddc5bb0bae418a0c8d0cf1056052c28985070322099c0a6808f0ace15a48188c2b19ba016c2d985b70b721a6c345867d0b9e17a486c80d701ba2744051842721ad26662b3856913a20a944cc50d98bd61754047856901ae0374051842321af047c091815aa1ab06b4105814b18a24224868c2051925433e083811d0296435411c90d1035e06b46558c512112324c04b808f09be338425690cea1ab052c41590d384162f92868c14b011e15a411c903100b616d434e85c103fe08146558c93031e42fc0e381c91726008403a8123023d433e1b88cd8a19b32ac11c8bdea197159c2b49086a19302a413a8239021e1a4483085de988f15a462390571919431e12590a4a11305a484450c582d207da312c6130c4942ee85f8c67041242ea85fc0690ad207840e150bb89be322a855c04503c605a40c350a7814e02945ff882b17b142162b4908501ae01ac051811ea147323413a8caaa13f01b461d509d813a0882844c56900da07740e25005a1020562595c07500ba41fc2e146918152035a2fbc39d0846104a0d9c5670ad2052c164411d93c2047485390a12176063441585130a0e06cc049814b04ce12540d141b393c2428402c8c171056144c28381b32112099a0d9c84121422784348909f00b2305c134909d0aa624cc34a867f0bee064410981b28aa71474851411d8d222cac4f0882b023a427c03590a1108201642b985130a0e15bc84e8c170a5640141338191187607e40f988c1042203fc1ef855321561a5208ec69113c242844208059217e305c134811d200b052c844411d98a2401408e8c47042a24ca08ec06b0ae615c42b482210116027408e90c3a04602b40a350bf93c242848538187217720ac28985070042059c8238266a14f01ac2b985710ad2003c0248045214d1a4684f909d0a3a21040d889e1214201642b490a30d221a4c30c8c1704d2248449990b7854a0b4a854c5730ade15a40e381f8a13b27848508059182e09b44c64c179056144c28380fd211e0982305c6a30c152eae0ac80d715ab41842f449e193c22eac56a8c1716792b5642090a113c22eac56a8bf9180a06bc6048bff04d203e40758249179a303485d82d114a1305e07a8c0895ab27845d5909d01ee03a460b8bf9179a2b5460c85710ace42da56ac57115a9427659e90bf14de42fc85085130a0e42a484e50c18436061a854d0bf13c242a45d550bfa17e27845d580f9181142fe60b8353217d0cd61798334a17f305c85f805d0b6e1a2c319839508862fe285fc02b005e2dfc5fe90bd813a079c11050bb982e15c42b383cd183242de228842e93c342dc60285730ae202f40a087e3175a41bc5fe8069217630344f08c3b040e300a4f0d0a1181209a44208bff13c206b40778b3ca17742dc60285730ae202f40a08c09214209a43f18bad013a09245ff822103c242e61028c02a16f15cc2b880bd02821f8c5fc85730ae202f40a090a1181209a45d68069216e24cc1688c0d049603fc01d809b00fd)) (q (ReplayFast.packedGroup 6 0x4345ea810d0f930a7c3414753838e00941b945d5881a043467c875300da17523a9c209193d175661d820d18fd04361b8810d0ea61f24651856709b211ec0868cf5000615a41038cdd059a17544f582f1133127ae2458cf093330d2419847c9821a000c2b4806d1876070c0e38c87002e026410e85f28ea7043467a80910ea633743e48ca30ad2000c2b382c9021a07f465c88c185ba333a2eac2350c4619f42ea8205190e09643488a188f9330ec6098c868ea704340488bf521b504364cc90790ace266408688c10f92103400185710ad2336416489eb1052113461984410ea527ae0fe8cb090533fac16e882893330434460840d0ae215a41c6838919d627ac50c8b8d07a610942268a0e8f9310343e490790006159c2b48cd9193e0b240368c3b038631fc10d81ff19611f2608385730ae215a40488389193e30ec0e38c7f02d231640d681ff196242fc5cd8c330286049c3e448c1840e2302086c10b021a2f944cc8bf10006159c2b48bfd19ba0b341648235059e2eac61c499986e22662413c1cb104d26664cc840d17ca043408580030ace15a450c8cd9059a0b2411a82cf175630ca5f2cbe517fa33748488cce9827304c60dc2051945304e0ff8cb9217e0dec5d04bfd84ea328c0368bf59876082c6434be5881a26641b889eb99b24244664499984ea23062068371193e01b461d88c086e301bc1c483709183082c63f4109800a0172001c003213e230404b810913d6168c104899915a341046484a1ba13e324250ccbf1081a2faa4f5c9eb040e082466b89a919c127ae84f8c93193226a44f545f593d62ff2157c2090b45063e841840d194504260c78003213e23040848c1b0412300a084c10902a6304a084cad10ad2042450d8567143e3094460818f02aa168c2668a1909360d244fb410995a230945fa81091886054c2fa82af17c9310e61288c1031e000c84f81550b46082462180a917b9042661288c10212304c0a98c4295a330945fa88c1031e000c84f8c51189a159c0aa8ad10b4531466128bf51182000c84f810d188631360a98bfc9887000c84f818f012e023c0aa85a304122f7465183d3081a036464f85d506ea19f417582f50c460cbc1a28c94984b2fd44608003213e053c5fe4ad184122f7465183d3159a133c5684c1397ea2304001909f17fb324c1048ce097eb23040018bd5a13e27aa5e0c0970116023c1b8807f173610345d04bb3892a06325c6c5670ad2287c50a840d07a62faa5c1c11d116b22d460d4a5b8116023c03f49eb840e42324e8d07f0c6526a62b390ce9333334c460d0310005220687287f18402324a001c7f10006053c440820b03fe137c65548818fe2000c0a78c750402137c63547f18006053c341c683041a083c63a46839916082c67040038006063c5e6868317e2023c04b85690fe22f740e3802506ea2fac2068bd902d22f540d6857117a21134220887a8fe3000c1028bd88d07000c0a88bd902a6434a32bc21b207d17d60a98c2a85471a8c34184fa80070a8c00185f5186607fc1028c25184642fc1bd8b828beb025c047856906ea00940e3820518450cd621d83948547000c60f41918ace15a44cc82a10552287a014c5670ad226a452d82ad13d5000e0c8802900060a8c19a8235214a31ca19ac1910052000c0a98c87031e2ffc34885cf0d36179419a42a38052054c0c88003012e159c66984d9190e15c4245849b089a31ec22083d3069229f2001c003054607fc4e842a38006063c0d685bb0b6616dc34d868b0b9e17a40af82a303fe3012151c1530152036415185f383fe32e2151c5670846109c4404003800608d40a990a5199e0a8c62685bb0b6e1a2c2f483358882057a151d089040a3242001c18f03fe000c1518c0517fa422485c400383fe02a43488bab0b9e048c093869b000616cc2dd89d105ba0cd22ddc1ad005e016a19acb9120de3132014c191031e00a42dd81ff0be6303465580a90d222eac2e78123024e1a6c19a8b930b660174837802f18a117ce10585ba8bbb086c17245bb81a6063c2dd81548053034c0c78155005216ee63a85bb171243741038c668b83025c2b3849909b116ee0c78bff0322023c2b4812702b20abc2f582750cfa319c2e281c3039200ac03a42af815217040874029831e15cc2b882390052050c2ee82e5217e4342014c239005106462b38569059e064411a82c70b7608e42ee8029866a063c06981550ace00a4217843b055d00a6045808f005200ac03f8b92855f063c606805d0b6e1a2c2f4815b0116023c092812717820abc5c945dd8ad2159c11a82c70472048c2f9815b0bd21a2c2db85dd066b0cfc04b809306920d3c66b833519a917ce0c785690ace08d416380d3216205522eec5730ae2063c0a181230ad2159c11a82c704723034069815508420174031802f035e230486645c18ace177434e85e72162056a2ddc2cf0ad2159c0c88235058e063c2b9857117fe31d405482a1055231cc2dd81230282043c06680f90bbe17745058c830d161a742e985e701b20f840ad45bb831e2ffc045808f0ace15a43f88125024e2ecc5c482af808601fa0c8c2cf031e022c0c8800317fe1a442e7869b0b7e16cc1578c3f005e016c0d88c6b044242ec0e485c117110abe045808f055e016c014802b171241bc03e8c6b03c64252157c18f17fe0b3c045821318d6) (ReplayFast.packedGroup 6 0xdbc088403580062cf45a08433168a2cc40548035024e01d408885bf0b9b1a6c2ed44cf805215a42b382dd0592054c2b884cf0b9a08140de8bff190e10342268a168b9b17cc2b480290ace0b7416485730ae2173430f44cf800617d208ec029218e2f6408e8029218e15a42b382dd0592054c5e68a1916522f44108829f0ae615c42ae90bf02862dec09387f305c30dfc7d9411d840a2f72014c02919921d4c2678029020e144c283882b04c242842b982e1023a32fa014c4cf0d06133c5c687531056133c001802916ce31fc6588c3317d603d411c82d1179229bc07d85cf19e61a6c2f2844302bd00a63a984cf1056144c28382670ae60b94014810706de4282537c0a501ad17d65a784df095a2dca267c5f5099d296e0118324943715a40e34a0f80062d5a506c4a504e127ae0b387c980aa1f2245ac1670319220607180ba8fe3022c04684388ea71d4c34185f50ea71fc4267875318191fc63f884cf19b2334c45a88809353014401f8066916b0e3c0018b5b00a2159c834808b09b241544f54881985633742068571089a11044b44829881e3eb20e1c06d0ae615bc2b4905903851fc626787528c3f00ec52d45ff880a11422f9c37b1715173607a81408653005c00882af86c2019a12cc39d1f61085e1c88098837322d44f04121a0d601fa08ec36f005104362068cce80bf19f42e6400380be17cc086805f042e000c2b38569059a096411a82c9059e427c037811d209e0484194812301460e2415785fe823b000c08687f1042d017e08682170006159c2b482cd04b2092484f856900be000c0868567059a016460b405f8ad2043400185670592017c08e861f180607f40de81b9180a2204414821b0e1122065fc8bcd0ae215a41c7838d183211348708c108fe3159c2b482cd0492017c60445d78366432c16e8262842f043400185130a0e159c2b482c9059a0b3c11a85d700d620ac827812104c6048c01080a305ba071c10b85fe8baf15a408680030ace0b2402f8bff03fe29bc602410d8bae04343f88c750d07427c34147f1821a175c5c445f386e2334a2ebc5d717aa1fc22ebc5f30bae1fc608687528be704340018569012217cc0908021038e1a0a3e4c48d03451a0e87287f08be7017c1008c04821b137c2f98b9b041217cc08643298ae615c42b483288c3f017c5c145ff97ba2eac61145f389be2f5426745d586f62dfa194c06b209e048400a80ad013202740a34191a0a616ca086c05f000615a46068c9300d6419c0904029832200a202fc7c90ade138c02f80030ace15a408682cd0652175c1248b9286531f2419485f303fe175463d45f3871a07fc63d4329995e0e342ea410d80be1f240868329213e2202194c05f021a0ca402f8201021b1f246558caf071a26a43a9405f8f9215bc271805f069204342ae8567099617cc14f84d90936125424c8a8d150e2a2c28f8fa48be7017c2eb8ac6865307fc63a405f8f9215bc2718389071e017c84f83490f92043400185670ad217cc166823504b20ca40fe85ff159a06f450645ff99720f4c5ef43298652328c64f8bdd05e241941e985d90c4a0cba2f9c7c921ca017c84f8a1a80bf1f242b7805f09c516de3418a0f1975017e1c787c900be17cc643405f8f92017c0db8217a12a0814635405f8ad2000c2b38ac705920b3c1c4809106921f245f281c7038605840b481c90c3e07fc61f802f0362017c2db868b0bfe085a30fc7c918d632c462382f1005e06b402f85b30d36187c2d0832f00120f4c1e580a717be32d40768bb897cb424c6464ac78f922b1c5c6cc75171307fc6554ac78f921d4a50dc7c90fe31fc464647c9971a2e245638a1b20821f246674a1b971a286c00185670ad20b24563810d0ae210842268a171052086c3cf81bb0e152b1e5c4909f171a41045638b930b4608246484b93871a3312563cb8d158e168c1048a1b9712410450d4ac7971a2e24820838f199e2e345c480030ace15a41668259071e15c4226909f021a2b1c50b81bd1606287e57784271599285e2b38569143e285c2138a0c97230f4c06c408184360202563c571089a308c5ee844107a62b1a5c6cb890beb427c26f85f497132e242b484cf0006159c164810d0ae241a42268b8d183e321c220879d10512e3614f820d09be2e6a5c4cb89099e168c2b480030ace0b2416e820d18e52e2626785690006159c16482dd18e6133c1c485690006159c16482dd040a33242b480030ace0b2416e837b192242fc5c84ad180da0262508c21d013127ae1bd8b92899f137c341410d821a159c00184cf08710dd60378374899f133c086838f17360824086838f0ade27ac2714a0f8406083463549eb899e27ac84f8ad1192527ae267810d071e2e6c1c38091000628441bd89eb217e283a508c5670ad2327c66c81c304360b224f5c4cf021a0e3c5cd820d1711230602a8098899f081c10784ce8f93000c83444cf821a133c653806d18761f223a9c201041631aa2eac56709161362267c5670006063e1c78438821b063c4f58cdd021a063c68084cf040632e2267c0030ace15a446082c8831f04340c784cf04122e6a267c207031f043400185670ad227ac5cd85d5213e063c64982cd059208d412c82cf17ba308c05483d31756042c50884cf142917565c685d500de15a43a94b9b8b4633825c6c10d194e283e1068c6693d7))) (q (q (ReplayFast.packedGroup 6 0x3bc72780fb1d32020479e812520ba1a9a5eac20517152f4616f8580979b0d4c02e8bc98b7a2f0631b8394977313842c04bad8726056a5d0c04320ed2e4e82e9050971b053c16e824b05892dce16482cb052a2dca5c5ca1b1de6082426f8f1e9713002c5d24b8382a60b125bfc04317492dae04e804516d52dee1658b7384523f525b7c29b098e07e25b5c1e720ed2d9e0a98fba96c70bb41974b5f8156039a5add0730bcd2d5e1c5807e96a70e2c19d4b4fa102056a5a5c2f3168b0e2c7e64b418b7217ac7d98158967b18ac1c141ef891601fa0f6c1ef03da160259cd07d0d3d2cc61798fcc96530bcc18f4ad5804a0c82563c5230b01287e21f83cd02b62b5406c4a1b94363bec1028f26943707f40ff8ef29433005c0c34a17808a2e924f0c2ed066107d601d8ba483e307d42be81f091b73f0423648d588ee0c8a45bc64d082120ae05485c30b7e171483085cd0bd6035c0878159046a09cc16782c49017172c06047f5805601d42e1907f00b51abe092802d03711aae17983228d53010c04246a78bca1a8e221815a85f315b430d82d485ef0be417b851a8d43016c34ed0450d21099602281ef20ed097612e850d04c916c62af85b08d37157c83846938abe3e92157c057055d10ce2b288b68007000c219468b8092061a342c55f205d19fe2af90008cfb15a47ec467b80a63f1225ac561096912ce2b084b28963158425844af8ac212ba20ac563082910462b1841088d7147c235446d8a3e11b21d7c521075d0ec629083b0875b14841d645518a3a15422c3c55f0b0d09e62b28278882f158c20b44138ac6104a13dc56504f5155628e8554875714841d545898abe16222c6c55f0b19119e28f846688d3147c234466f8d261a12331c6930cdd191634986448c0b1a4c302465d8d26198a30ec6a30d41002634580088b971a2c2e545a18d36168230dc61d0c35184630e86108bfb18742fe45f98c3a17e22f1c61d0bc5196e32e865a8cab197432a46478cba191a320c65d0c8118b632e862c8c53197431446758cfe19ea338c67f0ce118ae33f862a8c4f19fc31346658cfe19922d4c6af0b5119ae35786748c971abc33546138c26192a31bc6130c6d192633e86488bd719f42f545a58d3a16922f7c69d0bdd15b6355856c8d4b1aa42b646a18d4215b2344c6a70ad91a1e352856c89f71a2427d46818d0e13ea2d4c68109f500262d480088b4b169400445a18b4200223f9c2b5038d1fb620e8ffe8bef158c2fb458b8abe162a303c5670c0d1f4e0368fe6810b01a404241a180aa06821b9c06f06e5069602a81a4834701540d141a780aa069a0e3c06d038d070603681c0838b01b40e2459f8ace167a2cec5670b3916662b38598851315a414445978ace165a2cdc5670b350f0e29383c2866f015c19b40e780a6039a03ec06900f9020e034808288f3149423c43c98a4e0f221e2c52707890f0629383c0878f149c1e3406780a2019a2adc5230ab50a3e2b4828e851715a414542878ad20a1a05cc06b0171046e035811a823301ac08c411f80d6047a19cc05706710cee02b833a806b0db401a475385f63efa341c03f1f6d06a602a81a88caf000c5b9461f80062dba2fdc00316d517d60018b668be7000c5b145db80062d7a2ebc00316a517560018b4e8ba7000c5a545cf80062d122d1c0031681133e0018b3886ff000c59e433d80062d6a170c5e902b106f622e83048373401402d413f814e0494087413d8cfe17ea090c29703e5043609f857f0279020611c869080ff015c19e40358052144c28380351056175a01ac0290ace15a401a82c70cae00d403f8029214a0204507407f80fe278401485670ad200d41668153214a15cc2b8814302420434581880d175a06e407b844b143d043601485670ad20b340a9810c8243000c21985ce80ff00a401a90a5141e01fc040c03b0052159c2b482cd011e0b1c81c808080ff00a401a90a5181200d42b985710052050c03f90a50ace15a41668153058e3244226821b02421fb40dd87d0824304840dccc39024e2e82090c567142e06ec47288db023b109c46a407f8052159c2b482cd02a6429408640358052144c28385670ad200d4131814f0592195c03f85690052159c2838513006a098c0a782c9053e048408e81b9084215cc2b881430aba159c0748bad1042086c3e984c320e2207c0789008837327842b98571028603a45d6810d10190486283851304c6027c034803b0ae615c4090411d8052141c289803504c6053c2b985710a1e050c08e906d09be124c2d181b9095a319c6118b8b1932049c23f836f101504762ea811d0a0e144c01a826300fe15cc2b881430ad232440748bad037a1fb208ec40d1836321a03fca0f006b08d4014829f0ae615c42ae85670ad20b74164808f02a6047426789e100fe422485f903f1436050c0e48011006a422c07a8bad101a208440f840d17820dfc838407f846a133c2b480290ace0b74164808b011e15cc2b885d305c200ec07a814100fd0b862b480290ace0b74164808b044227840a98211053e15cc2b8855d0ade050c0fc803f211603d485a8bad0a3a1fd440682e11781174e0018b4b040a2d3a2e7c003168227842b9857102862cc4093880c899f047401485690ace0b7416481530ae615c42679089217e40fc0a181c9006a03d48428bad0ba61a2c2ef85d50152) (ReplayFast.packedGroup 6 0x18140be8e6b1d6e374c36284d1032e1b5a302c74d0a62089413c860d0c0a08f40cb84d10f691be60e4801d001a062c14f86e5003a0684036806b1c2239aa374c1c9003a00340c581a10aca01b437486f9044a130437e8279053e1b9472246fd8a3a2ce2096cfbf04de1cfc398801d034206ec37e82dd0aca14743a786d91e3e1edc05e84c300e604b42b647b780d201ac6d58dba8dfb06ec137873f0e6200740d081c9001a1edc6db8e3b03161a2c3a786fd0db23edc0cb84950f751ede39881bb1e3d1cd60d681ab1abd0b7e7df826f0e7e1cc40e48fe7001a00740c3873505be1edc00e81a100da2ea426286e51d8207fc75b473585be1cd43db801d034201b416e8ba9098a1b94708ce451ba61b123dbc1bb0e751cd616f873503760724034800d003a01ac5d484c50db21bf40c58f3f0f6d1cd6037806900da01ac6da837b1cf10b7e034806d00d60b7c70887351cda36de034806b039e072c6db47358e6a1b0a708c2df0d860724006801d030e38ec39ac10b0e591b96372817d0e69380622a84689b8f01b47008dc7024e04a47084dc79c0201a40368d97024a371a6e9c06900da374c0938e849753160479b86c30e5a01a4035810b16fa2ea40958bf69fcf023c0378567059a00a279fc07302fa36c278fcf3f0db11cc614c806900d63c9c08680bd019a1c962b2851d0e621c9439684c31e3d39167628e4504723ada7ecc36f08213f161cd83ac9ceb0dbc2594e6d9b6a074c73a4e3b80d201b40358db11cd607347364dfb801a00740c34dab9f6e08e46fd8e3b025636aa7dfc08f0036039a7dbc06900d639746ff812b1b653ed65f881f89f5b131c0fb460f8cea183a72fc6890cca119a700c06900da01ac6da8e5f025638027d2c7a7055a1d2a7d1c1f91e83003400e818c983330642584f3f82161e7a77dc5650c39372e2b28e989b7701a40358dcb1b7538562128fb09b973bec70a81291b95398e30586029b7736ec7314f3d897a1d3a79bc01b001a149c0684f35884a104a793c06900d6106c0a14f1f87de0e6c61fcc3f0d0d31fe63f83aa9c0b15fc1744dbb9c0a04ac6dd4efb824a049c6ce4dd182523742432c16f0345214e432830f10a53abe2af84bd099a409a74cc4bd03761a7c83e827882eb05d40bb851a9c9f393c21e84431d5d393e7c584411d5938b604e81e120ed359e0a5828302313406299858899f30d3c7b14cf5871a0cea679c1dd02d20712356c6ad0d1933c67d4855099d71154236476f86260c343b74ce186f60ddc6cf4243a15a3e7a0c8c191065d08ee11d84ef0485337605280a91b1d336605b902099af013423b818c88c3118466ac5490a35334e04681a30022019a667c1490166039a2f1c3850bc533260a58283058933162588cbf853e06dc1434cbb89d6161a65cc09d20ed32d61588229050d32c61568f9f1f463ff2657c29f05c532ae0cb8efe994f114c2344ca387320f841d64c9f8c96197a64dc39919353276229904299370f842c583ad0c7a1aca64cc41b0895325620c8580992710641e045e385f60cda096c5e30259324632e8678991b13142c04c8b8a460c9e14d84c70b010c7618e8013064d321e28785809907011c17a831e98ff19043524c7b8c76198423384f5075531d618c83c898d70c3431e83aa98cf1a24631c6750965317e328909b0aa131661ef844898a30a7c1444c4d884a1052623c64118871a5c2a74c3f8c7a0eb261dc52b0a9d30e6347854e98670a4c2c04c2ba1660b52612c3ff0891308e1ef8c1f819a0f0a60dc3e51821306633a8688982f03e40a04c138436138a608d0ad0a9d30362fb85ab8b561942604c455096530161cd841698070a0c8434bff801e061a1abc2f306ae3f32340c4830ce21a025fec04717492fe6024818c8b7f00cc5fa8a6f20ba16fa5fac12b00e92fc6292818c97d7106c0a34be580620d141988191832201725efc405089d2d6e03a8b5b02b52f7604f8bd980823ed25eac23901ad184e1b4806687ef02941e780d907ee184c2ec4bad808e41da5c6c4dd0b012e2e0f48580968310742c04a1b8a8e165a17fc2ff05fa146a0bfc2f7063d02065c58a1b17aa02045ec817f1e6120ae26a85968d4f0e6c208417f9cf20b740bf81ad1d9642f46f2802b0d4e38b4024882b07023cdc23b8189031a07240128b2b067e0d4c19183bd1e791a9e16e817f035a3b2c85e8de5005639e409486a71c9e2e342ef905f1d3241fc2f38bad00b91a9e0bf81ad1d960b7485e8de51cf204a405386a703261a420bfc29f1cf2326c64e821117ba05fc6f2802b00b616d4839882b00ea130c5a08e9882ff38b40758e4f01520b7404e90bd00863b2c0b1802f0b761a842d985b50b7208d482e85cd0bde17ac06c817f021e044413982c502a63cfc74c842302b505fe091807d039205fa5eec02d00b616d42e48e79014e2f740604b8d971a3a64139813e97bb049474c4bd997aa3cd41058b8a9057049c74c46a7805617447e390730b9216e403a80c300ba0724186818908ee3cda040cbd51cf22e2c50d8d6701023cc404f82dd01de03d435382211c9e38b46f281c9015200cc0948e9900ea170c2df85c5105641842e685eb02a60364088815b08463cfa353c0f51c5a027c74c812501de393c054805100d203ec79e8a1f041a3cfc5b38f4081032f546b38b8b1e6a3cc473c80f51c5a)) (q (ReplayFast.packedGroup 6 0x30ae3dc8d151a06049c68947b98f72341c0948d308f7304ac0928d048337066c3d6c5590f3f1ee4201833f00ae014400c800b0f3e1eb46ba479f867e014400c800b06920d043cf4be5867e156402b80510032002c201878b0932127c3d5832306562ea637d8d748f6f0a5c10d82e88f5b0d241a7849f06463d7a3d3c05300a203f23cfcba91ae51db602b876d06920d3c719476d80ae014469083411a3d1bee1a4834f1ebd1bce0c686e7899216020cdc76d00ae01443d3879f04da1edc37986e7033612943d68d868337015c02a84a50dda0d2424c86fb03363c623e1c39907551ede02b80550016005c3dc87b706923c6424f81ad031a3b9a3dbc05500a2356424c87b68f73129439047a78eda015c02a80510016005c6c58f211f220d243d381ad0ece3bb23b6c7b9201a12943e1805700a20064005849f0eda0d1c1a9834d064235f25d4c49f06452e861768be48f8712943e14b3980ae01540288d5714b73aec0d88ef88f871eec02b80550ed6110c749805500a61d941e78e3e8f77015c02a8051068e0d4c6ab47b98dee1e9c1f386f28f6f1c5c0cb87368f6b06ac0d68d708f670a7c13347ad89321bb419586fa8edb1d1424c876c8f4f1294376479f812a024c2ad853f086d1e76154867f05a61ae630d86b88f2b16043c6c41d063d1e0615a829105c91df602a8053057e08a41334771835e06b4768476d832e1dca153c2a704791d9e24f818c8e9f015402982b904b91d362bc8fb4821316e4311834902120cba3a5c1c7038208a43a4c29305111d0e1768343065d1cd61c683368e63123c819472585ea0dd238ec5470b311c6680e81a08227103408947158136019a388cc2b0aa91c3e3448675095d1c3633a86528e170a4465a470980a6014407f47078d1e198423347058ad20a442c046fd89a215142cb46d9897e1b6237ac3110ddf115423346eb8836113236fc5470572166a36cc30f08cd1b5e257903b0b0d1b3e2be857b02862e840a046cb884a1042361c00f14b5076e260817d042a076a35fc2a905a918467b38d79068a3dba0c5c60d012104b6201855a812304b40488743003a068437581930e1201bc034800d00da00747778ddf1e0a073c75c818b08ee18161bb8f00828b190c1ed4091825a1c6430881450c0a101c2ad87110122023c2a0853f0e1e13641668715099a0ab47ae4605825a1814047806d0d7e1b640dd84070ab614fc16686df055a3caa35fc12d0122023c03586bf0216101c2ad853f087239fc36181bb0f2a10a43e146c380da01ac73b46bf825a3efc35f86c303761e7a35fc6bf07fa3ee47d246bf853e1b3c302801f00360e9435f46c3811e01b479582cd0a7e07420a2c6110c0a051409687130dba01cc36181bb0f811b0e034806d1bc518460a2812d00de01b430887130f461b0c3e046078a8a181a308c6110f1a12941c987668d8f065c34046c586f60ddc6d646118c220a640968091011e1b1429f84310b2e137c17446c5853204b404782cd05c5184638c812d0122023c03584310c2214fc16686c51cfe3d6c1568fa502161b7a362c6c50f3a109c3d346c5884610a43d946bf8036003417182e70dae15fc068840302062f741e04611825a156c201812d0122023c218806b0c221b2c3c086c70ef9184609686bf094a156c1ef83990c221b12367c01d03411afe048808f086201ac38686bf0e161b1e08584231cfd1b163b685210aca130c1868c7e8c2301a400f800d003a0c7c1c986c700e6127c3b8818b0dde0c4c0be8dd483a3101c2ad4145825a1c140a286cf03a2184436246d18a5e306a308c74b021601a403580731b7107467df812d0e0a051436786d10e5a1474034806d003a01ac08582250aca39dc6dc8e3d03a215b4308827b0472068473846d18da204b4037806d0d861b6227dc4fb0dd319041d546cf8c0a01bc036879d0f5a1b0e0dd836f1e610516382806900d61ba436186cf05320512367c7050dd21b4428e85650dea1a7c32686d90d9e0dbc7cc46f5897a1b62361c43b0dea1b0a37cc31307551bd6034806b021a02f439246e98e0a14742b286e91e7a1a7c326874b021617dc3a446e98e0a14c428e856509861874347854f07d21e5411282ab1b951aee7098e03024e366a096c26f0e7e04b435d860d0e0e14c42b2851d215e12ec38846e580d20034036801d031a07e236bcdc71b7609d43db46d580d201b40fb81f109923d0235dc12d0e12183614b806900da086c7d6412d825a1c720a2c41d019a0512302c2991e4d0b7e70681271b2504b6137873f1f7e01a4036806b0e6204b416f86050d761bd408580731b69181600e81c9001a061c306801d0342021c006806d1d6e1b5476081af0c0a351236ac06b00da39ac00e81a105ba3842306c01d034201bc034806d0c1a1b5436b8ef306f6377236bc06900da06b439a8d291a160b746b18d390472049c36246d581ea371c361460d810e0034036806b1cde06b469986058942019a16fc12d05be09bc39f8731003a0724006818b0c0a183436b86d48c1b072400e800d0316183435d86d78dca01b40358dd31cd51836260806d00de15ec035817d1cd63b2c7678f1f095611a433485fd03ae0844271460583920074006818b025a3efc137873f0e621474047806d09961ba437c86050d260b343dc817d1d8918160e4801d001a062c0d0806d00d6) (ReplayFast.packedGroup 6 0x15c0298e41014a0154749802d067e41fc2e585bb01863a2c1d388d5069e3aaa0dcc05700aa3a4c0918d1f0372082c75241b9802a015c6b38e9700aa015c1028e928327015c02f805503fe3a4a02fc1e900be06541d7802d067e015c02a8053069e0e4c0ad85e920fe172c02d8785037241d472481931e2106e602b80531e9639440c9c8d5014a0e9c061405f9a7e0e4c0ca8353069e064c0f481e5075e00b419f80570032002c37880a500be0b740ad85e90b9641840618a6f074e08d418f82711f0a101c5f2405f83ca064c0ca834f0da60ebc19f86f1014a07a401680bd00ae06e4167878d074e107406181470b8e017c85e905d0b722f542dd8ede8f1b0cfc0ca834f03ca064c36980570032002c18f820b1ef91b4e02b80510be60cfc02a8019001631e43698f108de3015c02885f300a600640058be91ca61b4e3c68bb8837300b402b8bab02b206e411c85e9035a3df42e58edf01860e9c46a419383d207941d780bd00a601440c980fe87bb202c2ef419387be06541d7802d067e0d3c369843b07fe101c36486cd0db60e64297815b0a9e17a4346907f20c2190c02d83dd14de064c02b80510be6015463c8f111af22ee20f4c123075e04ac02b808900aa002c0f48ba51bc107a61d78123032a0d3c0f483530256079402b80510be60cfc5c48df5172e37dc6bc8bb900ae00540ff820b040a3d246b38f2483d3048c02b808900162ce20f2c195075e015c19f8089001615fc0f284510de207a4091834f14322ce65d28d1e83d306541d781e50afe1144226842103d210ec0168b391a212fe62f5815a96730a6414d80891671286602b8019001628643de8df48de315fc0f2844d084211441d780bd01260054038812b03d20a54810810c8c8f0a9469341e987be0ffc20386c90d9a1b6c1cc852f07b2191c62141e59a7e07941d780bd00ae07a40868d1f0da70e4c36941e98afe15e42be819500ae01442f986f107261bdc3c28bd103d107960ca805700aa28645fc8de1072607946918de883cb015402b8de10afe15e42be80510be602245e886f7044206b40f28dd69a7f0ebc3d3c0bd0f4d2fe61d7812b032a00b41c9808916b61b4c68881c905322ce611083d50f0928660498089002a002c09a8bf900f91eae10682051e7507a604481e88f0b35c402b8b390edf06b476a43d5801628620cac05100ae014c69683af032a350405280d920c217a41c9815b024604ac687805100ae1dbc1ea8d648edf014402b8055040a355a1eac089001601f402a805700a2355c0f081ff1add06560288057067e0f540ca8d87069a35f422880190016106418f419587aa0ffc0ca46f18016005c0f68186832b014402b80551aae0cfc00c800b063e35f43b78495061a1e140ca86f08f53014c07f46298a2a0f1a1eac05100ae35d40298d2d1a7e361c2ac805100ae014c6968d3f1a8236ec22083d500aa355c3d78629061e1ea424a87ab032a1bda6ddc05700a2025404984311b1118a62a7862906a934fe1e683e707d6066c3d748279a7e0d046a0476d868235b21d7c827075e015c028876d1aea1e0e1a08d728edb1e0c1d780f90ed91dbe19f876e9b57108404a809300a6014400c8015099e0dd481183d300061e2268ac57f089934465a7805a904f0d3c1a483af0f06015c7af80f91c650ebe3c1833f0032002c18f83bd1b560ebc029805107fe0d2468888271a292e2e0448bd1171608826d5cdab00aa015c71581ff041a38c426f8e389b5736ac07c87829b6f024c00a90211b5b0a5408d4dab867e0064005831f0f060ef43d34d798032002c1dc831e9a5f0cac78c4b338a5e153a3ddc30d0f2316b41d54783875e108402b80170f22113c69787830f760d4c758834f08822ccc7c24d2f8842113c1a383491a5d3486210844a8f23015c3c8834906a638da3c8c05700a21e446904d63869e338a697c05300a2350c697882788820f4c3c5478380ae014c0288d411b0e110c69683cd0f150ebe6b18349075e34743c18d6306a6015c19f834f104e3e126b8c211035e2ce26b1c7831a3a0ebc19f805700a2358c6c3834d104e35f26b1c051067e0d1c1a088271afd349e3568552904f209c2284bf985260462413c01900160efc18f4783875e34746b18bf901f20ffc1a080511ae60cfc69345f5904e175201ac0350be91dbe3b7830f0f052fe66b18bf9075d1df62a3877c9ac734741d7833f00ae03e41ff8d270df534e61a48eaa9a4f0064005831e9a4b2d3c2dd4d1d87261cba5fcc05700a203e46ba4b3397f2347459947bb80ae01543dd8f1896670d4c77343af87260cfc02b805500a2006400583af1c5634843b68b33064211dc68e8e2296670ebc02b80511a420d4c71b876d067e2cca691c1af0ded34760d686f6875f0d241d74b338032002c3dec3ff063d1e461a38d22875f014402a8d191a4a34e41d7820d1a4d0ebe028805301fe1db41ff833f0032002c1918341080e0f7c6888791065612541d747918996014402a8d1916661e5c1058d1d0d2616543cd43af8f7a1e143c883d107ae311c1d74d3980a2349404a8093086134ce22a84b908d118a631486969a631b6c0ab87609a53114c2334bf988ee2fe246ac019001623525c4c0891711347e68f8e670252373a68fc12b024a36fa689c5251919341e295858683d307a41104d0581a203f265acba50f71)))) (q (q (q (ReplayFast.packedGroup 6 0xa2a838c4550a3e153484486870cba41c2845d08b113d431e0db8c08a17f00440d050bb8ac241aa85cc56120d6261285ac45712ed42ce25c84bd113140367cf900c9c7f115c2668e3ea16319dc82c50a787ca0fc453e4c7f8a4231fa852c991099a26227facff5126d428e2668976a14314fc2cb509f8a76147c8575067875e419a849c6650ddd42462cb84cb095d42362968550a1172264369889aa113158425d89531c4641a2842c0450109420e2b090758a3a42ba709c4bb0ac2147470950718db2126c49c506d8fc241ae18984bb0a421a943438de30c5a19741c181cf167141a6344867520b1419e8328374875f009400983aea0cb0234820505988ae13342574eaf853e12ec2908eaf06264152757c98513062264757849912fd415622a85611cbd414625d904f862611542b085211cbd41266f18fa50932260a822c29104520ac41445043897e130c47650418442392281fc4c31bc10ebe18182f5075d40c623c84a1063d1d1602f874485f3055c17c502f86261bc2816c97b204f0e4c4a3500da02a24223c5c78b149d40162b0852112f625f429584bb182240061f2895c9feb13344984fbf87de12ec7df4ff388aa3f9e1898fc38de23ea461d4fbf8a42374a387c4cd0e1d3d9e17a8fc306e91b4e18986d29beb37d47b385211f4a37a44c38fb7862612fc3694fb5857e3eb62a3859a9f4b26044bf8e79897639e27bdc3130f8539063f083131c8111862b4822908c13dce18083749edf158425d861c9ecf260c6f4898c9ebb20fc4228841099a34025bdc11b16f53d2608384149e7f25344a8892711fe253c4ab895512b2109425c82a90d353cf62928c328ed7017c3b54f3b84e203f279bc56108aa12e4799cfc108d11c3e2b0845509721c3a798c1571d692b361f48acc986715a46194f258a6a10a42d84a57812e0b2a528c68f0c9e294232cc6590889294652b8f9914a13c7e33c865d0ddd3be628e851f13053bce02f87788eeb017c3ba475980be1d6276fc52f1b05302625c8c089d9f14dc15485889d970c1c3774c6393062644631897a9d830afc7604ec59422138a760c5470b3d3aee32086668b5716ac7374e2b9c561aca755c3ef07e22a42752c1490166046a74ec55f1c253a5e1f2896298c7318c7374e8b8d1e1552742c4f518cd39fe7d78e6e9a7b156469e4aa5884a109c5524e7988ae319a73bc3e907e629c2737c39b0d95317e1cd86cb0a56317a736c53f105539ae1cd8c051fea0eaa720c4551c82119a728ce51105539a614f8d2699f331ec34746c78a4220f44b5898512fe241c1cd84570a6613343634a6999f235da523ca61148e29b452b8a691c0630147f990149ccf004c0c64e5189fa1602631c45518c6194a724c38909c52d7e5af81029c8b005c0e34e41992212ca356c6ad0a9d38fe1958480896b115c26684b49c7b19bc33c84b29c7705a423c4e398a5e259a71bc3111fc538ce62383aa9c63190434b90149c57426c2a94e238a3a14844ab4e138c3a1a3c2a94c678ac2319a708c05f0e41380e1f683ef153d37d64a889551bd3147c6f14dc182de071a513c53f0b35288651084cd144d30de6e0843d088630da6f1c561097211546334de18abe37762958c109ba742b42aa4dd1930612e44c649218aca15844904dcf87de0f844b24dcb9876371e7cf890e9b8330d42208cfa9b7f09c46654dbb87da0fbc4a34dab8abe15844c74d8387d23042658c53719611d362ba874c967312e459c46f589721bd25fac03317e92cae0158b2a8d2714743494707813a1c1a675c4b919d535e6154867e855f027c1574d71813a412233ec2910cf91dee2b4811f0046413404b8375029600a230fc09300a2015c2f980950ace36ac21c861e891312243bd471580761c526b2c14d017134fe1c583569a4703341e34d1d8452097a688c5ab1f31310e15c871c985f05f42608ca697cb0084007818c9773059c0d24bab8a32098a5c5d04500b92d7e5af8104886b0e3c0a9859508692e2602480d096730c4c67541e983d237447344b258a7214bc29a8b2494b7152419c4a1b9faa07747ee4a1986a6110c1ca41f5813607d20f2c52b03c9235616682cb05223f5239ac48b0e69202e0b781c08edf296c0d7876e8f7b2e4c348478d8592286c16243278f8e1f3c0be87e084b7106c193425780de014c12d8257203a146c18180268f171e2c52283e514c51e2e1f083e914911e160a782ca8eff0a64171477b8a12140428785150edb40740d1470783c21bde023807c8de312fc23346d38a5a114c38385508b9317243bf83e90ef517261f783e50f15170e1cd83aa86131a3c1cd830883cb40b42c3405f83ca017c19f801900161ef468e43d5a02215521d7c18708f1017e02f83af07aa01442e181ff0ed9170e02f8051075e137c2e1820d07a9170e1a08d8287ab015402883411aa90ebe1a4805e861318ec1d541eb8e4e0cac39b41e9825604946e041e5875e02f438441b98a16146413341958bf616020c9cf7b1ee612b4799407586220f8c7c2405f832a0ebc02b805500be3a8474981931d3a01d406181eb03ce3a2c0d6808900162e9402b8c2f00a217cc5c5841b07261bda061c089001641da03ac05700a6390405280551d2600b419f80190016373c0dc81e50b8601d40e483d51d1616ec0b185b50b4a172418480c31d560e9c18f41e58372) (ReplayFast.packedGroup 6 0x25c2b48aa1052a106c7284aa1823634547ea4a91814e41e437e8373105613f428688170046025c1b684c71866106c08d828d151306dc6fa4821898a419a40bc817014e2084543ce6d20f12086053882106e30ad41b8859c904313140538fb520f20dcc724802306060bd4250847904e21a0c2058820902f029c37e9079071220ac736859d0a1a13f429482b5102d20867da8097103b039c081481786e6004c01290790ac214841b684bb102e070484586a50caa41942be8fd5020e301485d896a902f12ec1b684c7052630cc20f818d102e115440e8679181206dc0fc81371fa9207632e831308cd205e4ba898312d6257c1f78d108d8f3f0437740a7814e15ec22686c70fa2029c3638499098a0db457546f992d20e4c49e46c7814e13141b686c7102e2602363c36d014e15f426384c50df21b1a406c1a109251be62b086f9101a41ac44f480d8ac241ac44b90d911291be686989828d8f0db485c40a78df2029c36386eb0fc51be605386f90fa312944bc87918726251237cc7910fa21b1c0538791103a203437c86eb103d1be6295839b0fc6260420d844907be153c347863b0df12036375880c903b1bac41047bb88be38ea3c8c0a706da207424a84a10f221eec577839315112076053836d103a2bdc58e8b1b18be2c223ddc39b150e2c4c5488eab0f76154a543c39b1cde317c701865118d62a7a3c8cb03164e2c8c550839b1d561e4240ec36d102f205c4b7898d18be25e240bcb03164e2c542b1839b07de202625f84b5862631fa1eec3ed06220eaa053c0a70d8e01bc1b68a87219e2bec86682910dd641e41b984bb012e0e2401280230932070408d8fef1faa3fdc286855b07be12d473f839b07b912d640e8809096a205a57dc36d09322bae2528fe6896b0e6c2b0852108ae13342999059096a19e4358866f21961622543c0a70a461b1c290836d052630cc83c8373012e0e24011849f18261264543841b16f606dc6f18e79102d2a1e149836d20f20dcc04b83890046304c24c84a515f641442b0852109762a1c5759069160d2bae1cd85211c292a1e5758393150d2bee58c8afa9fcf12ec5b98e411fce197c18986ee9fcf193433590c89c8325d462cc39312812dce4be85ab87262522053c5ab014e1f4686787cf8a4a0a4c619841b20f20dcc04b83891c92008c18182f518262dec0ee847887bb1f4485d8808814f029c2d586c706da1bac2b0906d0f9d029e5b985ab0d8e0a4c1b6907906e612ec04b83890046304c1ee841b08920f7c053898312e20e6c73f40a7814e31621eec4bb16f606dc72040a7873609cc61d868f0c76193c1d683ab180a029c01c83dd021d31664b587df08aa106c62c8fe696e716ac25d8b73209e2c7a5b9c4bb0ac2148430e868f0aaa0f7c2274b19897615842908b190d4a06dc32a8b7b180a041c5b9828a95f7414457d4eaf897a1a9225ac45707361584290864f0cee0a8c6028eaf09693e3608381b71fa9205626685330b0d16ae40a85ab06da41e41b9838905ea1254250900512e225ec8528947084a0c347c65005a00a0fbc62f8c3b12da1a3c25d90b0902b20542d54c63873631fa40ac973132225f41cd83ef092a12844c589490f230c343c890148b5716ac6318814a1271a3c63dc31318f53fce2148ad298c7424c14885610a420db485990d5130625c44bd8c6308aa0e6c7378425036e194432a870b0d6e243433f8537053e3fcc33750d98736115429585610a4239bc21286510ca6195433786750d6e088c6048cbf2025435629590b306da434c22a90d518be225c41d90d782fa3eaa86ac96907de3f9a869c96b18be25d2849d0b3130a25cc4c8897d07360fbc73fc31311cb424c31f83aa902b16ac363836d102a23941cd84bb0ac214848698e7f2176225a869ce1512e923964b590bb1129205683c8373004a070404b84bb0ac21484037836d11ca1a7c32690d3180a2054083829516e63fba869cb1f217623da472cafb2176239285cd0b9114143467249078a1970a7c7f9c223050d16ae868829306da16ac4c1897112f60e6c6e790ca8b570a4c2d5897512d20e6c80090ca8b570fbc7f983ef0a5616ac4b54fbf87ca2b6240ac5611f7e2052868c29306da26144b9899112fa0e6c1f790cb89720c4c1d5863f0cca18ac33a8b39070630240bd8071036e07e2363d0cb0d8e433e1d78372a19b419483c50cb82460a4c83c8373012e0e24011830305ea304c5bd86c708f241260ee8e488d8f1b1c1b6898f0abe4122844c4bf0c394126290896f13020e6c25f83130d0e1a7c344863d0c9a18ac1d88c0502520e0a757c1b7219537a6083828a917712f445d4b199bd239e458c46c78d8e048c037907906e6025c1c48023023641241488c131fde0ebc75750498246148483c906506e6008c83c809706da0a4c5bd81b7209239e424f849513111b1e3639088a197041c1118fd48d8f0a442b081231fae41e41b980970712009401183031826070408d84bb075e1c2c7ea81a104461434249904f0d8d4226828908896f7046c5bd50c9a0b225b47378976a11314841b990c9075e4222864c12320f2025c1b980230976046c149837305ea0c0c83c80970ac214841b686872136432424a84790942432c165828b1b9606dc1f88e791285432e149822914363922864c521211325ac4c2839b1f6210a44af4b7b96f6)) (q (ReplayFast.packedGroup 6 0x42c256bd011050d2ae655c90a715ad2ae65538ab907d629ca56bca9307c62b5a858caab07ce29da857c52b0a6214b44ef500d883a033420187ed028e2eb404d900d020a09b4667509f931e10944b7508b92e20fa44ad4cf18a7e0ad47d28ff9071e10c40478cf0a0e341e4836c38707124282834c41d07be1be2833c5630ac225ba832c53120b314bc4805051a0a225cc2118966a0a3109c212895aa09325a47d38978a08314746e9503b80d601b41454ea9887a110c7544ea79d4e11047c15011845e08c4013500d828e026c07f4fe7851601b47f35005856a0b8a7fbc2950fd92c062b1856116013fbe2118fb099e305346784fe7856a3fba7e1c229057e151c71d82668fa70a1c3e9851a9f4b0ad42cd4f998d3e19347d34f5b86de1b2a47ac4bb098623d2631c41d18c53cfe2b1869f0c9a10742fb8eab820e3ffa680c3e907e62a0a662c457099a33146804e6d8976130c4794de9836e37a2646c41d052a14942b48c8c9c93107406684010791390606681469c2b130c4704a4d884e29326c1c1071f4d33c60a98fee989b14c46c146cb8ac21a7c32686890cea109462686cb020e13d427684b30b6206dc6784df582da061a322c54304520a543224c6388061be2609c229057e0a22544c229057e0a1a328c56318c51916143880b15110db617a837286070f6432286508603029c635830106061f444c6430386020c0c4c084bf12f225bc28e836d18250c0e181830106e60dc4821897906da260428f896f1827158c6094c678abe14ac1d7c4bf20e90c0e1b99079014e319c17a84c7060611e404b882b1c9214340ee83ae98cf41e41c48a4706e60bd4263830308f2008c8248293098e025c293856916822dea62fc4250b61304e34f864d1f32258a37cc0cd079118662638c3287fb06140c180268603029c180861908320ff42244619860241e424c84a5093e39b41b68e4109722dcc37c8619182531461ce84108c33109430c83931285304e49f897718a22572544c26d1a390c060538c6b0602029c1b6907906e6025c54486fd105614344b8897b1312259425d845708460e747cc86530cea12cc0db83af1df23ec21d7c0230a4e13141d7828d1866107408d4a8986020db44b8897b132212ec21286191312125477c825912c929664e78a5905522c12385c09d09c51a6e214842515ad0c0683c8301105614a428e8a8886030dcc17a8301014e317c6358e5120f20dcc0128389148e07043858a6109760a441818023012e3f5c037836d02363fbc70a829f18ce304c548897712da109434d4c67930a2a444bf4c5f814e31ac1b982f50602029c62f8df51ca2115425c829306e6008c83c80970a3a0db46334e79884a24b26fac37305ea0c040538e5120f20dcc0118c5f0526025c5bd84bb06e60bd41819079071215841b68e79092a37d273cc1b70a3a0db47d284c708f239be0ee84e298bf0dcc17a83010046009483c80a70382317c728c41d1a45317e04b808d18bd38ee40582869c2b380c286880c9c0707047ea4df58a3a1a7c326896b12ea3e644af4d158a5a14bc5724c6796f606dc6334d118a3a3042678c29f051531ae20c8c2498bf2dec2be904098a314d422a84cd20b20cac33c86630901304e450851d1e6e05f44224b239f52153a58cc04b064122ee25c88ba962b10041e14b13a026041c6284371898a0eba053c0a706e22552581c2a91f652bee10a8fb29523133482c903b1a010dc683c83711cda1264053836d097625344ac8953129610a430c44618a4615a411485430a350dc62308a6106e11eee3dd81c0950f25344ac8891129e254c25e8a8694c3131483c83730712304c1d7437188c20dc4053836d14c1232e1ce88ca951312ec2b090ae950f109430c4a618ac2255c4ac8951097641c2523c4c71825205e80885508f9f08a4147470f897233c437746d3873a2aaa230c0a712ae205c23086d316062542369c0a71f6a23fc37e89530972158484f4461902e029c2308951098a1f3c410446188aa029c4ac881712ae388c4a6836d20f20dcc04b83010e1e254c23086d30852252a230c4610aee126c224893907be0c3c7e14817814e255c4a6836d129e205c37e8953211a1a3c3278f991295205e053894d129e2564212881706da12ec24a861912a5205e053894f129a256421289570a56388c2b0836d12a212e42d88de31e7e1a9414f81b7045219547a4828e8da7256449388ff05960aa41388f5a8c33416481d8814814f0db405386fd06e2205c3698525098a20841498c3320f20dcc04b8389105639b4724802306060bd42ce850d0a5208442508479053e077450d8afb020e186452346d3814e2a1c3694a5189821872369c0a70dfa0dc440b90791056143427e85290712167414f8a51208626044c686d3130d294683c809706e6008c1b684c7186639245288a8915f52946108861914da298452885508c330b4c30b86190c9e426c2a88b1315ce3e645804817814e0dc440b8a8715222c0e29284c510420a4c619907906e6106c04b882b1c92008c18182f50a1a046c50d847891cb0c444724aa186221bd4374c6e90ccd2a4640b80a720f20dcc0128023152207045504afb8afe106c08d8fd495d70e645674aa189761584415850d1f6a1bf41b68aa10af615f42248fd507be041c29086a50c3a19543478c05201a25c2550c82b0a1a) (ReplayFast.packedGroup 6 0xe747fb81071f5e4122589c59f0da225f2579c59f15e52ade84b83da8c5b0e7431646cb8c6e17b2316c54f08271a3c346864f1f422c4c20945f788aa12e486b459f91c6167c1f4889312c6167c55b85f708db115425c85630a3e41a41838eaf0d0e18b432a865d188e11b22fbc8e30b3e105c56c459f956e158c471851f052a167c44e84c10d4a19542b182431216258c2fb8ddd020e304c4c746ad8a561ab22cfcab711c60a5467586cb1b8e304c2cf81070c9a224a6e3c4b90a3e0a546f084b90a3e3cfc4b3459f883a115425c85630a3e0a5460982bf15123f0c2a3810709ea03340db80f307860e5c2cf46cb8972238c28f8de10d9533ae55b8b0b11c53036083864c963f10744498eab0c992c2e28f8b0b1fde2402585c4b90ac6147c1214aed8972147c6f04ad987d2373c4a54ad3884e349a0a2c1450d192ade55b858311c6147c20b8895211613048484ab7956e32344b94ab791c6105c44a88e7a11633c2471c8e3082e147c4c68fef12c9238e20b8970905312e456c464d87d2303220acceb06de197c32684148d9712ac368829512b20fbc4c78e6b12e5163628e84b90c3a1a3c6e344ab91c6105c22d86d121a62c7c5858abf0a422c6c47784bd052a2be4365858d095620a456f48e3882e25ec20b89d90a3e1b44869829511ce23dc47988e308aa1b2c41488d891cf105c4c684170da227644738295156e147c7ad8970956f191458249d9898212e447948ed8506099a473c41712ad1b467008aed11da116c55b88e7161212f42b0851d0da22b4a476ce0115da116c4a889d911da158428e88d720861b424ecce0108b62bb44a88295209e38ec78f8c8d13b13c7e1f7851d2086090a71dd04f07de147425e8e3b057e151c6098a89020e06dc3688c1109d613b42cf8ac89c77147425e83ef1c7539fe28e8561097a38ee12189069c032bb422d8de3882e260a2cfceaf0d3e195433584130b3e12c2678c4c10a3e419c85c4cbb9e3e431a2cfc4210996167a576caed129e2bcc28f897912ba158425c86d095e7105c4bd4aed88b6410c5768af3191a32ea662c243121532ee83288b7a0ce0fbc45b4c4d913e25c4322898c95e72bb420b89651b9e26341cc8e7e896b158425c84b495db105c4ab88d1191a2bb2468c4c109722342576c51f18992b662a78fa91c0122de28f8c108d8f22dc32f4417882e1b1c22d8974882f1b1c20b89788c8b158465d44f5845238ec68e44178d8e0a5420b8cf112fa25a44ae851f073a10a47d844178d8e0a5427a8de30452191414f84170972158428f869f1f4219ac6628ad91e4a257256cc49915d9105e25c85610a3e2bcc56c839d0d3e0dbc32684169bc71b1c28f84b909ea24b44be8969120a25741548f24882f105c7c68de289eb41ac08386c70972158428f869f09ea25a286cca271d9610c2835cff7052a148c29f90e70446436422a85610d8e129428f8969120a25744a7893f073a14f41f1831109f53cd627082e89bd30f847bd48298d3e193430e86b10a6a162c2fb8829053e041c111828899770dbc835458d884a148430e858d0d6232ea2c6c4250c3a1a7c358864d0cd6163479a84b1053e37a208ec425023929362128a4c917b133445e50c788aa12c2827c5630ac22bda806c19709053b2e7fc838f144d316638684ae8d8f1b1c252845b18b11b1e82782950d8e25548068c628d8f116c8218ecb061e158428f86c69d97116c252904f2086158428f86870cba24e47658c62a09f129422d8c592086413c3c84e6b86de0c4c2e18e6b0c7e041c33a90c71fa923961f688e49fdf0e747f750eb93020c4c32850438976410a873c5691c063f5401090e6a1d30bfc03f50e7804a0e940ba4f378a3e3cda27ac64d0cd613d259cc5610a423f0459c4b3d967a194a3e9c5690fa53abe2b08eae981b14bc60650e58a3a3782871c38720f14386326841289eb0dbc7d3841509ea108425784cb2141437e1658288a1bb008401283a4a1b30afc322479d842a1e7222dc49f08b531364aa88ff129615846264fe7856a3f9a869c55f0ac22c9a7f1c30d1fc5432e2b0861ca12337844b94fdd884242427a4ce151bc1116e250845a991b0a548654c0588423d2222dcc8d08b630148138c8d08b6301455c8fdca173090c4814fdda1b6419c7118393048623f2742d0ad1f3e23fa602cab9127e24144bd894f12d20c342988c04988f0dbc1c1843d039e3a142084c05988e170a543c4c30976234222dd0db191a2ae48338e2304520a542b48a871826041c7da8421180a3f744b890ad08b53f7686d90671f5e434a602c9390726253a543cc8d15722a1c86c8e2321b6419c11485690d4a187432086550d1e301422d8970980b436c14a839b180a19441d68107060e02f485c8fdd08f215ec0a0445b927a0c3480a8c7f08b625b286dc4bb09862272602cf35180a0dbc4c750d9927e25a447490d5861a1942543cc8d129a25541b78495150d434e1cd8412a19f0e6c7d350cd8022009418f50cb982604548654aef8ac6158457750cb857e3ed438e90c989aa10c222dc39708b533562768c7e88b7149422d8cd49c2b12ec70a4f3587363cd2474c4bb098623a2719c4f909de38ca559c5630ac22aca85dcabb07e629e285cc51708be380a853d0a7148942c610a82d2a14f0fcc51a4e778a8e09c26ddc39918fd2ae655c8dbb1cee))) (q (q (ReplayFast.packedGroup 6 0x79c24a90d11c0138ae5108b729c0314641828de399ea138a604d0a513192c7e84f8425099a25b240ec81d18121a4a40ec69303ca0a942128918861325f46118309163d06ce2628525036615a414a8b4110391da63b2864d0ed1207624a881c937f26c44db83ef137d20760d98569098a149414a89c3103a04726eec56904e208a420582f704a603fa40ec1b3098a149423b881c998b045415e80e502a92076023831f004a320c14a8715103a138c7168aa7027604dc146828b04521e1479d421784e209343a5842f022a085a40ec047063e00947f08c830ad20a544e18715024633c40d1813709b2025c1c7840b103a1d2417b90df049a2ae4662481d845209c440e4dcb90b60e4c44241b3892a06ca675c2a5132526be016805c933f33ac15289f68b8725642e189728f63267c4d747718f6235243b88eb8949329241528a08859341dc04582c899732c4c2714a33924606ec4c64a2392d2288451148bd964e06ec51941b3808e06cc65c88bc9b07102c0824d2587fe1142323c64703c930468578c10845708ac6924ab780aa2ada678ccf10b0122f62628d8309c5191e45e8647115d371e0a88102915f22bc26688b0917b22f445f4d838366011c6b5cb1320ed34ae07180fe9627023426c47b18f622c4a0d9c47703653496116802699e3407c0144ceb949a28e258fc393154506ce1b681b2954f068c01a8580954b2a945534ae59e0e3b740d68d768f2b3c1c1068f7883670a6c26285250f2a10740668581005206cc0a047958536131458f81f3008e1e5438a8525063e00940d180351386160409d8047063e00940d182f3003201e438a806915ca10841c88099081633aa572c40b157210bc790820d1f2928860f28d27054a2b945104b1f83c2011c3ca89f1898a138a4d7c1e51a4e26bc15689f0935f26bc26689ac93e327c426689ee94473fd4499499f8aa6349c34682a505523e844cf8815133928865108a2295cb157c2958d27054a34441c984bb13fd1ec60d881ab1aa11e5614d84c50f2a137c0f94795898a149426c81c7012e0e2401282c900521e523d2c7b10f4a108c3cd40c9883a3e7401380c90785298e5728a62952b2c7c54a90ba99d732340824cc59e0e3a8c7bb8edd1aee11046924c8d84e2313607280fe988f311c50445ab92f625c421285aa988f0c345004c2392b20c344a443098aaa25cc184895898372a8c1c98b1698130a9448d4c059aee1fd46f949f793ee10a44fa4997854a0aa44cb4a3d980a28f452483ed14c5301685383f107de28e258fcaa3158a0fb458b4a9587e20fbc54a4aaf92e210a44b24aa7954e10a45574b139dee1dc46b54a55949a29524f3c23305ed26964f382ad1349268615482a513412c3e21a815104b92896512839314012c2e4df839313a92b961c98a3c8b572b942d58969204d2b964bd81e512f9297e212887b87262a2a42ac86310f621c442a839b08520f8c2c34a559472295452f8a4f08520cac7b6492d925a0e4c4924ad9910a065c5874ab780a6024c164825c956715442a98d14948314b457248f98a3a306a417cf231dee3d0c73e8275123e20bc0cb88f89387106c2c049699c56341a478c07903ed239e0a788e3881603fa10cc29b00f208640fb48d7801600640288057064a0daa466ca3507d62902452cd2b0692394a2cfd067182113ee2998ae289eb022c165424384860474255c41b08a1090e08e83ff048511b622a84ae848711b412182290b3e12aa236c46d048608a411184ab0ac2115428f831309ea2254445839b0a6213ea27ac64519e111b61218229095612e42b0851f1d09090e1218955208643ac4b7424388da0a5473584ab048612e42b0851f1bba25ca236c243095612e428f8de112b1090e25584f5048611b42cfc96f0ac6227428f84c1198911b627a82951cd633c444a424392aa13d4255824308da233227ac11d052a106c7e18547057e167c27a42438956234414a894d1566090a236c295114a0dbc7cf868f0c9e19dc60481b71faa11b46c142438a3e090c75786870d12195484d867506de405460489c3036e1bf46028fd4895712ac46b48dd856a0b9426e859891af31344ab48cb9a9e06bc75e470d81f21142369c41b0da3101c22845878a6a2adc2c3462d880e405a2cfc0f308a112ae08e841b08a2101c08e446d8736232a22dc39b0da5105e3868fa6823b105c22d897508b6105c4c0846d082e116c2cf84ab08da105c22d82950da212f447888d711ba047429583e90c591b46255846d0a3a158420b845b052a17dc5648f5b15c1167e11488990b3e257a2fbc51d1dbd167e1f48e7e89573234236851d0ac2105c22d89072166090c1f4895e88db116c6f1841788da25e42cf851909561074611859f08da105c1148223120a14c44b484550ac2147c2a7868f05460e744ae4417882e11b44bd44ab895611b42cf8229112e241429885f688db167c28c86d1083a308c236859f113a130420b898d0452242c28f906704851b4623684ab0da20fbc4aa46d18b3e11b44aa84ab0da208a444e84c12126372a2c6cfeb05d111b62c688e3052a11b458f889488db1634471859f0452105c473846d1615163636888e3097215842cf82290a3e105c56c8de10b192bce2b08f988b3f167c4bc859f112e2bcc589852b0bef17dc41d4b138b3e25e42cf851f0ac212e4589895d12d2) (ReplayFast.packedGroup 6 0x20414c813505920b8c14f8ab91c4617ee30884ef9c4613bc71185fb204d0b2655c82c88d370fbc5438e9c8593020416484c5053204d471186119b5623d46e98c1a859309a416445fb9a4e10947a445f5a0f6136227dc011004a40c2164c4c501020a6409a82c91c4612540aec4ef02ba388c86d8de089df133c4bd415d8abe388c277815d12e113be51282ad16150b262628081053204d408e4137814a036209ac21b03f502060408299026a14942628705026e0b2427785691386125414f8b730d2640b2277c4c505120b9428b821b013a2eb423c42c9826a020426285250e0a04dc822813b083a0a642b489c30e2a42ac7ea828b0566238c11880e6826b020414c8715098a149409a841d0b02143c1648479008e298401484ef0b9e107414c82dd0bae170c2fa81ed1ffd13be3db8d7120ed0b260408525098a0a6409a841d0b023ffc288841d025e11dc1e3415d9cda13ec2128a250b6213bc2998e99164104d60408299098a04d424a815d083604ec09b82c9008e0c7c01285f5098a267c5d642c9898a125438a847908be17d41648d828beb086c0e381f285931c540e282c905ba071428b84e309b2025c13488d48593122416488e28b6f23d46d58c108b4722bc455842512d1133e4748de085930b3c07982c91572133c73d8d691dea3a6c71781ad0d5d133e6d58e2321b6374c22dca33113d0b2655c8ecd040e3b820aec4c5092a0a64167871500d2048c29285810a1e187c50785cf08f2320c01482dd0bae168c164814106fe03ac26780a908b610ec0ae85e720be044400185c300f207cc5b388650b6d170e81e85f48593320c0148fe1208d04d604082990e2a131429281350836270c507870d059104d604082990e2a1314292813502761604507845b81f22ae42fd4135892a020414c8715026a086c17287b704d2239c16643098c76308c2e14135898a04d2164d0ab008a0a6426285250b0217541648187043607f42eb42c9853205040f6c02500424084823809706ea00a20d9c69b10f62bc209ac04519e102060d980810612107429284c50ad20a544e1845b00f601a416490ab0306348c28c8f9d1faa017c3ba81070ed21daa040c309083a06cc26280cd078e020428a8478810301142928081061210740d983c70a2207b422687f120ed020618481b301020b2409a85191ca10d1651183451cf224aa1a2c51d103a2c7c4bc84bb1bc10b2620e84c50a4a321c23c4135861210740d98069008a0b240c18135025e0f1c1d18f9d01264082164c045061206cc0c3802102ce04d420e8715025e40841e383c90296052428588f701f904d618487ed01030c2420e81b3092a131409a813905360f1c1e4850b0a2a14641d083a3010211e20c9c69b159e109c5784081808a0ce46b58081059201140c38167215610bc38a88f701fa097c0738097217a0dd43088a59032620bc5518f2d1ac20d14797419393421a6c0c98a6c8c233d0c0fe8f2a8103011416483df008a061c0b390ab06721c5447b80fd04be039c04b90bd06ea02043ca8936810310bc3d88a550c22020247bc8f704e1292651c830d148913ee1c988c886130c242b484c50a4a0a544e18ab9061206cc22d8569098a149414a89c309f611e422e845f081601ec38a8a49020a04ec6194a498e2a01a41388a49018a2baa524cd2b01fe014c01344fb861206cc22d8569098a149414a89c3092a102c27d49f78aaa42bc3468fa10c023d74349890f1ff6262a349c6931a4e2c7c73544fb83c60a5438a89f709f604124fbc1e703c61c5409789f7051a15541148271177235dc5348f471e0e06bc42d49f78d1a3e840f381e3052a04bc146828b04520a7c1388bb91eba16ae6bb8f47035e3c1a27dc27101fe08a4125828688b715a42628525052a270c08e43098b56106c18483df08a10c26184849508b613ea46fc8e1099a237a27dc99111ea36ac7118dd288b736ac71189f7149239b427d893508b616c227dcb2509f52926323851d207d27de2cf8aae88b72924152845b188e31fa308c585054a18444fb459f8a56147486d859e9bc7097c47bc0f304cd22f615287a8905f22f447b44a9963e25ea040c0810a3a37842a986990c361a347d08693095222748588f5c8f2b1e544174cf1a0ee267e04e8cb88b5724b4184909d098a06cc24a8cf109c6132c55c85ab14421a142058aa5133e3ab41688f4c99e30c24646ca951b5623d460bd04113212a9e15282d48f53227c85888428f2b211410a88a08a0f3ad47c182d11ea90c260d98495098a149414d85070612106c4e1850f08f20dcc0f38cf109c50c2655c830908e6141c184837308be01e414d84950e2a01a42628525038e07cc26f8aa7091204ec2058339085e0e443d48099191a1e52184cab9098a06cc23c849506112bae70880268613079c184902c88b7116c57543099c660c244968c171c552ad622d8aeb1569305e5108aa520a20e644ae4507853606cc24a8715098a149422e84791c02378c4e18a0f0836008c13884510a0e305c07990472066099a6f1cab9098a06cc24a845d08f2079c6f14e6ba14625e2729c47f1741378e8688de3060a0e5c729902d1c672dcc4968a21154a38cc4cf86930996138a4cfc30d133d394e184892d1c5640b271dc3ab154938ae6d5851d0aaa38ac295868d20a216a485a89789c03131422e81b308f2)) (q (ReplayFast.packedGroup 6 0x306c2178a630326141a098c41b01920204262829b014e07ec0c281f710ca02c40e481231836102c55c842f03263d547908df905a2362c65c8066814f032414d8081098a149405381b302620c041fe868301920a6c2628194826313142928c33026106ce20d80b11836029c040840b157210bc0d987b0814f11dc064829b0102131429280a718660d12053c0a7098a0324040829b08e213ec20940a78192029c2628081053607e40df841b10ca3f84058877503920574091852508e22f742058ab904a6139410b41958a4a102c55c81948163032414d8081098a1494058830906e60ff64e18beb02861a2c06285b7072f025c1bed07900510dce04080c9053602c4184834503061314292840b157204cc0fb8683032904ce6798132868b04c426281f900da149423884fb21521602184c0b101920c062628f3c85a306bc3fa40b181920a6c0e48081098a048c20d80b10602102c55c8df305a2060c09986831aee2cac23b8a6885a313141688130860b117c27d43018162106c0408301014e102c55c8df31ee20df47b140a7a1c6029a180c0c90162106c14d8081098a048c2058ab908ee0b460e481f903f621945ee82539aee3b7460281ad1e0d02c620d8ab902ba106c0588345152a0c22099c1c703ed04c626281f908f2117c0e340b188362dcc064829b02ba09c411487ed06e6106c04084c50a4a04c4058801908ba11e4205842f15722acc1808cc50d1e0c1431d83970a160bf412981f705a202f409983ad05122a9473442d1883610bc559868f0c76133c43286970cb60c041fe8647021a0a0c283822908360a0c13380d301de1abc2c282d110aa3a540d78d428d5f1a146bd8f0f1ca63e02323c6471a4e0b442224647954a1094213830d14f5133e71d8f8a87fb3d346f5837d1ea5094e26f8391142102c6098852b01920574138822906e6106c2b88081098a1494267840b04a611cc28d83a50162045c086425384520a6c129824d051204cc08b80ff00a20ff2267c229053607e40fd8479099e2194108850900a61ecc40b413181920574138822906e6106c14d8081098a149451e8759187618541fe845d08f2102c2178301060a0e5c0988a49149a3e4c1be8df8860b15c4114851b060a093419d838d1cde0a1a1fec29b04521fb41fe84ce8c2b045c062810c899f0a6c11487ed03f211e40df88650a2a14242678027022e031444044cf8452032c02780ef11da0432184c3091d150dce1b980c90536020426284cf004a11dc20944cf86e6032414d8081099d0dce7f0815d0192131429284e506e513be5928a4089cb09c4114841b0ae20a6c00982f7049a0a240998ddd00ce087465c4373863e0dcc008800b030a11c410bc3a5042d133e262831f00220614209c1c703f1085e0648081098a0a6c0fd821d03f2057413882290fda106c2b885250a36137c52d821682631a3c31d83ab148a290c21284128193125429284c502ba032409885891cda191c4c842b1854a16c2098c1310a3a149426280c90b1223d427290ad1565075e0dd81d68263149426280c90b12133c158815d026221ec27745a38a3a3a722cfc8cd07ca0fc451b44ef87be168c15284a98d5e112a098c51d105e1852064c4cf01922644680897c819304740ae84cf07be0ac406486f90951032608e815d099e13bc254831b062e133c04080c9019a0432064c3df00d636dc0988021019104c61ef81312042022c0a4806701fd13be08e815d099e0ac40408e41095328f427784a8899f125429284c5099e16242cf88f509ca305a2cfc15d099e149426285890b3e39b4323c93512460a944b88989131a0dbc54845a38a3a168c45846158a3a22fc2d1c4bb1d3916262b482951385133e2678991023a23d482084e58aca158451844cf892a04740ae84cf126a1ea44bd44a99cda157c49182a5117a185c30a861d1f4213942c484a91ff9133e0ae811d103a21ec28e86470b460a9434288df084a133a40ec51d207e20723d4c923054a1ea430a8fa10b16259243dc51d105f130c74e481d91660e4c45c47ed80d601b47ea44fb898a13ea3b5c2c909c51da60a982888b9f173c7948deb039e3b5a2e7c5cf0396074c6f345cf9bb6073476645a38b4622b22e1c5d70052170c2e7469b810e0882345c5812186050a328c1bb04f113be28e8a950d361da2158c41d0d16057420d8495191a24b455c8e2309de0a943288a210b0a0ac2328ce6d1412311c3288a1c8d17106c08e42c9811a08820aec081098a149414c815d0836270c0a181470592423c2ee415d85320204262852502ba10742c0868b098a1074164470d86e20dd2164c5250532160428787050ed60b2423c468b8436416a164c2990286051c0f6868a85631c343b4415d85920204158815d0532131410d81f70306071a0aecab902b917ee08685b7829640820aec2b10532388c24a815d05c60a7c2fd415d9c4609a40ae85b718350576711815c8d2700845ff42b185320204262811d04361edc0fb82e50506043405e80f915720ac414f869318361254857854f0d1e18ec4fb84f9075a2562349c081053e0b24349847712f6291c21a8a5f0f6337e41c08f8a8f2b2b3c1b78ae68d271254349476b8c3e050c0a3806b03da02b4847804b00520bd4013476991d23a72386c1e5084a385474e46af8842349a308c37308ba0bd423c42c9898a) (q (ReplayFast.packedGroup 6 0x12e482a45c98b921e5a355c5250a4e1aaa45ec099029a1fa245cc5230e7d22ce18e8b5c915f15dc22848ad879e0f3467748ab8a764032440c07903f521ee2b28fb290ab149c14d8b40905f004456a4769829a1da211bc197046d170e2b9856f03e6170a40ec025003a005c008829515ad205e15c82e69023109468347ff8836046a3fdc57b0afe07da058c03b01611b1e1cd845506261bc41b786c68deb1bd41f88b228ff3012c1e047f58f860e647f847cb855a089413c479b873a3f623c7c7cb0f1e1e6a3f4c5790aee05023e5c12b0f351f1609581251b651efe53589ef055a26b22c2c53b032e1612304cf9b0542182235fc6b90d7d1ece3d98bf702562df23d9c129024a2e023d8c7b1025204946e647b19b7a04ac73247a98f5236823d0c7a11b29049e6d28e0b024e386a3d7ce07024e385a3d4ce19024e38223d0cdff024e383a3cdcdc9024a36e23c7c1291cc11e1e0be89828ef3241c0be888a8eeb00fc6fa4765805e01723b1c29902851d860b787c88ebf1dec1bf402b805601723aec00f0eb909ee112827a8ebb008c190475b804a008c4f34759883234923a8c7ff0ff610943fc47419d523a9a390c7e90f96065c408471b82de0682244c489206611e2380c2f51f7904862638120888b108c22245ad8b5a2cca377c57f07851b8615b82e68d6b19c435a44e584d20b9a234c4550cca19d427284688bbb0a5c2ee46af898e1c12267c3e5099e30ea33bc40d1ce116a680e81a48a9701b403481f10dc115261e7874289f310fc0ad419b88063ee20a2c4c71f9d02563978095028a066c3a083df16661a347d0858b084e083c0f2448794de00b45c5419b812a051402f876503361e6a23ec4bf1a21066e1ef851d1bc212fc250878e828b0254397805f0e7a066c2048758812b1c243a080bd012a024c21b872f00aa0514393842703361174790820b084e1ab464d87868513014c0288102828b1c9c3bc8095012610dc29a819b0e5e015439e872b07d20e7479081450e2e0a2406686c085131cac3978093002a048c08d8e8102161c6c8228f310e3d035606a828907be014c028855702050356397828901aa09061f4872681ab0a2406a850b0e5e11f41208d3088fb035414483df00a601440818e770f2e1cbc04a809300ae014c37784371c860f3c759424184821e5a196c6b9154d09061ef824108b90a26144832d03361cf2196c0d505120cb4397809308fa1e5c29f854305961abc3cd82a900be1d6420485571eb111f623e82890e5e108c3d0447d8e5e109c29f85430a821d4402f87590812109c3df805500a61dd4380432d8e5e1d840cd853f0ec6109c3ad428985121cbc39384230e550a2639780d50a52153c3468fa10e4e0cb42a4854705121d743b188150ebd0a262a385290a9e1a5c32d81310a1a1d0436086ad054a0a7c38d829505123034395432d865a38421cfc0a5073e0f6a196c72f0a52153c34b865b08fa04c4393868f0c76035428586c1065a07ac391432d8a9a0cb223ec0d50e3d0cb60298051194602f479d4241883a307a11dc4df05c907ae20e80cd16290356393872f01aa152c3d4842107d214a42a786950d1a19c430081eb0f5e151c38b85450e6e14a4120823b09ee0a7c2ce84cb090507ae29485450e6e151c38b842107a619dc1f4854f0d1a180434a867103d60a7c15a871b046f089411e41eb8b3a132c24340d58a961ea4397872707d214a402b80550f5e035478c8e111666100434687230c860e641ec40d58e5e1ea42a587af0a8e1c5c2a287370e4e0fa428e852900aa01442a7868d0c02190c0f583db01aa2d246ad858f0b2635746a9847d046e16a20f5c4f907a2090206ac5290f521cbc39383e90a96151439b85470e2e07ac390854f0d1a190c19683db01aa1ecc39187b10ac21ce23d9c7270f521cbc1f4854b0f5e02540498055080210c479047b187d21474347868d0c761f0c018805d0b66168411384590b511ebe2a387170a8a1cdc33bc1970dc5152e3d4872f0e4e0fa404a8093086e1d04213854b00aa015c78d80531cae1ab47b6823904d21c5a2a5c72f0e4e1d042138095012610dc3d483e90a9a01543d78f2100aa014c72680511ab61c9c708867706c609a478a854b08f62e823d7c5290f5e1cdc2a48717028a0e641e8872300a639642008e108f5f11fc0f241458d5a08e40a28b328f531cbc39e8727033614fc213874082b305643d2d08100b91de639787a5084e10943c447019c961c023bac05700aa109c1e983cd0f7e1c040cb8f188eb31d9421387788df310747f246ef8f8a109c3cb46af8e8e109c3a8465987de196233bc05700aa3c0c1e98f088c8f015402986298a2e14241314585844a0a8411e45078972198433b8ca709cb0d140bd81b703e5133e347863b0f8511b6314847888bb17243c383e10f5d0ff624881a286e712e423643458972431a184c5671a250c0625c86ee83db15a40f641d18a8609b40e84191869e00c402e410982120d247e380d9000e00040c842d18a3e2942129c32b1ed5085e025831e8367135404c4195885620aa0aec2bb013104ce14890048263055c22240c981c6098a058c09b20ed029e152891281030204064829b014e107472040a7892a032414d8081098a029c0fb81fb02d204cc09880c90102131414d80a703ee02c40ae85250b12102c55c81430506) (ReplayFast.packedGroup 6 0x33041b68cc68303148c292833f094e137c1a4818106920d3c19f85250a4e0dec18e8ce50ea6338a0c0cba3172e123c1068b8682230e241ba40e1887a2f3206dc04301a1013606d804d067e03840f38c530d5626b2070c33f14960d24524404d81b602cc29381c901c204440268c2d172a2cac091812b17122f0a026c1dd0e9a1494293804d064904462938c1d18a62e14595812302562ebc071c04b01a1038606d85250a4e079c629804701c20bd419240e181b6079c629804703c2310460e80b30aee14942938c5701c20174000802d175e0344097812317f6081c18e8c4f0bfe038c2f0811104121034630843518b9038e31b8a1906c6316a070c5250a4e16f431b8a1918b60d8c18e40db843600c406d80e103ce0d3c02e85bd01c60ddc62b40e383ce18dc83190e318b9038610d80db00620e045c2834f03ba1d3402e85bd0c6e418c5cf8fbd06ee2e6206dcc1d217a0e045c040c5974e2fd45bc40bb8a4a15e410e84c714222b440348fa281671494291821b17ca031405980ab015a02ec13880f9046a036c62d8bd317f61a447e385b90a4a149c1a986c31489036e29285270d86031410d8523017609c411a80b3015a02ac07080db181e2f9c3488fc70b720d4c3b240db8436148c05d8271046a02cc07c80ab018a028c2bb80e106a21d942d985bd20ba18dc22888e701b628645e740e18436148c05d8271046a02cc07c80ad0156031460a8a9117da1a743b240bb816602ac062852517ca312405d80150036284402c8023001e148c293810303020c8c1858cc0817702cc0558be1015a301c2928be51892031401080bb02a633340718cc1032203842d9816320ba31bc34882350341038e29285270d85038606280b3015614945f28c4917c200bc05181910b6641742d08b9105de330c7eb8cc6817713f42828261197a06841058c6e816702cc282850301c202ec291814d14fe15dc293844d0816008405985050a06038405d814b09fa086c29180c500b203f413882670936068a059ca7f018a14945f28021033a038c07980b30342309c3f48c0718922eec6378125035a1f1a0cec0a30a4a2f940628a7f002a006c5088023001e149c0ce8baf17a600b42dd833f06ba017462a85b320ba2e4462e8387064a315c1bb8c528b77149429185270646314c185c34f061606420cec5050a0602ec10d80a30a4a031453f801500362844011800f0042149c0c0832303390c2e2de8637066a102a0cec5250a46137c253830b033a16cc3b285bb03220d2463b848f19c506762918525094e11ec82e819d0bde0e142478c7d06ee31da2f7c50109fa203411a80d6833b17c482e8bd5033a0834102823519be3324652430b88f62fcc47b848f041a2f5a0c0c0c5005e028c011800f0042149429381c9067e0d7402e85b30b6a417419284df0936068c0c08bf317d22f5c23f88f68303060463c8c7717220ddc642838718f906062f7802f035a058c0c08a9519c60c2c2d24a95972208346748cff06ee0e1c67b4a7f94fe03142928be50146086c62d802f150e08d40718bed01ae3f1c2dc805d15230314011800f0a4a149c19f8323069e339a543c5231b7d29fe1ef8a6b8aee298e22888f4818b003c010821d018a019c26f849b06d2068c5314a69984e332c22188e712b9298e2bb85ff14b323d467e820d190123d647a88e78a46149c47383e107d2255a473c52314b2239a456cbe919da22b44764a5f871a01fa52dc3e514fd031600785250046148c29380c5067e0c8c25384df16ba2dc41a08b61091e04de1068b46818b08740628136917b148c1388b54818b0314011800f0a4a149c1928ba516ba0e0459741378a4a086c10e800f0046005400d8527026e0c945ae837707022d945978387117a2e9209bcb35167e15dc2268b6d20c61104319863520c217ac051800f02b6049409b8c0716aa02cc0338be102022e441af8cc2826f148c138823501c629bc59b88e701f604dc5f68a5987ca25ea52acb7506f62f1a529c37b025630c2528c865206607e23a6c02500261d32526c31d17291aae02386aa94971494293831c94932e546718fd706f63392522c7650322314a521c007065d2906146814b050d28560a6904c94170aa467549c5938a282c1508a4a939b28544e682a114a528f604f8a338082019a518c4bb15e523e620d85fe8eab14bc47c41e987320f941d6406b837601bc034806d00d601cc6f28db506de042c3aa412783d2049a1fdc3fb08a12826034806d16dd1afe35f8d7888230dbc25d8c5908210b7e16f8dfc8253370c72d81291c191ea60948dc4839f347c3d441cb9412073c68481cb1a19073e0e681cf1a8d2896047809105891f3e036806b057e1f3a511c2ad0b61288600f800d0641283e04784368517062c036806b05220a2a504cd0b1a8a074c6af49f7804a008c11949ef83f2279e04e8ba4826f23b409b8bec93870c4c4ab49ad869231524d0c5050af215d403680690fda07dc048492d869233b247bcbe917422f9a47ac5230a4e23d44a5419d82c606b40ce48f59b9e257244bc83b12ea05f444b48ed91da0f7c2bb85231b9e11444ae48ed8a4e252a339c5af0ce523a6292803f031a05a40c485790aea1c5434181f691cf149c4a748e392261f6c46fc10b127923561ac8b5c919b114c72f481b8a4a148c293881f1036203c36388028f2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a4815101e236746c7828f1b4e369413a83cb1099037606e8d8d081a171206ec0df01ba171206fc1a7091a1c6c6cb82091b51037606e847b091a123c6d48da101162f646cf823505da0d0410783311b3a188c0a581531f8e337406f8da681bb022c0d181a70022009411a806706d22f643b08da51b3e368406e8fc90a9117162e281a71b36092445a45c5891a36a410782090b8a36723d9c2350e361eca45ec71b040e365a45acd031b3a1cc46c981b11b32137c40dc20f1b511cc668181670e6240cc6d0847b1742335c6cf404d809a367a3e3c7c71b192036246816f1b2e059c6c98025003a005c52f8da107a6369c5b3807f01411f1e0b78d9702ce364c012801d002e08246d487c716ce369c1e98da10922297a3e3c2091b5207f46cc848d00fd1efe0a780e68b8b17146cb47bd85da18cc310833108f621943d9c2091b2d1e3e0ff833589be366203fc2051b2a0cd46d0807f03450cd604f8d03011a022c1a4810907a61d946d385bd0c6e081c1048d9d1b52165419a843680ff0094046807e8ec30d842478cd3066d1d3603787358c62368a35dc051013e026202cc059020a093c1258d950416367234ec0f31b3518c631885ef8bde3662318cbdd19c1184e26f8da88be318bc83145ef83fa07fc1018d971b2a1d846d44329865202341b080251f9917861278d9a8ba342fc03345c58e3616fe1248d9a8b7703ec6cd44fb90ca365a206c0ef1b350c961ac8734861706cc27141e186820d246bf419f8f1e1aea0cec7bf145a0a844ef418193b6299c1508a2a82e705cc4d582ad13d905ce15482a5133505863df82a9054a2672062cc5307022e1205dc293148102ce1c0804d86ee368a01dc02502e613ec1924037809a00dc59f8037007603ec5358c348077309c01bc04d0166149c10e821b006e08d445e803b007a019c06880f7067e048c54384430d462f042f6403b8436148c01b823504e22eec0e4803b171e013445e8bf50b8a17ac09580330a4609c42938b5b0d4610ec543840b06ca060201dc21b006e08d402688bd0aee087438a803b0bfe23d43098a86806f013410d81c9018a0c2c01b88bd166e02ec07e8b35049216fc5ac8b2f03c2081c5a640bb89fa1414185821b009a00dc45e819f01f2098459b80c500aa02cc10e8161018a013401b84c70af22944597819f00aa126c206815301760e1c1bd8b6482c3149c03481e101b604bc5a6812316761a4483082090bd22dc40ad8b6708822db201bc19f01ee03140ce819f01f60c2c2bc84c70b761c6c0d08be118922eec0fc8161014a29bc01b87150ba20d7c1b285a519860bb466045bb818a06740cf80fb06160f7c02a80b30aee13f42828579043a131c130829f0c2600ec0fc81471ace0da4206842102a602ec1c38dc1057e29543d9881b0d5a1f9a206c5770a46149c1fec44d0815067601f819c8617067c02680f105dd067e2bb845114d201342bb819f14c62da20cfc0f50a46086c06282710492093c0e48a6b033e336c0f08207194105961c68164833b149445a416587fa1244012807e818b01340e480c5168e05946408c6f01ea03bc5d88bd711da16fc1e78b8718f20d8438a416581f631ba062c04d018a05940ce82ef81e62d520cec04d14d62da20b2c0c501e222bc0778a68818b07240b282ef018a067407d8be10b7e03dc07d8bba833b03ec5c740c585de06740b280b304360724185840d018a2e5c5f485bf1789031617586330c62418483980c501bb0f3c06e440d8a4e03d401e80d102462e3c5f08cc308863f2c5ad430b89fa1414543819f01ea098a177c19d02ca013427e85050436072445e8b3716c22cbc13185bf166a03e45b483cf01ba176431b82eb88860d1c1ca419d82ca01342bb85230a4e07240ce82eb166e2cbc2df8b3501f22da4228838111aa2ae2175c165033a03d407d81c914d6067e5ce8bed0b7e2f2a0cec04d09fa141410e821b0392098c45e8b8f17c216fc5dd803d00ce0d6c0c0c381198105960f084df033d0136291821b030207840ce8271009a092426f8165033f08141068ca482cb31941048c88809b10340ce82ef01e601341038be2809b10340ce82ef01f20c2c026840d02ca141427e821b0a46067413882ef01e6099c02a8235030201a401780b30a4a029453785d11f8e16942dc82eb00ba0cfc253819f091e009c02381910692338a206c50509fa086c291819d04e20bbc079826701f208d40c081e1009a00bc2928bdb176a29bc7e385b900ba0cfc253848f0692325a177c21b0a46067413882350302078402c80b30a4e0bbc20680ff01b6048c09785e118022f6c65085bb184117862f08207185117860c080590a46086c0ce81e104e20bbc20680ff0a4e02cc06d812f024608d41038be31816336c2ddc4430f7910360758bb50617081c5df42ef8436148c0ce82710302078402c8577017a03fc1278a6319420814640419d8302078464784df041233420c0c04d005e086c0c0805d0b6641740ce8b8f0a4609c4177823516ea0c2c0798a6f16f10c2e2bb8a6317390bbe2918271046a15dc07c80eb173a2de4228840c833b0e041bd819d043606040e48b2b02460134017805d070216cc82e80b30aee148c2938271046a0bbc18580d101f203ac025845119ce2f9c206c8e701b90c2e1bd838117860db45e342ef8256294c1b68c2c833b) (ReplayFast.packedGroup 6 0x26341d38039084625ba3d2ccf90aa91e3e1ff87d08ec3131c42a474d884e1bf22e5c53d0656114c0cb848483330ffc4bc8199130212843c845c78e9a258a0ccc9630b8e263483384bf0331171e24c89870b8e09bc2528133128a36ac39d45c78932261c49084a50e7625121edc42714450e7e2688c42854f0a7c2ee419987fe17dc4bc416384de1eda060c4c70436178409a403992aa258c1cc852f07fe25e41f789330a9e1964347868d02ae18ec300864303d21f0c1ed83d9073e00e417680c10b8e414c82e85a102c629bc0cc8227054d0b8629783ef0a9e1964347868d0c76190c0f487c3073e00e406085cb05c11d361ff897907d20f9c4c684a512891d2e22986d88e730a6484c46fd82ae1afa35cc535054a42dc35c8ffc8dcf0744073469d88a622aa267c5250dcd0ffe34e844f07be1a7426786fd130e1ce44a2840707fe26344b189551c623f8a267c74b099e26323a5cdab0e72251424f84991302261c39dc51f08a612fc7e086d88e73101434e844908322554252898d093612844c38fb713011cc62938c94899f133c4aa84190d3a3092267c4cf061a0c4c4a284a11301133e4c784cf12c51a8649090408d3b1cc44c6869d0d423a5c4aa46a18d3a0f7c12b469d8e9a1cc44c6869d0d1a3e84210873b0d4210b439c473b8e9a1cc44c6869d0d1a3e84210842b0e73263c10790128d431d34398898d0d421d2c34e86990c36138c10887390e763fac499820f05a51d36398898d0d421d2c34e86990c36138c21087390e7607944c7842d08563fac5088933113a2104858829f0c0e1c744c3890b04e2069c0cb8f0a8e971cc44c6842109961d3422883df0e961d3422883df0e62263421084d112de258c4c3839d0d3a1a34321900f080a25123a6c731131a108420c895512de258c1f2869d0d1e18ec32787c306ee31423a5c1e5131d1cd686d8d108e6312944a28731093e2602398c9630932261c19584530a721b6432f864b090a21040cb81d112151b3e2bd84508d43258c833857b096e1a844c6852f0bfe25141f58d108d4315ec368469d9666258a290c4b9098222fa257c51f0a4229d220bc36f082e12ba33fc453205d19ce2908c3e8c6314c483a461387d22cca307c2a50b1517be7f5804c8bc306240c684c72189177e1b2831c859b09a4166418f82a616540c744d78a8a10ac26b85968b8b1b1472a45bf85fe3f322ddc941062624e2258c85309620c3442b44fb83a6073476344b18626214a248c1d3039a3ada233c2a1055a28fa1a8c3510f4a13e2206c68709e2119a11bc2370ce622aa13cc4b10c1e09e21e6c0ad02350e2617f833886bf265c4d3433583262c5a198c331066a34ec0d68e8c866b06c40d58d3686633a1c69a81af1d050ca626386ce864b25ac41c8895185e25b213ec2b51d9509d62788faa84c314bc4ad425788321142128cdad050d093e14882e2848f15fc171423f8a161464130420783c20d3c6c3416f85320a4408c406f847e0f3433f405b87ca3dea02cc153086d013614c82e4800b09c42ac80fe800300046ca81ff041a05ba000c04d1a0600146ce8001117900162df80051b1a013468181a1034e123c6d087c70211001634e804d1a06001402d805901cd018619f8752809f0d24030404d8bde1d340278da9009a366a027c05b040e1cd2026c74d009a2f746cf8d9106c201bc3188da7009e368a026cbdd1b3e10346c680fb1b4a091c1e783cd1b4201346d342479b4a0d346c8844314fa113c3188da3070e09d2103c3890d75058e1a089e08003366c11a824f049209441238d8d00023672089c2f3064903762ca87f080ff071c3a481c0800b001401081a1000a01fc6d4820f01b901fe00280210f9100263a4880b051d001600a801b0042016c6ca81ff040a36646cb800514220702002cd95040a365c01081c7041a36a41c48da3071a3684178838f1b4e00541028d9703fe36641058d9d0146008c007801b04e64044141827d1b1e044c2ef83771b3e286c6c98163001200bc5ee8d028003000400285b320a6417406b8007041e36a40b28da11332081c23d84fa800b2ddc5ba81911b3e0bdc02e833f06923684247833880030014000802f01ae364c2ec90330c4a11ec4cc8da10922206a037cda1067e01bc23f8d950f7a418a037cda105da0cfc19886210c66418a027c06f00b60e1c35d806f070e137c6d48da11b3e016c5bb8b751a062e8423d847f1b2a40cc4608d93009e21940d381a31b2e008403f8f7304ae3632026cb4505f60bcc026427580b6080c35d8d9882eb0d7c3a941718b7a18dc831405b80b636540b8878f1b5105c602d820d1b2905be3098d9882930d045b140df82ea071a02dc05b029e367445e85e100b503762df8d9c80b7016c2dd80de80b7363468180dd029236a43e481671b2600bc02d85b320ba05bc6ce8201066905be0a5880d19ba03620a4cd03029200bc3988d92829303743d986a11b1e083c0a58d9c81bf037c5bb8b750202091c128814905fe1d820a4c1011b4a36346c880dd1b420f3c0a480df048e092406e814d02e205bc3a54171829a363c6ce82751b2d037e06e81a10e3605c41948d971b42037c6c68d9b01f636941e785c502a605346ce8d8f04eb0a3c13a884c8b8b037438d81a102e20ca46d080df1b1a366c07d8da5079e36440a4cda7087e113c43840df9b2e)) (q (ReplayFast.packedGroup 6 0x2c7f5409980160262013c00b004d0b860058f9c859f43242cc428989762a5a092c05b093207441448941063a12fc1678421024a0e641cd8a7a824b0c4c09283b10c7e19946948942824b069c47e8943127a20cc0cb8d291d22197c09290e0859f101c227428980b61b4c3ed42418cda22aa02dc947128212bc83384bf0d0e18f402d893a840f1c2c04141e9951e37a454041d780b628da0e2c3130dda13ac27686e90de105be4068c3882b30ae439c4119898212e446340d59a66075c33440c38016065476240bf86de0c0204ac3e513e9024e14b82e8811314b483a405f94ee0c4c54c4057a05e3aec7bd405587d227d2029c2832099002e02f800b04de002c38f80d50f5a156a028c3990ce5002e00586e2803312fc3c4401788423262005c00b1c2100563478f6f0071002e3a2801500be09a4005872f059e005c39e87230e2e1cac1f78f9f0d1e1a5c31d865b10a61c9c3268423088a0494170401780ae01442008709077e0daa00ac7450e7a0054144840100be02543a787470a9e1a3c31d805300a203f405e81e90e450056120872e8017014c028800b075a002c3a28019002e100424d84a10e12118c02f80d504d2100404a85270c3e015c0288015002e0154119851b076e0daa02ac29111ba1c12005c7450e5e030c005864700be035404a86f300aa09a422e833f01121c9c39e87230aaa1a3432186010d2a19c4347863b0a5e0e642d68ca307b21c5c01882ed032202fc2d98ba10b42065c22c8227047a083c455408980be0b3c36d86c90d9a1554103868f0c76328c016815880ab017c02a80510842166c16e84410661002e37987450b92030c02f861f0c8e03e406a8095001615d42be811905ba2e342cc400b8c3e015402881c50e66002c2c08b4316a201f60d58b468017017c049808900a200540058017052e05bc148807c838b017c30f805500a22f4416e8b5904162d1a08cc57d00be0b9439982b5023101f603e81c50f72072c35e41198126005408c808900a2002c65a86c08c8f030c0298051002a002c68245c98186191a22ec45d0b91191e0298051002a002c3b940c38e8a025437987370cb203e4323805f0532030c0a346f38016005c37981868e6f017c14c861f00aa014400580170e6e16045f88c4916aa06b4637473780be0a6479a473380aa014439987371a3206ac68d4737835a06c471346f380be0a5c30f800b002e2fc4379473380aa014470e8d17035e387a38fc40705111c0e12d90768c8f017c00b81210fe617720f4cfc503d1184e264885480bf184c39b805f0c8e09b439e88b70e66384420084050e5e14b437687228c271b8c39387370f3e1cbc00b800b00be191c45b818d04da0154028873d0e66184c1f4868f0d32198430d8c2f0e061c7c46b88ca8e3f131c38f8647012a1df439780d5002e002c45b818d05a60b5c14f81570b321b0472284df0f85235e02a8051036206ac6ac479f8e8a384239bc79f0e6d1d161fd8744916f128470847c3853607ca3d3c039097641d23cfc49b1c21191e3238e108f13158c343477381a203fa3a2c4050cb11bb625f88b68cb3128446b4647941a017a2d6c3e50b5a1f0a230c4bf1199017e02f87231c22014c02883ad8802040a02fc05f0e7a0eb43978e11080a0a221d6c72707320fbc599868f0c761e9c1d642078e8e19620f4c1e90f11017e02a805300be081c32384610f3e2ada02fc71f012612943cf82cb0e8a126402f82a91de5017e02f80550ee632ac3764745894a1d124c6c5410ab51e7e3cf8fb88f870f943e14987836235621fdc41907f51d1e29785310e8d260676885591dad25e620e83c886030c044b7cc9106e50b7e01e8066825304a416f49639ec60e046f94129825204ac0928db092ab021c03349458af20ba20ebc5fd03ad24ce01f903302ce2eca485c823101e10a4402487185260a1a362c0c70789171636285c5070236ba313c3e507de21c2242c03f031911ae5c480e308f10d5618884530c7e1994313867108d60d540d68484825b09b42a1812c91ef01140c6478d8f1a1672147c32b039d0946128828e91df01b47dd48e79fe62c3246ac2b511830a4414348a1908a05f445048bf856a013245ec9d911de12f458d48b58b7e124a0c0c1811cc616123cbc51f0f2d22765058a028263166c32d84210261214e1f78fc4909b09c408041f180d207c2420c02300260342289cfe101c50606150827a82e705cc0c040df8a1a1414289851901bd206e05a87be8b170ab42c5430388460e74181879a819f064c58240c7818e033c013480d897e31ea1a8c03106a1075e25e81d68b8715a42e1424388ca090a1ffc50107fd202e0f190028ba3027c2e84121843604823f1c405115d1d0e1e587428dc309a437044ef8a9a13ba09ac4c702691f4625f8b388f93131481844ef8a5613ba09ac29702691f1e25c8cba8f7b0a447f347b394f62a342138a848f4b06240c681690ff51e4602490068b8f011c17a832085b70b6c2c042078a162eaa0f0c207068e0782103c207069a0d4c6be4207840e3e121ffc5090a2e143c1c4403987fe25e43c7898d0072258c1f4852f0a9e1a5c32d844512dd11f618987a4833317840fd40398f1e26344b1852f007226042e3906708f900e61ff8979033224cc01c895502ae1f8c20e80cd0f22100463a403992c606641ff89790f1e) (ReplayFast.packedGroup 6 0x42823e5c36f10fd1e0e0be80d48c73192c31c46fb8df61e0a3e2cd3d1a851ea601c87a909761474865868f20b215423d4c7a9007110362a8868f2136198420646318aca18c23e1c71503f50f961f2816e8f73115c26688aa8dcb131c372457d94120eb4440809888db15fc2be846c8f671ecc1f883eb12951ece49d83e512711eb638a8bdd03f51df63be894b07d2253a1c1c36f07051ea625d8531210502fe18980be8f430cfc253479f906205f444646c18ace1d82304c269102d0af615e86088c9b15a436040178a9a005a13ac2b50c9907161f781c482cf13a413a403b82ce00ea029c14b00a51e4613f80de84ab095440d478f8ac23062206c51f081908de29d82368ad714743f244178976105a13ac56b04e900ee008803a8f1312e4472445da076117230fc50b0c3d1cc626387308ee7040c3b987be8efb0fbc8004773820a02ac0814755809204320a7c151029e166a3a8c5310a5a275a379c6f307de3efa374c4bb1611067614b84c70dd204820b0c1610339137604582bb065201340a684dd0b391d3e3d087c50f5239723a3c5650ac2213a39ec52d0e79148629088bb14c91d1646888cf097a2af2364c2250d911cf6297853113911cde10d88be8e671ba40f9472f82ba1362395c309010112be0a684ae8e4f0dbc0dd80731bc913ce27983aa8e4715942b088b08e3f14bc29689608e2f297c5ab85968e1702745bf425f8a8e09a412f4709808a01240a346f982a2099a321c41b1fc9189e68890e51a290b663138642856f0b642c040e584d20adc072825c8de72aec1f48aac8de312ec01c46ed8986223a374ca1703ed1b8e2118b108c8f151c16186468db70a9479246bf90ca40cc0f946bd8af617fa04ac565012908fe11f876c8d5b03f408083c7080228ca060c29701811a36293851b0ae20f0a321c85f07d2218a300c1f311ee07da2cfc0372095162e007807b0bf512a63fc83c28867410c30e43af8dbe0e3c62140c9845a032213dc2b9213108162af902483af157c2b08b1c812b1584514406f802e251a02acd210b61005e00b88fd075e01bc04a81d704f601544a082051279015602a89f884f723f41d7806f12260ab425442058a3a419c25f843283af005c3ed409580b630ec347860b012a075c15688df04f5075e4fd8aed13fd02563f58cb1084231ac3a8406f875e23f41028913012a089415685310a3a162c0eb86030d6201bc538458b87ca24ea2b6c4bf0ad908161d788fd122630ec347860b0f96089434686010a620ab4102823c875f0ebc47e44a98b160f7c20c84a88b171ab42108c6a875f016c54d853120ce0eba0ebc4bf1df5025652d8a74802f025414c80170b3e075c1ef80cd0c85075e0eb8c3b0d1a3e8435e858b12251af64dc89b718761a347d0868f20ce26d440882d10996291c451459f802e2ae400b859f03ae244c61d868d1f42162e49f858b127511a625c84688b3f005c04a805b20ce27044dc89bf18761a3c2cf829f05a21774451459f80b61af44e040178bde23f40eb8913055a167c35f83df002d1afe298816f1271167e53a8a5b19621084375409580b604640eb809500b6349c3d98425085229f204ac5ef0129075e02d8948812b1b6c02d81190d7e02540eb859f14722b4c51b459f8b3e29cc5698a708b3f1b8c1f7893e83af025402d81190db61afc4a086e9146a167c298854f0d1e18ec0eb46e988361b8c1ef84a88dc73e7c34786990c16186c3e581fd216d025636d89fb13e612fc04a853120ce344235fc05b153629e425f86bf15051b6e02d8119138226e435e85ef097e26c44d986bfa0ce1d5235ec9b715a626ca233c4250d7d10ce085869f20fa10ca00bc0171a4d046608c89a30232119c4f24119913a0a8450589c080b7016c35e901b02311b3615a8fa5059e05342ee87bc8c1308a40a8814d0012099a16bcea504cd060628f8e5e8233016c0c085670c121b343608941023224fc3ed89250a3e419c0ab856d0c360b5c4198215111d1b3635e805b0806095a304c6bd00b606042b384c70ec20a4c39882891282249428f8293098e419c3ed893f05f21a2414f8ff90996137c234878e83031af402d812d124a060430481190d9a23f428f82a11066223c10a887a8d9b147c83389e51326212445484c102fa08542b68fb30bf20a7c7cb860713f918260c0805b0d7a28ec4fd88c510ae1b3410a860903762a5a0c0c05b0d7a159c3b0812d093223f43ed8913127a042c4928943030220ca366c12d13711b260dd8e3c8d8b149c37c46bd8d7a251a360c76102391af635e8289897e0a2235ed06703d224ea2fbc5f712750d160dd83448ce7197c33583448ccb10740a3465b8142057232cc65906f60ddc6f646599ec20e046f8464d857228940ae4647885a166a321c41d07860f241d08321008e051a31fc30712f118f63ad832084c708ac131461f8a2a146445a45ef883a3492167c2b5059e3e922ddc5990a1a2352257cd65023608c43e9405b80b624e20f4c52f20e9049604e808280b7049402d8941095e419c25f86870cba18f42dd849903d116ee2dd8d288b930e64404400b801623ba2d6c00b0d8916860058790818f002c063458d801617ba185c00b061511760058ad682bb002c0ae41b3801606ca115c00b04551116005858c87b3002c80843b180162b421d6c00b14210cc60058b668603))) (q (q (ReplayFast.packedGroup 6 0x17040e385d7204617540d5837f04ee1f04404840f13690cf6009837d004a06942e989430ad2143c2b3819710b2217426682ad173617d419e450f932621240cb89fc86fb159c2b48067011a40dc1be410b8ae615c42b4849f15161cac3fe810b0a1d005e2b985710ad2004c2a680170e56238c287c50f0ace1d7c4ef8067092a2c4a1d8c15307610cb6196860e84f30ab413c4925845221c2427c51f1281208e4278353068e3532053c0a712491fbe3f7880510461ae43fb49df894213144ef847917ba138a4efc68309c5277654e8aa3099a2a7a3cfc79f125d276e06689db0d8236ac25f863e93b7119482180390ac218fe206863f2081276608e903c930f261c41949cf95fe273c0cb887e93af20bc66b42c581160b124e6c48b19e9272624f805a938b0a0466c49bfa0ba414c1e98a43172105b686e816c85ff0bfc38b49b781160b1486c49b383c2155c1c442e185c20f124d8cdf71dce074c7a849ad98560d240e749ab8a86156a4d3cb5319ea165a4d2c3391ed508b61168fec8ed70cec67a876a89db115c27649a38f5e0d040e748558f5e049c1a181ce88bf21541a4834f1f0d060e264845f030611e24cec30d1b75205621388148823108c2084439a0960b2421c403b898a122401d81a29337115c208499988ae1e3a40ac535102a1ad471f49978a5e257a131c03f01e2098a4cac1a321ba1db24c7c51f2111261e0be888e91cb0a5c47245b1884e14d465785b084bb20e40be8894847f150c291823f04b925f61d784310dbd245e18887f488c3147c23048df87320f8c55047f587da14cc19584270fe9231e4bd8dcf12ad20fe771834910191d1e2a387468217042c500481d8f2e00e23e0c51f19391d460df881c8e8f0afc68e41f180da07c238fc0410645045e08b8fd48d5b333c356469f9f9a0e2c37545a78b4213ae0128e6689d313043e041618f52058437881e909d105860b08913209d13a637885a302c2244c28e8ae115ba158434f90750cd613ac27444ed8852261a0edc07303b5058627684bf0f52058415f80390ac241d4303871e89db12fc2d185a689d313b42a3851d04c20dbc7ee8fb082c300e449084bf0a3a41d4276852f122e256c0b08a30881b147420684eb09d2397a31dc5630e7518c62b283348a6325f40e2895887b7159c36240c3898e030a13dc53507b5067610d819c84bf0ae412f40ad828e02b42db416782ce18ec13d839f8572177213dc63b02ce244c1cf84bf04f641944909074873f09ec48e89070aca14c43d3427b856a17720b3c63b122618c43d4839f208609ec0b38747011220fa0b3d043073e24840b380891135059e0be81668c6318ec4898631073e410c46388de84f70a4413d4631922618ec3a889131132241c48e84c30c611d4615a860720861d4446f4987873a104231fc3df0c7d18ee31d8913130a12fc2d3cdab1c7241d22a9c2970436169a0b3c1670a3a3f04699803885a3154c347855f05a11b2e365906292df008408d47f18fe2113a4a5c3f1061a13ca489c4951225002e7e9800a927b436c82049398ac615845668aee8f2714bc296879284570c6c18b83b30a8e159c292822b08e2146a31dc6f10b4513ce28e84f30d1e153c2748cd489e718ec27949138de2419c38f9074916b1dbc45a8d4c89cb310c15c84df09c923de815836d072123be14c85a691d7433445148bb81ee22ea472c2b905c5237e833907482c3256c08587dc82330d7c08c832b02c123762bf81fa91b7419c82044f389e6187216bc2d70e910206250808091af0c343fa454b80d21ed42e7854a8143137c05041798a3605e417048d187020ddc6ec48b58ede355c0d58d6e814302840d946738ce634ca452c4c70b26165406140bb8176046a2bec4c70af9161630e86030b091fae0d5823c8f8305f419a441782160e7420b424188aa141c12044618626118229ec53d139614e44ee453d8a7614f457142d985b2221443b83e110d51b2625e86c88f63039c07f465b8cb60b923d1c197021639ca3abc8a50fd5017e45a805e8dbb147c46d406b8f821b743ab871300d61e8a3d7c7b10f5e0002027d04d029605342cd402f805e013a463c52f0a5a2b6a241c45309051bf640a84cd0a0e1ac21e6c4250df905de46381770799233628f88cc879b380c46883cc918f3f5446383cc904f209c1a78d3891a3070446348cf953e0dbc54548cb8afe0f1a463c28702963f52462c3e3100523066e38b5e917f2b0c56084cd158922ee058814686bf27341af82ad132e27a245bc9ef03e522d6187830d157d22c64e289a5054a0aa44ca43358a3e3cca0c9c5630aca2872067c193066a033c2118ae89157131423c48a988ee129a431c86318551f2e3e58886914b0d3c1a48f4a816702cc6708e34905741e4871882a9147131422f847890c704a40d6874e8fb71f6c431485790ae354244ec8a5069e0d0469648819e320d04789487b80260ce2431cf6b069235da42bc3491e0521566c083411b11214e16e81c111811ed642987b51a9e06bc76b48539dfa261c75e484f9a9e0d24773481b80960c8a40bc31d03c11fe61a48eda8fe71fcc3fc47738ee60b8a0eec1dd1fb520461c988ea901b35341a08d4a901325bc69947f99aaa0d046ab47f3869e0d2478847eb9ada0d046b745f38bb60d042f946fb8df62ea23edc353068e35d23e9cb5319ea) (ReplayFast.packedGroup 6 0xae0038e291d1e01840158dde80c33a3c0708f0120f20e141c38f031e1201841a0844102b6048c0fa806280c3038478080610bd241fc0c88d51021e05d4781410f81c23c042f4907f032235443108f0901560522085c34117220f4c2ec862516c503860038e2901c2042c6ef40e180c20d8c023802f174a2eb417a8c73063e184c2e3406180c2438c78440619e0e10f40708e8f02b617b431b806120c503860878ddf01c2048c0fa410f800e38a4085c02b1d1d04260038e29005704ac01540e19e0e001c7148d51005a0382081c419063901861a380611e0500ae1ab850f021201840158f071d1e110c0818d5106b61d4a084c02b1e0e3c0c747844305d62fe431a402b86ae00ac06ec02f06ca28ca015cd5107023c0406e802b0b7a0dec31b8f0502121c047844109a0c63a3a06ec85700c2143a06cce47014a2e42055c3cb07a614ec783404386f60c7c0238dde8063324c420400781563c0c0188f07008600bc1a380d90c6618bc83f8b7f1bbe00ac6a880e91c8e0f3c00340d981563c0c0188f0705d63a3a055c0ab1bbe0dec1d340ab805e010c5bf4031806202ac78083bd01563c04021802f17fa085c06e8dde8063101401840ab8226010e6398c6f006202ac6ef802f00861c0a055c031024610ec1c08f010156354474780d902072d3c01540d9883611443758d3f10ad02ae747803107023c0407b8f07024610ec22780ab1e060d1c208815b079e001c2f240ab86b62d2a054c77d118d00c60548f0100623c1c085833f1d1e02ac1ad80e91e06391c1e780070c5e0baa003d05320ba0cbc00380d88157042478480a91e0202ac09d82fb1bbd02ae6a88e8f02123c240548f0100623c1c085833f02460bec6ef86a30bd616e43b28eb9020602ac0848f0901523c040f5802f18de31cc09c82650cf611dc405818902da2dac300410980623c1c085810902463a3c19f86cb09f10426747803101523c0408581091c8e0cfc081835b1e0626fc2f8410980623c1c21e810b067e03a4031cd5120c618cc31a907f0bd600ac031876502be377c1098eb920de3bda054c0311e0e043c7848e8f0152391c0748d5102120d42054c12f1ce202a40848a1e825f044c09785c0821f3a3c18380310216043c72380e91fa20daa087c10f022504ee0178b7e821f00c4783844303d6048c35185e90bce1884830905f0a920e047818ddf071604bc73880a9085e1a440878fb90862054c77f877f05421e2a018c10b00620d7478141098246044a018c10b06c600c2076c02f0406080478583311dfd00c60768e4701ee35440178c6d18e23c04018819105da2e842d985b520ba0e046ef81091ce204bc5bf410982120f441eb80a90d221694113845905461a04301820f0479044e01785a68217042c017811316fe1704780410b8216044c78085c1005e31cc09c812f02760ca4563410b821607ac205410b9e0e07ac55c81131e0200bc7dc810b05be0ddc78283871b8e10da085cf090a9a3c1c0898f01005e3a3c21f810b09323c0c19c833b0ab6004c04b854300ce2d7a089c02f00960c5478183f51e0e170c78483cb0225170e1fa81eb1e0e2ae418a8f03068e24ec2e189ab11810fd60f5840b093e0c72089c93b0696044a18ac1eb00962ca20f5c5d5062a040c0f5802f05bd0c562ea8f07062a0d4c0748d50862b175478381eb062a3c0c7e88f09087a03343a98f051e122a147528676862b1754783834703d63a3c221893e83d7175478381eb1e020fd4781836b0b860c521fac377074f3f5c78243158baa07ac780833f1e0e0e9c18a8f0306c235442f98190862b07ac780833f0baa3c1c1d3814907ea188a0f5c33f0baa3c1c1d3802f076e0c541b383591aa23c0c2fa8ddf03d62dfa2fac5f507963c241bd8fbd1e0917d601585f38b720fd632483f508863a3a2eac3bd1e0200bc06685a796fe1702089c0671aa104467a085a681bb0dec17a8f04805f04446ef809d1dee044c0888ddf013a3bdc017820101ba3bfa2e1c3cf082303a4723435787023c0217dc37b0e023c12089c2031e1500be0178f0908823a3a017c02f1bbe0446287808d07021c94780402f82223c0c04e8ef7005e07f4777402f813a026c08990ab1aa21dc40178eb8822716f431b85c28223044c78282fb06ae377c04e811086af044c78282fb06ae354404f81119dee080c0888f0a86af0d5c5e483570055044e1ab85c30c6641fc0898ef7013a027c2088dde8227080c78581130c09170e1ab83948a1f0dec7824357811a0cfc1ab8f07069a0d1c7808b311e050d5e287808d0b860d5c78045c3869e354404d85c18702377a2aec3771e09143e42b8f0306823c0404d850f1bbd14ee0788e468a1f02341bd87251e0910460158d50881f14fc8508b830b310fe6814869307490dfe305865086fb0f6406f4343812e10ac3c640c188360a6409a870901810cf62af8b02858f205c02d42778a7614cc4f1410b8796042a0d2c5470f5106760168bcc82170d0c3a186230c920fe2037c39d082100a60148842806b1c240c340298f0e227a00bc013004a15a42b3837d002e06840378029006a0b1c81c81c70b8613ac81485730ae2127c395819c80df004c01180251fae3d9c2f94017802e004c1be855d0ace15a40118025021601bc24c81a50ba6143c19e89b9108e26f44e089bb09721334299865709be)) (q (ReplayFast.packedGroup 6 0x622178c50305e10d5e036837c86a314bc37a4343894a2722197c73d0a790ca60a589c4806b13fc3bd856f0ae615c40f6803503ce1a2c0a58396863f12bc50a43158ac21b2217dc06d0a950bd621688a485e70d9c3d641778a2e05da178c5110c3d0bb614d857c85d72a8c54f898909da2a2a16fcbe502350b5e56c89d4855711dc5fe813485472ee40d4812085070ee418e426b84d62392126c039050624fc150897b097609344a5894e849b00544bb824d054225ec4ed81608543005424c89768507005424d897684f3133401c4217853e249200ac015054209e4482803908ae0a0c4ba86d90cbe192c10b883a8507127c00a4279802a127c01c8457002a25d413c894f205e199c32082830543129449f4283929e38dc4ae4279825a005213bc4bb1ce9099616183ac802b25ec28e8015211909463fc8d48849b12544ba4225985e327c3dc42178b9625720c5c1a7000d05f64b8817d12c9023e047897d031508264c7868e83d71d6c58c41dd868a00e20c3c69d193e34a20bec79b0071054e38d903503e5035e24f80808147007400686d5030d00ee489803a80a713343dc86b51d9d00ee24f8495131200ec029809786562592029c49f01ae251a01dc0a3007607ac375849501ae178c19c902b0026279c32c849501ae00ec05181eb089e0ce410b86eb098a014c19d8225004a004c8608841093e07744f38097004640ac1ef844d0afe054c108827102fa3b041a1417d823636ac5bd817d007212ec313417d928e05f43d7834f185507ae4f8805381ae273201dc49f092a244c10b815301ae00ec26f8053119e1f2c0f58757041208d60ff87f2841312544f58305034507ae23b90cd034622d2029c03b09be131486884951e9e09440ff8f168077085c24a84c50876138c01d805303d6082478b824d06da3c42104c20d0f563e3c0ee861083d7014c26284e302a63614308836d16d608d46be4053898a138c05186eb02a6014c1bd83771a1e35f404e8bfc80a7085c24a803b01ae127c48988cf0f9607ac05186eb02a6014a0f5cf1d035a0d3c77584771f11014e24f87cb119e07ac24a84c509c600ec106820f04121fcc7868ef108ee11c47f0870700a611ac431425190ca07f479c424d83220d3c5e442358702343a10bc0a318d507ae40f836f101d077e3df8f3a82a7035c05184c50e2a054c23b8683089e434407d865882a7127c48980d70e2a028c2268759089e1bac07b80fb02a62f647f0808b0ffe067c3f241538146113c07d84c50c22035c084c7150cb1035e0518bde818708a416b40a3893e244c051842112e212544c48965073a266c01c40a381461254210849f0e7e1e4c2a8868f0c9e00e4394879b0e59028e05182511226127c2628495131212848718b53018610ac21683ad0212114406b847f000e12240d3822b0075035e26285251ed2035c2c4903d08b63cba06bc12501ad042624a84a116a6262420d8419024a00ec003847f1ed2035e1bd8dee818712542508b5301460944489827904ca127c4c490e30842277410b832b0872030c20c8447117e0f8c7b540c38422344c14981df1e5e3da42568108814709942658251122609e424f875904e208d4262849513121284210852516a609dc0a9824b049a07ac21580c3057e1aec84e89470eb210ec1418123095603e4086902101463f84413889d1726035a141c759053a160422380ff0a2607820f5c9dd03d622fa13bc4cb092a0994489849f0eb209c44c484a10e3a22fc4ee842103d707ac10b832b07c6235a132c49f04a2244c132827684f3159c24f8277892a3022132c42b085a0c02128c4cb13e108f601c84cd1321085e10b8ae6844f0dc47de42258c220e4447b83ff08f1085e22b81eb15d21e5425d84cd0dad07ae299853915d104260848ae6833b218c0af81ce81db1f3407688b482fb242c3f74175824e0d343d7415f931221dc195885a82b71de441641499142261209fc029189104ee1938139912e055c3cf4131899619ca097c1570e22155414f81310d2d044e15f822904a1043e0cb800682132c9c53686b9145d03b6402832b0ff903862528067001e00f406ec7bf020100be22b84cd005d03661ac902a815720dc0be889280c70c1c20640618836058202ec1a70a8a1c62021ca5f13ee43a2017c4bd0376089413c402d8a5a09da015c283038d001e74780071c5200bc03081090882377c0318f0117fa048c0ad85e920c200ac781805d01b100ae0848ddf00c63c040178bfd008e41dc14d802d00563c1463982f300860c8420e84ce80bb3c0c0558857068e0172055c02b1e0a0bc483f8621000e38a419780ab135e3542016c02b1e0a18140708f03067e04246ef80610882001c714802f06b6354406e802c81c30cfc0848ddf00c200ac782802f05e2018c78083631e0e0f2c19786230bd6037435140ab8156018202ec0f11e0d00b60168b4f00b903760918bfc80c3018478380071c52110c06e819d1aa103760158f050c0a0d9c08480e080c33c24030810f01ba042442b80e18e2a377a06ec0071c523c2406e8d51005a01742d985cd20ba03840848ddf008e044c72380a501ae03b40a681531ce23bfc155813e82273c2407081091bbe011c0a880ed80d200bc07680991dee0e3c78582091c5a3bba06ec0dd01c1043e1b180e19e02018e015855c80c300ac7828d3f0c09) (ReplayFast.packedGroup 6 0xf6c01d87bb012209bc24a850b0a1214a42c8858f0a7e151c25088ab051633d434984df023e4214113894702aa0b9c17280f5119505560f086fb01e60554050426f91aa14343664091898a1eec04882b50b750246262809109c5089e030825c8123024415d82270b39024613788ab092a1284814833918860244180822714c20e42113c4c504de22ac5b58c43093e12541ed832f12421eec11383cb00c21cd213ac5671be909be2848597044e166415d8c43012200ec26283db1fa60c2c16e82070cb1048e40287950245057e43f888710ee057c181888484bb248439a42518fca26b44a3424f913222441688892836b0fcc4a74163942a1672094c10f1311048e0918acf08f621dc15c82bb056a069c4e5904d0f46284a092c403005d030e23281630312126412e81250b06030c0b1869b20960b2402d8129036a026404f8250836b156404c809f104504a62c1805b067e1f4a092c0c302c6160c02d8465093224ac44a818904ba0c9441c8669042a17e40da83531301030e01780c305763fe426f82748187058c21c897d07c2093c765852306ca159c13784e105b614fc12e827d20da11940c4802f024a1b1406141258b06016c0278125083e103c1dd812886cb09bc1b282e887c309bc10f808d010e11141b2c7810a7e0a640278583093210e44be81a700b6058c12e8465031200bc19f901907c210fc33383650c821c5407b8e370252200221fcd3315fa2384617887c887314fc316442d805e09d62ac82e6849f09d4145824e86cb11940c4877110710b1e15d85dc8297052c0a68a2684c3156437d41638b0610e413081870a7e0654263805b067e11942918163080e1864149849908321b943e982c7075a10320c3c42d0ab2113a0b1c1630b0610e425f84c700b6101c0e8849906ca138c265843f120625b41878186887f160c02d886f10fa114446f841910c110e62c1805b08230e4c126440f8726201a206c71501b90986838819b0187160c02d833f08ca0c7424c87d302121bea044c559000d016e4b980890186016c2528970818712844e48a8a81130224061896b124212544b6852d0f4d030e48c8565097e098483a408981860224833805b118600ec26185f71509022625087a9057e181c821840d209e022457a440d857e181c833896d112a118403187591299030e207840d0f520a4c2a382bf1512126c43288f90185103e02d803b081b002c3d44405839a074c76443ff870612121facb071106065c4e943e99312273c16b8423021f272c087887687c32b2c4e3810f10dd0f767d282cf05221da21ebc03b1ba10f4625d8313167a433a039c7e500e6227a1e5c0390fca25c44918727113d0ef65458a9f00de2a4a1d5c03b083d0e9e0308554873b147c2b64397880e00ba168c52f07c9018e1688063072e1f9c4ed80630a6213042a680a921c9018e03184c111b5018e126839707d21f74126846507e6016c260877d00c639221cbc12302c10e1e263830a833f067c3fe839310250e163da834711690e0e86281fa87030aa43a0437d84e219621bdc83f069e20321acc8510f9a055c4424355834640cc45142e384921f6a156c751023905ae22984e882d32eec5de8580817705ac0b480bb1fbd09ee5a2849d16ad093e0d98ff8848f3b9c1a08ee4844b11d41ac40ab8156257a017c26f005d03760fd803f0f4900be017849f01ba257c41b900912023ee44b382471126089401c4247852e086c2638039099a090206ec4a5048e20cc06e83930541091e123855f094a127c017898d201203741508427049e06240d3827b08a60b8c1f382ad032e222c3bc84c106690b8e274888e855b3c8475e8b531a5e261a13dc9071282065c19583e71e322d4c790424f884e0a5c10d84c70072205437e8940848f00bc4c68fb920120dec48740e19c420d34712402f931a0384017875912a503864c680e1093e25fa070c98d01c240244848fb9131612fc28f82a10b6209ec148891e81c326344b0402f931a2584017898d1f724024484898b01ba0a8464d829f055a093c48f40dda012113c46086d11f724024070402f805e263406e8953048e129424f894312fe237c01c4247931a00bc4b040dd817a0372017c0bd01ba091c1aa898d1f724024017837b10d900be01782e3005e02f4804837d020900be1aa8247201226340d38007032e0a4414b884b104a00bc434437b832e062a123c24706aa3ee44b3837b054221141cc84a5093e25244c285cb0c720f721bdc247017a3ee41aa898d201212ac3f381050202333c1c08844848f0dec05e8fb92012041436880e1848e1fc40704381832e07d40d3874e86f70dec252849f1276257c188895f0abe12fc466437d85d2027c070437b85420f841cc80bd04f2109c2c380d302010d562ad80bd0a52263480484a5093e2404484882d11fa241c19580dd11fe0e641f1831106aa0eaa06ec49f0ab6142c25283c50eba0f0c2bf900901ba0b8a066c33105c90186066806106ef17bc0b04061819a1ecc03085fe819b1df41bb80cd02c10dde0b0893912260dec821863f06ed0dee48983df12f20c1c49c851d05361994038837b0d1207a431f862b15ba0e0c564437b86f60fa425f86e886f712ec25f8adc86ef265c83a400b8a8e0a4c60982bf15123ed40a6800b0b310dc62458b4521410d9626f840e86b71f4c37d4359898e)))) (q (q (q (ReplayFast.packedGroup 6 0x13242b3804d0d8a058202ec4c90ace01343628495043600ec29281450942127c2ee8069065e0a8c12682971312138c2658cf514c2017409183e702be021c23b82f307720e12043c4950992086c2718cf500d20a8c29281450306071c3fd8715018d0136047860d0436132439b84e309421354026815d010e0862047c52507560512043c1c720ae23aa041c6c1008501a61cf801e80a309c4094401f893e023c02185670a8e149400f805108e60fe428d40518076010c24a852500d2151c041801f0076010c2508ab9092a021c04884c501da02340284091803a37ec0d1825f0d360bea043c4a1010e00344aa408789421c540418091207a00ec0218ab9098a03b404f808708e6173c4898811128d021e2628087003e151c02185670a4a146c1fc8478810f128400f85470086159c292804102fd007e25085470ace149428c8517003e277c3ba80e509aa137c043860900a1007e01d85470a2e020c262801f01da023408784df0141043e2508547007612544d3810f08ee078441985250a32131404180431572145c2b3876d003e03b404685ab048a10c47d6410f898a020c01d804309422ae428c85170ace149424a85470eda007c076808d122601446e5821f0f69007e021800d003e37ec3e440ed81320c2c1d782c88107151c01d84a1092a010c55c85670a4a022c161871d1f5a137c0a8899504ce06e428b80e501da020c62640ed80761ed44898dca81cb26a451988aa812f0b0c37c8fac812300ec2a387cf1f6a0afc15e871d1fa606ca047c03b0086128420540698a8e159c36f8c4304d22654587897c80a3022c02184a10076127c55c840b092a0c1448981a3038239b46e5805101621aec2e788d911e6234c4648561133901467368ab908161ed457284df04e2419c2cc824b12f603fc05e839314ee014449d40438942039424f80910086131401d84950ed62084034819f011e1a4c271903309961eec04b80ed03c202c44d4808b1fa6166c14f837d021e044c07a85b7124225e442a856b023e39b46e587f715f61f5208fc92100c224f2087c1e101621962076cdfb018e02c407d826306f9031e11a8756811f131424a80430ed62084034819f01ca127c01d891308f2228c4c485151ca2023c27180c709960172063c1a3018e02c407880fb0c520df2063c37b0eae1fcc41381ab06b1023e28a8e5107820f142bf817700d6031a034c043098a12543b5849f01ca024401d88a912262624034808f021e02c45d680ed09c63f4c0d384cb012e0b8c2cd410f892a13143b588a9122600ec4a38989113e09344b2832b07ce26c2076c913128e259419588b5108501a64c488a9003a01b403480870eee1bfc389879903462f64195876f0395023e2b380910a4a11c41d9851b093e00ec1ef84951152244c4c483170636010c41084c50ed6039411583d9065e09c42d4903d000e043c047815f0996025c0cb87710656229c0588f45080a37ba072c091008600ec26f82c9209602862188596812f24ec83386ed03d201744c440918086208426285450a1212843b585470a7e09c43d4850b0076023c2a2853f1312151c265858f034e0174087800706560fa47b6408f898a12843b582710f52277c04784771ca242141be408f9312023c7b48f7508fe062a047c9890f2a233c3e5832b1db635d40d6818a80bb24ec54f84570779010e0218319063613141ed803b0ace149424a849f08e222a4489805d0a1614641ee903d00d605e40d38c4312fa137c370408590c6073c6158127069620ca02ec08f092a127c02184710632244c4c4902b098a0f6c18d8085062e00ec2b3852506da017428d876d06ae0244027809700ce3f4c4a3859b02460a3c3f24097931240ac45483db0ace025c2bf80a10b32137c0ce80ec81430adc12a80fc812f159c2c083b9012e095407f409784761662048c291056a117202ec08f008613142928547012201743de8705199e0ee407f405d8086023c04885670a4a151c02e8319092a127c4548913205613141ed831b010a01ac04b857f0772028426a84df0cb5028627185470fca1dcc16e81630339025e26283db0086127c18d80850632125445489130076023c04885670a4a151c02e852920560f0c1ef815f012e138c10f8bd10d5a094204bc495093e262426f8947012e22d2048c47113be2f742c882e705ca03ec377408f898a0f6c021849f122614941df87050636021481e836d0795020e0248274808700ec04884d50e1a13143dd826f011e020c15d84a10602159c08f84950a4a0ae402183db009e069c24f80e51c0a055407a86a90141055624a832f033e131401d8e0502aa11e445189130a2a16b44a383df01f60dec3f987570356057a0aac32f210a089c4a389a30fc9039604182b9092a00ec26287bb04de127c1978567023e149425083db009e0c2415b80e502a9067e1d081bc82ab11b48428227033d03962b380830a4a131415b82b9092a024426a803b0f7609bc04782bb093e0cbc0d383db0e1a128435480a101ee089c4c489470246001c4b183e705ad020e2508091007613143dd84d504de047c2cd843102a212541aa8cf51fa605541ed8083009e127c26f82e705ca15fc07283c7079206e41ef832f04ba0942072c091092a33d401d8355098a1eec13780f901ca07841978227128d05564d48067007a11b411d411f898a) (ReplayFast.packedGroup 6 0x2ab2062c0370aea138c292807d09d6034c4f580c5196e07fc64240c587a60312069c38d03dd031601b8cad03fe31e203ec0a9006e15d427184cb0a4a15e42918527018a034c03e848d10ca05940f980f90052016c0a481e507a632b40d88b6081f331741e98c5481a7034c291852701f2047c091810f10d5048e01b857509c6132c06980f9023e149c02d84ef0a9e1a54338812310ce21b422981e507a61202091c52700b6034c07c84ef07ca047e292883c81f300dc2ba84e309961494268849b091a029c41e85230a4e03e443588df110d03e627e85050a4e1ea4133829f0d0a21b41a88888818b00dc2ba84e30a4a148c29380c509a2126c24680a700fa21cc43b885f10ea21e4188852b0e1d031629180a90a4a149c062887310ee217c02d84ef02dd031601b85750af201f443281f3018a03b662281fd1881031629280aa815315dc1ef844911e9027621e824c80fb027403e8b43035e30f203ec1b100f9027601b8b51188a06b4634406b8af214143f6803703e2148c793816100d500de26f80a90a4a148c253809d0a0213f401b80ed0926031409b8b70818b14940c480a90a46027c51e871500ce004c7e680c50592059c01440ed815200dc24780ed013e1744110816704d204d2076c525013a02a4053852716c20d04459409d815203b429285230a4e00dc0c4809d063a0314127802881db14940e4818901da072405480a70aee14942bc85230a4e03e45ee8715172a017c1a6816111762e7207cc1c901da03e42928523165e2d0c0148167213903e605480a70a4a149c04e834f1499027605485250a46137c253809d0152029c292850109fa149c1a4834f06a603e46b184930dee011c191909d004a330c16e8739034103e604e80a90a46149c2ba86ab19ce41dc103840b00261a7a076c0ed039202a42bb85250a46149c2288ab9165a316c0ea9041005103b629281c900e2149c07c813501da312207cc0a90a46149c2bb85250af203e40a3831d02c200a402f8c5281db075402d85a3029102a6054816701da02a41348037026903b6076849b034d03b626f80ed000e083466840ed815203b42bb85ff024600dc19f82dd01e6059c29281890a4600a408f8c3d189e08e45e9412389be2962076c0a9006e048c2bb85ff01d9048e0b3813481db02a416e836911ea04fa054c5770bfe02a42918525006e137c0c48129028a23d4014812301d905166248c610492083c62740a9806e148c1088525031204a43f184df01520a7c0a288f50f3e0f540144145987a083463040a98a4e148c27e85051bc602a409f411f8a4a148c0c48029026a2d0c07c80f3023d04fe640820b19b504d62928523031204fa094c59f0a4609c4292852703123124014879f02b6016c1658149055232f2091c11d02c1047e5e98487175d029e08f84991286047c24f8039014e12ec09184cd025214cc42782a70409029e01c8135106619b405381230f7223f209ac11f093e250428f90672111029e09185330252047c24f8941109e114c09a803909721e3c0538205036e085a09ac2790245029e05382048247048c4a44129823e127c8338941106605ac44741239392047e08f80151281047e4a383a70d1e119428e906705121872044c0891e31044e4a7805b157e0e4c1a1405ba0ce047c00a83a70d1e018c28e812300c6016c0398129049a0fbc089412982ce016c039894f124e018409741239ede2062089c167049a1f84097892e80c71ea400a806281cb0fc40da4095812a1872031c063074e1a3c327805b0a3a002c07282c31f5a1084490811f0c3a0de425d8abd0d4e2bda072c06305361b940b3805b0016131c039811305da0234072830b053e0844126851d074e1a3c34c861b1242048c03083d5038a249a091c61d05a612ec532411f84120e9a089c06305361b9402d800b00e6159c82b8113006e0eb45f284eb02da03941d2818d0b42162a089c4c7053623c418540638a3a016c1d3868f023a007c219872300c60252076d0430d41016e0b087a9074e1a3c02d864700e6065401d841b0ace0a6c176825b0dca00dc04c870900f2178202dc05b00760184821851d0c3a13cc189904e80b700ec28e86610b061d1430e856309e22ac436c805a80e7047c29f85470f5215144c481130122015c55a80ed1c4614a4286890d0e7e260c4b88039024604a40398297148e086c2658241108501ce1b7889f00e60c541e88923020e19f2094c0391306259446f86bd128d048e27e85670c861bac26e85930856163208fc53f0a8e1ea42a2898904e201a40c541138076015a076c53f034a255a02bc1a500ad024622984571635015e076853f12ae14fc4b2824d0a8a262404880571305043e4c4805788a6015a076c53f015103962cd838f0b3102b614c80ad0ec5035e378861c818f273427140978a8e025a050c71d04ca138a00ac495093e244c4c4803b002a127c48980918942409a047c99f17f901a642181971219017639981c700222e941c1404d948e017423b8135009a035c24a84c9133e0aaa02ec4a10f6e132410d804d00ba035c14b860d007614940c1806901f603d438a8135038606142c082e1083d01a6250806900ba12544328cf50436031a043c715026901a6026849f092a1284265893b12260baa02ec04d04360a5c264812103ee125406b899f142d01362ee82b500ba)) (q (ReplayFast.packedGroup 6 0xf8c053407f8726029a019c6070b3616644c484210996266a018c3b71035008e18680a6801b101c00684a5093e038a006c4a50019006e18780a6801b00347dc8187089e1b4c041827b139a008c01886e701fd003603f8fb9001a14fc2b3843b00360d84053871501ea27344d387531ff2135c24b8371019a004c1948791095605d419380e1055e0c9c05a8ed31baa3a2427d803316b5006e228857f0836113c05780a3003610ac00680b10d9e3ee40c3853f013203d404f80d309c6165407440a3801a028c24f8326814701fc05480a281a7215405140af894a02ba05ac32711a102be2288fb9030e1ffc20d800d016201fc05380f510aa127c19380a9848e0d1c1a68ee280ff003424f8188801b01fc00680a909d609ec06990a08153125c25187d280ff01fc0068407010611dc051833f13ad020e0f0836b014d01fe00684070a7e159c01f84510832043c3b3407791020d1c1a68f10801b01dc10e80770a7e101c7dc8187093e12642528195075a28844d380a7001a019c0f0407780ee040c3684077880e3ee40f8818700ee0264215844e80ef101c7dc81f10da2061c2bd857f03e6106c05480771d4a1b9c01080b500fd01de368841b083207d4203849900ee020c07f40a985ea113a041c44f1f72061c0fa853f0ace036c42081d1015e2d5c04180a701520442092c011001e004c02a8233074a018a081c57b11b9038e08184508063428421587d306e2123c59882f10061020e251802f06d61b0c37380e30009020604180808003000431e4123800207aa08fc00109b5044600089b2821f00040b6410b80020bfa07dc001045903e6000876c81e700044ca40ed80020442075c001071103a6000831e81cb000412d40cd800216fa063c0010eb5030e00086ae815300040bf407d80020bda035c0010b01018e000851a80ab004400984628033014c28e801880a701f4029806b00c5014e02980631206074402a8919049a018c06189730abe263c358860f12b5015603180c312e60154326894d015212644b640a98abe1182029c83900c6030c4b980a900a600e2054c96d0932018a051c4a5014d018e02a80a312e625c403189db00aa028c4b9897100c6020c4b540a38146384c4b840a3814601542c1808115ed028e633897080ab028c01d896b014601f405481610a3e25c40e884070186240c24c897312da157c154853708c2015420c894c8153058405180a9093e12fc4b540a9897e02a205ec311014d02a601d8af8814b000430c40a38146127c4b580c3014a240c4b9807d049a1f7c3a6895a814b028c24f896b018625cc126812d093212944a6896d12b6245c053407d80fa24aa051c16112e101f603e816712e101f60178407094a029c09282a112b6253424f849912d625b406183110fea25ca035c49f12d5019628f84bf073a3ecc0c0846f0b5e13dc3f5403786261052000c0eb00fa02a400080ef01f600dc1b08367115a01ac0518bed19ce33ec052810a806f01f405485750af201942928189007e2fc407a8037070603bc04d8f411266000427e85050662099c0664065800201f41b4806b00ca02f445c8001015201f401b85250af2148c2ba8c5b06c20d9c6768ce7005207ec04d80ef17da02940858cfb066204fc24686be817b02a403580a380fa03ec076406b80021f8c47a400180fa00dc2bc857500d61f0c000406b91d201f2000c07d0e2a01f405480f501f6029c03285770af2148c293814700d600040518c1d170a316c09588c511d9028e03285250a4600a2000c037175e2edc0e9800080d7148c44f4065818e0e3c293805b006e15e403280a300d6283a032c0c701ca02f4074807d00ca0e3c04c814d0fd20582066c07d00ca02a407780fb006e15e4291884d13420332074c0a701d202a403e80370a4a148c07d8cb3094e12340ff8c8081d30fac47640e5815201f42bb852701d2029c07d80f51796114407240e981e602a40748bcb018e1084293805b099615dc4b484510de503ce1b4807c81db03d45e540e981ea01f2063c0c7015203a407d807c81d330dc12640c7815201f42bb80fb089502a605480c700fa0d9c660836919960d846618037195215dc2bc85230a4e15d461389450886253c1d4816901d22f8416c83cf0426293a063c0c7139a330a063c0a714960d0466040a980fa15dc45783690152330c2458b53089902a603e88af06d2029c29285270682177c6604097869a029a03ec07d006e15d4271818f0aee01f401b857509c60e3c05480c70a0a15e429182e50bfe10c4217809704e232a40ff800681d700dc2ba84e2818f02a403e8421006e15e42ba84e3093627ac265886503e603b429285230a4e00a402d8969029102a605480c716c2029c525834116b902a605480c7806e15d406340a9814e0d3c05385250a4e0c7407c407d80fa02a4087833f023e03ac5f78bed06c62f9c0c885bd0c6e418c5e740eb823e043c19f80eb06c603cc6608ccd184e05c40c840eb823e043c19f80a9199603ac61b8bcb072a27444d7411f80fa02a459b82ef16d1043e05480370aea138c2bb85230a4e273408783fd16d1043e05385770a46149c1fe892c81f3338c1a48b5c818b122c253407d815200dc2ba84e3099601f40bd80c501f2148c2928adf15ce1e5440440f98a4a257c29380f90a5620a40b78aa881f312fc293805b08fa) (ReplayFast.packedGroup 6 0x1564758406f923601bc07d4093894a20ba043c4cb005a12940a080391df2024404a878e80db046c05c80b7010d017e0148f36809b005414986e48063013429f800d00be159c016849f006204944db84a5014e1f4c033805d0ace024a018c04d03360134201804d0a7e003401890d9029e052c5138fd3005a12943e9805f093e02a42b38a33013500c6026806d00be0b14252849f015a0e8c1d087bf0b6e02bc5198031000902be01684a50fa6127c054cc63014e020c0fa80f51352019c4d183c9015200442bd857f08260c9a056c04d00da00b425287d3015a0f1407a8082815b013429f805f058a129424f856714661d743df809b8246001202fc04d005e100c02f4093818e0c8a02fc04d0a7e017c049882b093e00bc2ac8715063a1962049c04d093e017c18e80a7005a00bc2ac835a810f3fa4031406d88060132035c10904c101a6053806700b9017e252804c80bb09840f0404d802a013202bc27100bd0136016814100323be425f804d0052005c05a80db01c203942b28584809b006425f802d0282114c31880e08093003420840379d92375c0e68ed4805b12640068143093601fa006c053001a00e40168073006e165c210803b00321b1c06b4037801a014c01c802d00e60dbc09b80330076006426584d10b2a0dcc0a086790cba1d2c5ef80a6805b003401c803b00320fec02680a68057005c2638293005600dc01c801500920b0415f86c1005a07cc0fc88b703ea1c2c00781de805b15a4360801902f6015c28c850d046200b4183830f014e100407683c480af0a4c035404980ba057a01bc039002a158404a80170526131c015803703e6084403440378056017414f801702f600dc16082bf00ae00e400a80950ac2021c1498569002e024c073810f031a09c4024803f01f900de0368329006d01b600b829f00ba05ec01c801502560254043802b051a01b403d8754812708c408b40878032388c3e8804480db0054117818c806f00e400a801908aa025402e817b00560a4c7ea8107019e054402980cf006e03fa034ce2300d101ae16f8fd4808b01144a7402b802a025400b80151df200ac10880390ac201a614f8fb301c9017e0348006809b0c3c3cb402b8072158401580a7002a006404a8455061e0602022c92705f202b2016c4550972158436e402b802a06fc14984c7009a00b40f1818d009200aa016c04d00ba0a4c26381fb00f200b414980150032011401c402d858200b2026c49b10ca050400a8ef9003201b40db805d0526005c263806b014a0b04271804d036605ec04d805e80d700e425c81451331017e01c801909723be42b0829f057e09c406080070ee2051c17c80b080bb0a4c0298563007600642b487310072055422a813f030101160678044809b00e42638015003204c42714045898e126c0a086fd01a500d62638198805b0a6c36a8386802f1774026802d0006017c00b80af098e0a5c10d84e300ba022c0498035024207dc02284a7031a2f9426880bb059900d610d84c709c6132c02680350031017610d84c709c6132c026802d0006017c00b80af00320a5c3998035836e1f1c01c4017805a00d4001804d0436131c18e840b002d00d614b804d098e016c043401789c6031404140038aa60a5c0018731005a0a5c10d84c720b6054c38a85d703fe174a001c053006a00b414b821b009a131c2ee84e3086a129c268848b09a60174061806b210e005c82d83750005017621a8297081a037404582b300b9037605380cf08be0ee41df875d0f61000e38a8002805b00b401c409b81360372016ca470436024c2ee829f009a0064265849b02821154134802d16261e0407080db046e02d2016c49b0bba086c0498269009a00642658297098e0504283866d0c1a1cbc26a802d00d2120a0b1c6d9014d057e01c80151df2057c074416181d20394069824d01c214d421382b082bf014c067825882a3014c01c815101a6194c32a853506de19d435b8ffd197e12ca0aec0150129006600c898280670064019409180320242034c01900d1014600c805082ab00641eb4151803205f20a3c01905ad051600c823c828700644bd414180322622014c019005104fe00c89c280bf006402f413780322ad2067c019019d04d600c8192825f006445e412b8032434a094c0191601044600c83f68207006439f40ff80322aaa07dc019142503a600c896481cb006449a40e18032248a06dc0191219035e00c895681a700644c840cd8032227a060c0190fc902d600c88428163006442840ad8032200a04ac0191ba102262a382bf1f5a0af430382290ace1d2400a8d6501f6046a030c3411db5016e38a868307fd0066489805b074e1a3c00c81d70a3a035a02dc061049a0ddc02d4061802a016c04480610f52059c00c86c1125e00642a3812f0fc102260448161087604741d3868f0032147482180948113007c3d44035806a1d8200cc3a72136006202cc33f0a7e0cac1f389a7011100ae0fb802b021900d605782990ad215bc2b3857100a600d410d81f311de0b94174907b1806016483c814101ea000a01ac571053200d42b88569053223bc1729035015a078c05890950bad02c62b8856905320b9405681e305d215bc07a814103da0134300403583ce00d40a140af8da61d6447c804d015e059c02f40af809a23e43ac831d01ca030438a85da8147))) (q (q (ReplayFast.packedGroup 6 0x1284027400f81ae0024007404581821a2409e804480b71f1401a8d4080b3258421486e280af00243f3824d0fb20e043eb40558f3e225c0a4815b0276119a028c02d1ae900e6093802d1855003e00780cd0076006401c864500a5013e06b815d1572008a026c04d0032005c12183df0955013600b811c8047008c63f404980fe0932022c1db0169010e00480d2806f0d040534035868e029a019c349014d00c61a780a6805b0d4c053402b87ce029a00fc49f0125005e004800f801e0384029815d01a6005c00f8ef901ca0a9479280e8803f003c01d801f1c46057400b8160803f00ec00b824d01c2034c07280810182055c19680e8801f00e42b0801500323be425c84550d1219d400781b704ee014a007c009002e3be42b0801909721a1c22a80e501a600ac1498287044608a406d8537055219bc029800901a60a4c2b48c5f0736093439880d68017029c1af8119116201d40b94009801200cc00f849f2085002600f84a5014e127c004802d0d820c743e9805d003e00d4765808d094a002403380cb001e002c2c5400f803e00cc25b80090536129401a808d00ce003c3608013074a1c5424f805b03f23b2c2b3853f005a00c413f805500c500d600f85670012322c14d8033096e129424f803500b61c5420681f909be08747fc83b1214100d6016801f094a1f4c00486c1093e01340534033806e00d401880090066007c006849f094a193418e802d00f601e43e98068806b002400680370062193400f849f0a7e00b42b38615006a004c0658055021a04541d290d90502018a01ac009006e00c414a801f093e00cc006864d094a0c7401680a7006a087403387d300b900de00f84a5014e14fc24f8009005a159c0218273006e1b0418e826d1f721f4c07986fb01e2013c064871501ee17ea01bc045003e127c0068037025a044a01bc049008a007c01b812d112100de01b8043042a1e0c01c4049808a007c09688348087011400f8049008604b448a4049803e1294053849f001200b4360800b140a281c31d8052808b007c25280a7008a0fb486a8052808b0034126400b801a002a00fc0450062012400f812f026a01140188049003e00b40a080298032114c01483348093002436080d7008a04d400a8019005a11840a040458012003414a864d00e6010c26380150056006409485990072025426584df08d2388c3444037806e0394004800d002e04740ac8030806f002401b80450e6e09ac0184045806e002402986c1094a029c0068927008a0e6c126878900710116252849f014e00341c98a5c806f129424f8009005a0034019804309ca0114024879f03122764290892f194e197c334866b0bfa2444446803903760d1406a8ec303b20844124807109221f4c23f8036809300cc272849f125e00cc02184e5093e148438e84cb008a1e7c653865f0cd624440ee888c808b00b449840438012003408e40338012003408e80308013012402b80a700120114019802d001a05042538271008601cc0d38051134e102c55c82528093018402b80a700920024016800d093e069c126890712fe065c02c895e80c3015c053830f1039015e0048033008a00b425084a5025e06240a08019005209c42298c4b0669012602480a7094a02d2022c009006200cc15a87bd008a1e0426f85990b3a14340a6896f10a50116004813300610026019802d003e01ac03084df00120ae421684a6801301142b38061023e01ac019801f005a0a742538fb504520afc0358033003e151c016856700ae15643a380091aca03e2030c039001a00b4019801f00d61c7415f8c43014e01b4821829f00ee1584030879f064e01bc09c84e705aa226448e837f0c2d01860c480a70a8e04b4136831d134e018476c40778ac20034019801f0e3a310c821829f0a3e3cdc037c8970f3e0be4193406d8282006409a873a80d700cc00f806a808b00cc00f804500d7129402fc03900be0062022c02d0066007c02284a680af151c80584a6809f00b42b38559047d0116006812d083d00ce01680330a1a151c29f80310056050400b88710352015a019c033006202940068045083d013618e805c808b00cc018800d008a0b1c1674045801a00cc0188045094a029c01687d3034e029400a8567009a137c10e8599058201b4027805d03ea019c201803d00ee05d41c98720809f1d7414183bf1466039c027404d801a131c01980310526011425280a7005a1f4c05280150ace1034026808b21b20174049806b04fe1802035c283077e0ed403e84630d19013626380310526129427184d5002a029420680a7005a1f4c0268099029e017414183bf009f00142ad4045898e00cc0188293002a00b4006802b094e16642cd84df010e3f4c0db8732806700540358019007200b40a08045060e00ca022c4b90ac22332019c00d00a600e400a806b003212e477c802d0ac20e7c02784a700de020c1ef8401026e00cc25a829f008901be044806b005a050400a8019007200342b384c7094e3cdc060810302f6014c048871702160d7400982fd0666037c05088b7099615fc0378417017e0f0407f404f9056022400a806b009e00b40548361094d02a60fa8015003202a405383690182196407780f50b8a1ebc0598127039e0c4c08840a9802a00b43d0406b802a00b425280a7134e04b41368fb9063a20ac035409b9d42) (ReplayFast.packedGroup 5 0x234001809f00120054014833700b601640d380010e3e007c03683d9001a017c02b80688003000c00580f5000200641e4400b802a00ec285800b000220bc1e0400b800600a404680210116016c0738101001201640128337002a1c7c00580210116000c0128011003a0f6400680d100c60164156405788860932006c00d08a215fc3ff805680d3082c1008efc80bf017c1008e9e80bf00d41058e928017002c036401f80da017c00f806f014601a2037c2011e9901b60368f81006e3dfa036c097006a3df2031c0f500b9016e02780550075000e00a808d004a00a419b800301c6020a001c08b005202340048437004a0cdc031800308820932001c05b005a00cc001406380c6362401a8d8a80c700b40198f90803f017c05e80628007026c0014019803e000a005c0190015016e02d800280d7006452b406980320d7a031c01902e5018600c879e80bf0064458405d9f72000a02cc01909e9015e00c90de80ab09b4001404f8a86000a026c5410005012e00c8926808f00644984045803220c2021c019125d010600c8936807b006447d403b8ab6000a01cc409000500be20380028057005c3ac8048803714cc29a89608033000c2528003072e0122002c00309320cea000c003094a000c2bf857b0036127c000855b0a16001400c8321077e13ac17981048003000c24f8039003610742ab802b0032275c000402b800612642b8851901d6000c1da805308320024217812d083a00bc015892912ce24041e687dc8057108c0158e4f006e3e4201cc4190499006e00d80030076014c20c8009085e1074017812d0af6126424f876b031200e402a8ee9006a3bb201cc425007100ee001805308320024217812d0932127c0d383f50312225c4738ebe8037002425f800308ca1074017812d00a6158c20c8055003611ba014c499000500060018499001215ec00c808f000604b40028019093215ec2bf88b710ca1064004842f093e0efc2b8802f0aae129417980d90642000403e827f050a021402b4019802e324c0244017894a000a002c003094a000c0098005078a00f400b84990671001600184a9008e010420c841d077e00642ad802f025a00a400240398ac60164211800f15c100a60018009085e00bc3c28ccf0072015a00cc0030aae041200bc04b0105000e001803b00921284001c04300a603a400b804d012a000c00c851f0db6038200bc017019a006428f80950086000c2af8044801f12fc027400381ca00a4007800300bd00a624a8028809f006c4664029802a003c0018009028204bc095800f000600a2007c00901a6157c0078e2302ba1a9406b864101d209346f483990032)) (q (ReplayFast.packedGroup 4 0xa400582a91d9e14dc35986630d3a254c05e8064801724242af800e800f00240208015000e00a402340078056010c022804b04f2000401e869d0cda198433f40058732028c0114003805209e44bf8003097e147c00282030679001613c8046800709e4014890880030154000800300720122001c02f000300a400a801700060014008800100260034005800700ba056c03082a904ae12c418e8f571ec601ac01a833b1ebd003600b801100060004009800b000e006c00a815b00c202ac154800d1ffa1e743588899113619842298162800326a46fd90290d2600fc000802680273b7401a80971db640ac76c4011802e00a400c801d0026027c51e8035012e004200ec05d000a131c271844f071e1362008c06710f63d7a003c007009a00ea003c05d1316001c0d3800b809e00ea003c05d108a001c0cb805d0076013c48740058022007401a80971ebe002c002401d802a00ac18e40198052000a008c02900ba005c01d804f00263d1c00889cd1ed6000c01b8f6317b201641008f588027005c001809f147a019c7b18013006e2692008c017002a138c26382251dba01fc44b400d8852014a001c00d000603640288f6a801b003404b802d1ae500367b180311aed002e01a8f5f071602747b24003806a00cc6bb4001804a008400e80110116) (q (ReplayFast.packedGroup 1 0x157c41b80a30b91000600b802b000200540048951130a157c4af86f10009000601580090002005c4ac80bd10390006000802b08ca000c003855f002e) (ReplayFast.packedGroup 0 0xac0048015002e000441a883d108a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29764 : (runProg 6 (evenMask 217) (s29764,get4 s29764 0) p29764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u87 := (R u23 Z1129 23)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29764 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5013 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5530,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u76 Z2283 76),Z6246,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5171 u84 84) u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1485,(R Z5675 u107 107),Z1485,Z1485⟩,⟨(R Z2634 u52 52),Z6434,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3833,Z7392,Z3833,Z3833⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),Z6708,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4186 u84 84),(R Z7589 u28 28),(R Z4186 u84 84),(R Z4186 u84 84)⟩⟩,⟨⟨Z887,(R (R (R Z5404 u26 26) u90 90) u117 117),Z887,Z887⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6042 u80 80),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6860,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨Z4564,Z7778,Z4564,Z4564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5053 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5567,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2401,(R Z6302 u80 80),Z2401,Z2401⟩,⟨Z3645,Z7087,Z3645,Z3645⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5207 u26 26) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1554,(R Z5704 u117 117),Z1554,Z1554⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6478,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3874,(R (R Z7446 u28 28) u80 80),Z3874,Z3874⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1761 u102 102),(R Z5864 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6741,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4266 u26 26) u90 90),Z7627,(R (R Z4266 u26 26) u90 90),(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5429,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6894,Z3317,Z3317⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1365 u28 28),(R Z5608 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u40 Z2463 40),Z6354,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3713,(R Z7195 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5246,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1595,Z5781,Z1595,Z1595⟩,⟨(R u62 Z2790 62),(R Z6538 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z4058 u26 26) u90 90),Z7501,(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5357 u26 26) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u40 Z1819 40),(R Z5972 u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z3046 121),(R Z6786 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4310 u26 26) u90 90),Z7677,(R (R Z4310 u26 26) u90 90),(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5453,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2183,Z6136,Z2183,Z2183⟩,⟨Z3373,Z6928,Z3373,Z3373⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5149 u84 84) u109 109),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1390,(R Z5634 u117 117),Z1390,Z1390⟩,⟨(R u121 Z2547 121),Z6398,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R (R Z7297 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5288 u109 109) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1654 u128 128),(R Z5806 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6600,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R Z4124 u84 84),Z7535,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z811,(R (R (R Z5385 u26 26) u90 90) u107 107),Z811,Z811⟩,⟨(R u116 Z1854 116),Z6002,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4462,(R Z7742 u28 28),Z4462,Z4462⟩⟩,⟨⟨Z1105,(R Z5505 u117 117),Z1105,Z1105⟩,⟨Z2243,(R Z6194 u28 28),Z2243,Z2243⟩,⟨Z3449,Z6964,Z3449,Z3449⟩,(R (R Z4946 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5030 u109 109),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5549,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u76 Z2288 76),(R Z6256 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3589,Z7061,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5189 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1496,(R (R Z5683 u109 109) u117 117),Z1496,Z1496⟩,⟨(R u116 Z2643 116),Z6446,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3840,(R Z7403 u80 80),Z3840,Z3840⟩⟩,⟨⟨Z606,(R (R Z5322 u26 26) u90 90),Z606,Z606⟩,⟨(R u38 Z1713 38),(R Z5839 u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2955 121),Z6717,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4200,(R Z7594 u28 28),Z4200,Z4200⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3233 u64 64),Z6866,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨(R (R Z4590 u107 107) u109 109),Z7802,(R (R Z4590 u107 107) u109 109),(R (R Z4590 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z5065 u84 84) u109 109),Z35,Z35⟩,⟨(R u121 Z1274 121),(R Z5573 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2413,(R Z6314 u80 80),Z2413,Z2413⟩,⟨Z3658,(R Z7097 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z398 1),Z5223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R (R Z5757 u107 107) u117 117),Z1560,Z1560⟩,⟨Z2722,(R Z6494 u28 28),Z2722,Z2722⟩,⟨Z3878,(R Z7458 u80 80),Z3878,Z3878⟩⟩,⟨⟨Z657,(R (R (R Z5343 u26 26) u90 90) u107 107),Z657,Z657⟩,⟨Z1765,Z5886,Z1765,Z1765⟩,⟨Z3018,Z6752,Z3018,Z3018⟩,⟨(R (R (R Z4280 u26 26) u90 90) u107 107),Z7639,(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩,⟨⟨(R Z969 u87 87),(R Z5435 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨Z3321,Z6900,Z3321,Z3321⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5103 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1372,Z5615,Z1372,Z1372⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6362 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3729,Z7220,Z3729,Z3729⟩⟩,⟨⟨Z473,Z5256,Z473,Z473⟩,⟨(R Z1603 u87 87),(R (R Z5790 u107 107) u109 109),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u126 Z2816 126),(R Z6548 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4082,Z7505,Z4082,Z4082⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5362 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1825 40),Z5979,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z3059 121),(R Z6796 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4336 u107 107),Z7698,(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩,⟨⟨Z1076,(R Z5476 u107 107),Z1076,Z1076⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨Z3413,(R (R Z6936 u28 28) u80 80),Z3413,Z3413⟩,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5153 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u76 Z1426 76),(R Z5643 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2582 u52 52),Z6406,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3783,(R Z7303 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z574 76),(R Z5294 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5816 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2938 57),Z6626,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4132 u84 84),Z7549,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1864 116),Z6014,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6825,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4482 u109 109),(R Z7748 u28 28),(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩,⟨⟨Z1116,(R Z5512 u107 107),Z1116,Z1116⟩,⟨Z2248,Z6206,Z2248,Z2248⟩,⟨Z3471,Z6985,Z3471,Z3471⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5037,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5555 u107 107) u117 117),Z1182,Z1182⟩,⟨(R Z2316 u46 46),Z6268,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3596,(R Z7070 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5198 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1530 126),(R Z5689 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2658,(R Z6456 u28 28),Z2658,Z2658⟩,⟨Z3860,(R Z7415 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5327 u26 26) u90 90),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1726,Z5846,Z1726,Z1726⟩,⟨(R u121 Z2959 121),Z6731,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4240 u117 117),Z7605,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z917,(R (R Z5417 u26 26) u90 90),Z917,Z917⟩,⟨(R Z2024 u104 104),(R Z6064 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3255,(R Z6886 u80 80),Z3255,Z3255⟩,⟨(R Z4602 u107 107),Z7827,(R Z4602 u107 107),(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1280 121),(R Z5583 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6326 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3690,Z7121,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z422 65),(R Z5231 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,(R Z5762 u109 109),Z1580,Z1580⟩,⟨Z2741,Z6512,Z2741,Z2741⟩,⟨Z3882,(R Z7470 u80 80),Z3882,Z3882⟩⟩,⟨⟨Z684,(R (R Z5347 u26 26) u90 90),Z684,Z684⟩,⟨(R (R Z1788 u3 3) u39 39),Z5956,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z3022 57),(R Z6764 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4288 u26 26) u90 90),(R Z7646 u28 28),(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨Z982,Z5444,Z982,Z982⟩,⟨(R Z2161 u46 46),Z6118,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,Z6918,Z3341,Z3341⟩,Z4670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5125 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1376,(R (R Z5621 u107 107) u117 117),Z1376,Z1376⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6368,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3737,Z7241,Z3737,Z3737⟩⟩,⟨⟨(R Z491 u90 90),(R Z5273 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1614,(R (R Z5795 u107 107) u109 109),Z1614,Z1614⟩,⟨(R u120 Z2856 120),(R Z6566 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4092 u109 109),(R Z7512 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5376 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6808 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨Z4366,Z7714,Z4366,Z4366⟩⟩,⟨⟨Z1086,(R Z5487 u109 109),Z1086,Z1086⟩,⟨Z2204,(R Z6176 u80 80),Z2204,Z2204⟩,⟨Z3424,(R Z6942 u80 80),Z3424,Z3424⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z247,(R (R Z5158 u84 84) u107 107),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5663 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2589 116),(R Z6411 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3789,(R Z7322 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z581 76),Z5302,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z5821 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2942 57),Z6644,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4150 u84 84),Z7571,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6026,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3198 126),Z6835,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4492,(R Z7755 u28 28),Z4492,Z4492⟩⟩,⟨⟨Z1123,(R Z5517 u117 117),Z1123,Z1123⟩,⟨Z2256,Z6224,Z2256,Z2256⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5043 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1222,(R Z5561 u109 109),Z1222,Z1222⟩,⟨(R u126 Z2386 126),Z6284,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,(R Z7075 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5202 u26 26) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 Z1542 126),Z5696,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6468,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3864,(R Z7428 u80 80),Z3864,Z3864⟩⟩,⟨⟨Z646,(R (R (R Z5332 u26 26) u90 90) u109 109),Z646,Z646⟩,⟨Z1752,Z5856,Z1752,Z1752⟩,⟨(R u121 Z2963 121),Z6735,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4256 u26 26) u90 90),Z7614,(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨Z932,(R Z5423 u109 109),Z932,Z932⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3259 u128 128),Z6890,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,Z5591,Z1358,Z1358⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6340 u80 80),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3707,Z7157,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z431 65),Z5240,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5772,Z1586,Z1586⟩,⟨(R u62 Z2777 62),Z6524,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3886,(R Z7491 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z695,(R (R Z5353 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1815 u107 107),Z5964,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3032 57),(R Z6781 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4298 u26 26) u90 90) u117 117),Z7667,(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨(R u23 Z1027 23),Z5448,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z2173,Z6128,Z2173,Z2173⟩,⟨Z3355,(R Z6922 u28 28),Z3355,Z3355⟩,Z4692⟩⟩,⟨⟨⟨Z141,(R (R Z5134 u84 84) u117 117),Z141,Z141⟩,⟨Z1384,(R Z5630 u109 109),Z1384,Z1384⟩,⟨(R u57 Z2522 57),Z6380,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3760,Z7287,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5283 u107 107),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1633,(R Z5801 u107 107),Z1633,Z1633⟩,⟨(R (R Z2877 u87 87) u117 117),Z6580,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4108 u117 117),(R Z7523 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5381 u26 26) u90 90),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u116 Z1847 116),Z5994,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z3117 116),Z6814,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨Z4422,(R Z7737 u28 28),Z4422,Z4422⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5495 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2210,Z6184,Z2210,Z2210⟩,⟨Z3430,Z6953,Z3430,Z3430⟩,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5164 u84 84) u107 107),Z287,Z287⟩,⟨(R Z1469 u30 30),Z5671,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2611,Z6422,Z2611,Z2611⟩,⟨Z3805,Z7337,Z3805,Z3805⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5313 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1695 65),(R Z5826 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4168 u84 84),Z7581,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨Z859,(R (R (R Z5399 u26 26) u90 90) u117 117),Z859,Z859⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6034,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u126 Z3206 126),(R Z6847 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4510,(R Z7765 u28 28),Z4510,Z4510⟩⟩,⟨⟨Z1127,Z5525,Z1127,Z1127⟩,⟨(R Z2267 u12 12),(R Z6236 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3515,Z7031,Z3515,Z3515⟩,(R Z4994 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5019,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5531,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u76 Z2284 76),Z6248,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3574,(R Z7058 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z297 u102 102),(R Z5172 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1487,(R Z5679 u107 107),Z1487,Z1487⟩,⟨(R Z2635 u52 52),Z6436,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,(R Z7398 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5319 u26 26) u90 90) u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1704 65),(R (R Z5834 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),Z6713,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4190 u26 26) u90 90),(R Z7590 u28 28),(R (R Z4190 u26 26) u90 90),(R (R Z4190 u26 26) u90 90)⟩⟩,⟨⟨Z897,(R (R Z5406 u26 26) u90 90),Z897,Z897⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6044 u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3211,Z6862,Z3211,Z3211⟩,⟨Z4566,Z7791,Z4566,Z4566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5568 u117 117),Z1235,Z1235⟩,⟨Z2402,(R Z6304 u80 80),Z2402,Z2402⟩,⟨Z3647,Z7088,Z3647,Z3647⟩⟩,⟨⟨Z387,Z5210,Z387,Z387⟩,⟨(R u23 Z1555 23),Z5707,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u116 Z2706 116),Z6484,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3875,(R (R Z7449 u28 28) u80 80),Z3875,Z3875⟩⟩,⟨⟨Z652,(R (R Z5338 u26 26) u90 90),Z652,Z652⟩,⟨Z1762,(R Z5865 u117 117),Z1762,Z1762⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6744,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4274 u26 26) u90 90),(R Z7633 u28 28),(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5431,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1366 u28 28),(R Z5609 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u40 Z2472 40),Z6356,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3716,(R Z7199 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R Z462 u12 12),(R Z5250 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1598,(R Z5784 u117 117),Z1598,Z1598⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6542 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7502 u28 28),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5358 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨(R u121 Z3048 121),(R Z6789 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4316,(R Z7688 u28 28),Z4316,Z4316⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z5468,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨Z3375,(R Z6932 u80 80),Z3375,Z3375⟩,(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5150 u84 84),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1391,Z5636,Z1391,Z1391⟩,⟨(R Z2556 u117 117),Z6400,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,(R Z7298 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u76 Z522 76),(R Z5290 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5809 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6602,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z7539,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1858 116),Z6004,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6820,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4466,(R Z7744 u28 28),Z4466,Z4466⟩⟩,⟨⟨Z1108,Z5508,Z1108,Z1108⟩,⟨Z2244,Z6198,Z2244,Z2244⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5031 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5550,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2289 u107 107),Z6258,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3591,Z7064,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5193 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1497,(R Z5685 u109 109),Z1497,Z1497⟩,⟨(R u116 Z2645 116),Z6448,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3854,(R Z7404 u80 80),Z3854,Z3854⟩⟩,⟨⟨Z609,(R (R (R Z5323 u26 26) u90 90) u117 117),Z609,Z609⟩,⟨(R u38 Z1718 38),Z5841,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4224 u109 109),(R Z7596 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5411 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),Z6056,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3234 u64 64),Z6878,(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R Z4594 u107 107),Z7812,(R Z4594 u107 107),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5072 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),Z5576,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2435,(R Z6316 u80 80),Z2435,Z2435⟩,⟨Z3675,Z7100,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z415 65),(R Z5227 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u23 Z1564 23),(R Z5759 u107 107),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩,⟨Z3879,(R Z7461 u80 80),Z3879,Z3879⟩⟩,⟨⟨Z663,(R (R (R Z5344 u26 26) u90 90) u109 109),Z663,Z663⟩,⟨Z1773,Z5898,Z1773,Z1773⟩,⟨(R u57 Z3019 57),Z6756,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4282 u26 26) u90 90) u109 109),(R Z7643 u28 28),(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩,⟨⟨Z971,Z5437,Z971,Z971⟩,⟨(R Z2157 u46 46),Z6108,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3333,Z6901,Z3333,Z3333⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5105 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1373,Z5616,Z1373,Z1373⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6363 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3732,Z7223,Z3732,Z3732⟩⟩,⟨⟨(R u76 Z477 76),(R Z5268 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1604 u87 87),(R (R Z5791 u107 107) u109 109),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2825,(R Z6554 u28 28),Z2825,Z2825⟩,⟨Z4084,Z7506,Z4084,Z4084⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R Z3069 u107 107),Z6798,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R Z4340 u109 109),Z7705,(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩,⟨⟨Z1077,(R Z5479 u107 107),Z1077,Z1077⟩,⟨Z2194,Z6154,Z2194,Z2194⟩,⟨Z3415,(R Z6937 u80 80),Z3415,Z3415⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5155 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1427,Z5646,Z1427,Z1427⟩,⟨(R Z2584 u52 52),Z6408,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3784,Z7308,Z3784,Z3784⟩⟩,⟨⟨(R u76 Z575 76),Z5296,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,(R Z5817 u109 109),Z1659,Z1659⟩,⟨(R u57 Z2939 57),Z6632,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4136 u84 84),Z7551,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u104 104),Z6016,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z3181 62),(R Z6829 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4486,(R Z7750 u28 28),Z4486,Z4486⟩⟩,⟨⟨Z1118,(R Z5513 u109 109),Z1118,Z1118⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨Z3472,Z6988,Z3472,Z3472⟩,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1187 23),(R Z5557 u107 107),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R Z2318 u46 46),Z6272,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3613,(R (R Z7072 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1535 126),Z5691,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3861,(R Z7416 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5328 u26 26) u90 90),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u38 Z1729 38),(R Z5848 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2960 121),Z6732,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4248,Z7608,Z4248,Z4248⟩⟩,⟨⟨(R u23 Z922 23),Z5419,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6068,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3256,Z6887,Z3256,Z3256⟩,⟨(R Z4604 u107 107),Z7837,(R Z4604 u107 107),(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u90 90),Z5586,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6328 u80 80),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3691,Z7145,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z424 65),Z5235,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1582,(R (R Z5764 u109 109) u117 117),Z1582,Z1582⟩,⟨Z2744,Z6518,Z2744,Z2744⟩,⟨Z3883,(R Z7471 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z685,(R (R (R Z5348 u26 26) u90 90) u117 117),Z685,Z685⟩,⟨Z1792,Z5957,Z1792,Z1792⟩,⟨(R u57 Z3029 57),Z6767,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4290 u26 26) u90 90),(R Z7649 u28 28),(R (R Z4290 u26 26) u90 90),(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5445 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2164,Z6120,Z2164,Z2164⟩,⟨Z3351,Z6919,Z3351,Z3351⟩,Z4672⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1377,(R Z5624 u107 107),Z1377,Z1377⟩,⟨(R u57 Z2509 57),Z6370,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,Z7265,Z3738,Z3738⟩⟩,⟨⟨Z493,Z5275,Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5796 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2857 120),(R Z6568 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4094,Z7514,Z4094,Z4094⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5377 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1836 40),Z5988,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6809,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨Z4396,Z7719,Z4396,Z4396⟩⟩,⟨⟨Z1088,Z5488,Z1088,Z1088⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨Z3425,Z6947,Z3425,Z3425⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5159 u84 84) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1447,Z5665,Z1447,Z1447⟩,⟨(R u116 Z2590 116),(R Z6412 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3792,Z7326,Z3792,Z3792⟩⟩,⟨⟨(R u76 Z582 76),(R Z5308 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),(R Z5822 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2943 57),Z6660,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7572,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6028,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3199 126),(R Z6840 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4494,(R Z7756 u28 28),Z4494,Z4494⟩⟩,⟨⟨Z1124,Z5522,Z1124,Z1124⟩,⟨Z2259,Z6230,Z2259,Z2259⟩,⟨Z3503,(R Z6997 u28 28),Z3503,Z3503⟩,(R Z4983 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5045,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1223 120),(R (R Z5562 u109 109) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2390 126),Z6292,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3619,(R Z7078 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5203 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z5697,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6469,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3866,(R Z7430 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5333 u26 26) u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1758,(R Z5858 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2964 121),Z6737,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4258 u26 26) u90 90),Z7615,(R (R Z4258 u26 26) u90 90),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨(R u23 Z935 23),Z5425,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3260 u128 128),(R Z6891 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1362 u28 28),Z5592,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,(R Z6348 u80 80),Z2454,Z2454⟩,⟨Z3708,(R Z7173 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z436,Z5241,Z436,Z436⟩,⟨Z1589,Z5773,Z1589,Z1589⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6532,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨(R Z4052 u84 84),Z7494,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z696,(R (R (R Z5354 u26 26) u90 90) u107 107),Z696,Z696⟩,⟨(R Z1816 u107 107),Z5966,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3033 57),(R Z6782 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4300 u26 26) u90 90) u117 117),Z7672,(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨Z1032,Z5449,Z1032,Z1032⟩,⟨Z2175,(R Z6130 u28 28),Z2175,Z2175⟩,⟨Z3357,Z6923,Z3357,Z3357⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5136 u84 84),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1387,(R Z5631 u109 109),Z1387,Z1387⟩,⟨(R u121 Z2535 121),Z6386,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,(R Z7293 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5285 u109 109),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1634,(R Z5802 u107 107),Z1634,Z1634⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6586,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z4114,(R Z7524 u28 28),Z4114,Z4114⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1848,Z5996,Z1848,Z1848⟩,⟨(R Z3120 u128 128),Z6815,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4434 u107 107),(R Z7738 u28 28),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩,⟨⟨(R Z1102 u30 30),Z5498,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨Z3441,Z6955,Z3441,Z3441⟩,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5165 u84 84) u109 109),Z290,Z290⟩,⟨(R Z1470 u30 30),(R (R Z5672 u107 107) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2613,Z6424,Z2613,Z2613⟩,⟨Z3806,Z7339,Z3806,Z3806⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5314 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z5827 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2948 57),Z6690,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4170 u84 84),Z7582,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨Z864,(R (R Z5401 u26 26) u90 90),Z864,Z864⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6036,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u126 Z3207 126),Z6852,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4554 u107 107),(R Z7767 u28 28),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩,⟨⟨Z1128,Z5526,Z1128,Z1128⟩,⟨Z2279,Z6238,Z2279,Z2279⟩,⟨Z3531,Z7037,Z3531,Z3531⟩,Z4995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5027 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5545,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u76 Z2286 76),Z6252,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩,⟨⟨(R Z298 u102 102),(R Z5176 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1490,(R Z5680 u109 109),Z1490,Z1490⟩,⟨(R Z2637 u52 52),Z6438,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3837,(R Z7399 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5320 u26 26) u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1706,(R Z5837 u109 109),Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z6715,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4192 u26 26) u90 90),(R Z7591 u28 28),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨Z909,(R (R Z5407 u26 26) u90 90),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3231,Z6863,Z3231,Z3231⟩,⟨Z4570,Z7799,Z4570,Z4570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5063 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,(R Z6308 u80 80),Z2404,Z2404⟩,⟨Z3651,Z7091,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z389 1),Z5212,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R (R Z5753 u107 107) u109 109),Z1557,Z1557⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6490,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3876,(R Z7454 u80 80),Z3876,Z3876⟩⟩,⟨⟨Z653,(R (R Z5340 u26 26) u90 90),Z653,Z653⟩,⟨(R Z1763 u102 102),Z5868,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6745,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4276 u26 26) u90 90),Z7636,(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨(R Z967 u84 84),Z5433,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6100,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3319,Z6897,Z3319,Z3319⟩,(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z5610,Z1368,Z1368⟩,⟨(R (R Z2477 u46 46) u64 64),Z6358,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,Z7203,Z3719,Z3719⟩⟩,⟨⟨(R u76 Z467 76),Z5252,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1600 u87 87),Z5788,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6544 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4064,Z7503,Z4064,Z4064⟩⟩,⟨⟨Z703,(R (R (R Z5359 u26 26) u90 90) u117 117),Z703,Z703⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u121 Z3055 121),Z6794,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4322,(R Z7690 u28 28),Z4322,Z4322⟩⟩,⟨⟨(R Z1074 u117 117),Z5472,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨Z3376,(R Z6933 u80 80),Z3376,Z3376⟩,Z4730⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5151 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1392,(R Z5639 u117 117),Z1392,Z1392⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3780,(R Z7299 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z525 76),(R Z5291 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5810 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2933 57),Z6606,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),Z7542,(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6822,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4478 u107 107),(R Z7745 u28 28),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩,⟨⟨Z1113,Z5509,Z1113,Z1113⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨Z3469,Z6976,Z3469,Z3469⟩,(R (R Z4950 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5032 u109 109) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5551 u107 107) u109 109),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3593,(R Z7068 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5195 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1498,(R Z5686 u109 109),Z1498,Z1498⟩,⟨(R u116 Z2646 116),Z6452,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3858,(R Z7412 u80 80),Z3858,Z3858⟩⟩,⟨⟨Z618,(R (R Z5325 u26 26) u90 90),Z618,Z618⟩,⟨(R u38 Z1723 38),Z5842,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2957 121),Z6720,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4228,Z7598,Z4228,Z4228⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z6060,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3235 u64 64),Z6884,(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨(R Z4596 u107 107),Z7816,(R Z4596 u107 107),(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),Z5580,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2437,(R Z6318 u80 80),Z2437,Z2437⟩,⟨Z3677,Z7112,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z418 65),Z5228,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5760 u107 107),Z1566,Z1566⟩,⟨Z2735,Z6506,Z2735,Z2735⟩,⟨Z3880,(R Z7464 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5345 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1779,Z5939,Z1779,Z1779⟩,⟨(R u57 Z3020 57),Z6757,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7644 u28 28),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨Z973,Z5438,Z973,Z973⟩,⟨(R Z2159 u46 46),(R Z6112 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3337,Z6909,Z3337,Z3337⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5106 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1374,(R (R Z5617 u107 107) u109 109),Z1374,Z1374⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6364 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3733,Z7224,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z479 76),(R Z5269 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1605 u87 87),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2836,(R Z6558 u28 28),Z2836,Z2836⟩,⟨(R Z4086 u107 107),Z7508,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1829 40),Z5982,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z3071,Z6799,Z3071,Z3071⟩,⟨Z4348,Z7708,Z4348,Z4348⟩⟩,⟨⟨Z1079,(R Z5480 u107 107),Z1079,Z1079⟩,⟨Z2196,Z6172,Z2196,Z2196⟩,⟨Z3417,(R Z6938 u80 80),Z3417,Z3417⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5156 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u76 Z1430 76),(R Z5648 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2585,(R Z6409 u28 28),Z2585,Z2585⟩,⟨Z3786,Z7309,Z3786,Z3786⟩⟩,⟨⟨(R u76 Z576 76),(R Z5299 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z5818 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),Z6638,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4142 u84 84),Z7561,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6831,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨Z4488,(R Z7751 u28 28),Z4488,Z4488⟩⟩,⟨⟨Z1119,Z5515,Z1119,Z1119⟩,⟨Z2253,Z6218,Z2253,Z2253⟩,⟨Z3475,(R Z6993 u28 28),Z3475,Z3475⟩,(R Z4971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5041,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z5558 u107 107),Z1193,Z1193⟩,⟨(R Z2319 u46 46),Z6278,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3614,(R Z7073 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1536 126),Z5692,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6464,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3862,(R Z7419 u80 80),Z3862,Z3862⟩⟩,⟨⟨Z628,(R (R Z5330 u26 26) u90 90),Z628,Z628⟩,⟨Z1740,(R Z5849 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2961 121),(R Z6733 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4252,Z7609,Z4252,Z4252⟩⟩,⟨⟨(R u23 Z924 23),Z5421,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),Z6070,(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56)⟩,⟨Z3257,Z6888,Z3257,Z3257⟩,⟨(R (R Z4608 u107 107) u117 117),Z7850,(R (R Z4608 u107 107) u117 117),(R (R Z4608 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z5588,Z1341,Z1341⟩,⟨(R Z2451 u109 109),(R Z6334 u80 80),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3692,Z7146,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z427 65),(R Z5238 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R Z5766 u109 109),Z1583,Z1583⟩,⟨Z2745,Z6520,Z2745,Z2745⟩,⟨Z3884,(R Z7483 u80 80),Z3884,Z3884⟩⟩,⟨⟨Z686,(R (R Z5350 u26 26) u90 90),Z686,Z686⟩,⟨(R Z1813 u107 107),Z5958,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z3030 57),(R Z6779 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4292 u26 26) u90 90),Z7654,(R (R Z4292 u26 26) u90 90),(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5446 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2167,Z6122,Z2167,Z2167⟩,⟨Z3352,Z6920,Z3352,Z3352⟩,Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5131 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1379,(R Z5625 u109 109),Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z6374,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z7266,Z3739,Z3739⟩⟩,⟨⟨Z509,(R (R Z5277 u107 107) u109 109),Z509,Z509⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5798 u107 107) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2859 120),Z6572,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z4100,Z7515,Z4100,Z4100⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1842 u52 52),(R Z5990 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6810,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4408 u117 117),Z7727,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨Z1095,Z5492,Z1095,Z1095⟩,⟨Z2208,Z6180,Z2208,Z2208⟩,⟨Z3427,Z6951,Z3427,Z3427⟩,Z4935⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1461,Z5666,Z1461,Z1461⟩,⟨(R u116 Z2599 116),Z6416,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3801,Z7332,Z3801,Z3801⟩⟩,⟨⟨(R u76 Z586 76),(R Z5309 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1692 65),(R Z5823 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7574,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5397 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6030,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3204 126),(R Z6841 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4506,(R Z7758 u28 28),Z4506,Z4506⟩⟩,⟨⟨Z1125,(R Z5523 u107 107),Z1125,Z1125⟩,⟨(R Z2264 u12 12),Z6232,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3505,Z7009,Z3505,Z3505⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5046,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1224 120),(R Z5564 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2393 126),(R Z6294 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,Z7082,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1547 u90 90),Z5700,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2700 116),Z6471,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3868,(R Z7437 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5334 u26 26) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1759 u102 102),(R Z5859 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6739,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4260 u26 26) u90 90),Z7617,(R (R Z4260 u26 26) u90 90),(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨(R Z941 u3 3),Z5426,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3261 u128 128),Z6892,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1363 u28 28),Z5596,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2459 40),Z6350,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3710,(R Z7178 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z440,Z5242,Z440,Z440⟩,⟨Z1591,(R Z5775 u117 117),Z1591,Z1591⟩,⟨(R u62 Z2781 62),(R Z6534 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4054,Z7497,Z4054,Z4054⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5355 u26 26) u90 90) u109 109),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1817 u107 107),Z5968,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3034 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4306 u26 26) u90 90),Z7674,(R (R Z4306 u26 26) u90 90),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5450 u117 117),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2177,(R Z6132 u28 28),Z2177,Z2177⟩,⟨Z3359,Z6924,Z3359,Z3359⟩,Z4702⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5137 u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1388,Z5632,Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z6390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R Z7294 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5286 u109 109),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1637,(R (R Z5803 u107 107) u117 117),Z1637,Z1637⟩,⟨(R u120 Z2908 120),Z6592,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z4116,(R Z7527 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R (R Z5383 u26 26) u90 90) u107 107),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u116 Z1852 116),Z5998,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3124,Z6817,Z3124,Z3124⟩,⟨Z4450,(R Z7740 u28 28),Z4450,Z4450⟩⟩,⟨⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z2213,Z6188,Z2213,Z2213⟩,⟨Z3443,Z6959,Z3443,Z3443⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5168 u84 84) u109 109) u117 117),Z294,Z294⟩,⟨Z1475,(R Z5673 u107 107),Z1475,Z1475⟩,⟨Z2625,Z6426,Z2625,Z2625⟩,⟨Z3823,(R Z7343 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5315 u26 26) u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2949 121),Z6698,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7584,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z877,(R (R Z5402 u26 26) u90 90),Z877,Z877⟩,⟨(R u38 Z1931 38),Z6038,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3208 126),Z6856,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4560 u109 109),Z7769,(R Z4560 u109 109),(R Z4560 u109 109)⟩⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z5527,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2280,Z6240,Z2280,Z2280⟩,⟨Z3534,Z7054,Z3534,Z3534⟩,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5029 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5546,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u76 Z2287 76),(R Z6254 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3579,Z7060,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5188 u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1495,(R Z5681 u109 109),Z1495,Z1495⟩,⟨(R Z2638 u52 52),Z6440,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3839,(R Z7400 u80 80),Z3839,Z3839⟩⟩,⟨⟨Z599,(R (R Z5321 u26 26) u90 90),Z599,Z599⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨(R u121 Z2954 121),(R Z6716 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4196,(R Z7593 u28 28),Z4196,Z4196⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3232 u64 64),Z6865,(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4582,Z7800,Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5064 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1250 57),Z5571,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2407,(R (R Z6310 u28 28) u80 80),Z2407,Z2407⟩,⟨Z3656,Z7096,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z392 1),Z5220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u23 Z1558 23),(R Z5754 u107 107),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6492,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3877,(R Z7457 u80 80),Z3877,Z3877⟩⟩,⟨⟨Z654,(R (R Z5342 u26 26) u90 90),Z654,Z654⟩,⟨(R Z1764 u102 102),(R Z5871 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6747,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4278 u26 26) u90 90) u107 107),Z7637,(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5434 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨Z3320,Z6898,Z3320,Z3320⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5090 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,(R Z5613 u117 117),Z1369,Z1369⟩,⟨Z2481,Z6360,Z2481,Z2481⟩,⟨Z3722,(R Z7217 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u76 Z470 76),(R Z5254 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1601 u87 87),(R (R Z5789 u107 107) u109 109),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6546 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4076,Z7504,Z4076,Z4076⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5361 u26 26) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u40 Z1823 40),Z5978,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z3057 121),Z6795,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4334 u107 107),(R Z7693 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R (R Z5473 u107 107) u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨Z3412,(R Z6934 u80 80),Z3412,Z3412⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5152 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1393,Z5642,Z1393,Z1393⟩,⟨(R Z2581 u52 52),Z6404,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3782,(R Z7300 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R Z545 u107 107),Z5292,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5812 u107 107) u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2937 57),Z6614,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z4130 u84 84),Z7548,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),Z6008,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6823,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4480 u107 107),(R Z7747 u28 28),(R Z4480 u107 107),(R Z4480 u107 107)⟩⟩,⟨⟨Z1114,Z5511,Z1114,Z1114⟩,⟨Z2247,Z6202,Z2247,Z2247⟩,⟨Z3470,Z6978,Z3470,Z3470⟩,(R (R Z4951 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5034 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5552 u107 107),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2313,Z6262,Z2313,Z2313⟩,⟨Z3594,(R Z7069 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5196 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1499,Z5688,Z1499,Z1499⟩,⟨(R u116 Z2649 116),(R Z6454 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,(R (R Z7413 u28 28) u80 80),Z3859,Z3859⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5326 u26 26) u90 90),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u38 Z1724 38),Z5845,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2958 121),Z6724,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4236,Z7601,Z4236,Z4236⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3254,Z6885,Z3254,Z3254⟩,⟨(R Z4598 u107 107),Z7822,(R Z4598 u107 107),(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1279 121),(R Z5582 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6322 u80 80),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3689,Z7114,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z421 65),Z5230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u23 Z1568 23),(R Z5761 u109 109),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2740,Z6508,Z2740,Z2740⟩,⟨Z3881,(R Z7465 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z683,(R (R Z5346 u26 26) u90 90),Z683,Z683⟩,⟨(R (R Z1787 u3 3) u39 39),Z5954,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z3021 57),Z6760,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4286 u26 26) u90 90),(R Z7645 u28 28),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨Z976,(R Z5439 u117 117),Z976,Z976⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨Z3339,Z6911,Z3339,Z3339⟩,Z4666⟩⟩,⟨⟨⟨Z87,(R (R Z5111 u84 84) u117 117),Z87,Z87⟩,⟨Z1375,(R Z5618 u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6366,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3735,Z7232,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z481 76),Z5271,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,(R (R Z5794 u107 107) u109 109),Z1606,Z1606⟩,⟨(R u23 Z2840 23),(R Z6560 u28 28),(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4088 u107 107),Z7511,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5375 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1831 40),Z5984,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6802,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4356 u117 117),Z7712,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨Z1082,(R Z5486 u109 109),Z1082,Z1082⟩,⟨Z2198,(R Z6174 u80 80),Z2198,Z2198⟩,⟨Z3422,(R Z6939 u80 80),Z3422,Z3422⟩,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z1439 76),(R Z5649 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2586 u52 52),(R Z6410 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3787,Z7320,Z3787,Z3787⟩⟩,⟨⟨(R u76 Z580 76),Z5301,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1666 1),(R (R Z5819 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),Z6642,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4144 u84 84),(R Z7568 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1879 38),Z6020,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3197 126),Z6832,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4490,(R Z7753 u28 28),Z4490,Z4490⟩⟩,⟨⟨Z1121,Z5516,Z1121,Z1121⟩,⟨Z2254,Z6222,Z2254,Z2254⟩,⟨Z3489,(R Z6994 u28 28),Z3489,Z3489⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5559 u109 109),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R Z2320 u46 46),Z6280,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3615,(R Z7074 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5201 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1541 126),(R Z5694 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2694 116),Z6466,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3863,(R Z7427 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z631,(R (R (R Z5331 u26 26) u90 90) u107 107),Z631,Z631⟩,⟨Z1746,Z5852,Z1746,Z1746⟩,⟨(R u121 Z2962 121),Z6734,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4254 u26 26) u90 90),Z7612,(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨Z926,(R Z5422 u107 107),Z926,Z926⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨(R Z3258 u128 128),Z6889,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,(R Z5589 u107 107),Z1353,Z1353⟩,⟨(R Z2452 u107 107),(R Z6338 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3696,Z7154,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z430 65),(R Z5239 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z5768,Z1585,Z1585⟩,⟨Z2772,Z6522,Z2772,Z2772⟩,⟨Z3885,Z7489,Z3885,Z3885⟩⟩,⟨⟨Z687,(R (R Z5351 u26 26) u90 90),Z687,Z687⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨(R u57 Z3031 57),(R Z6780 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4294 u26 26) u90 90),Z7661,(R (R Z4294 u26 26) u90 90),(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨Z1023,Z5447,Z1023,Z1023⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨Z3353,Z6921,Z3353,Z3353⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1381,(R (R Z5628 u109 109) u117 117),Z1381,Z1381⟩,⟨(R u57 Z2518 57),Z6378,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7275,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5279 u107 107),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2868,Z6576,Z2868,Z2868⟩,⟨Z4104,Z7518,Z4104,Z4104⟩⟩,⟨⟨Z774,(R (R Z5380 u26 26) u90 90),Z774,Z774⟩,⟨Z1846,(R Z5992 u28 28),Z1846,Z1846⟩,⟨(R u116 Z3106 116),Z6811,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4416,(R Z7733 u28 28),Z4416,Z4416⟩⟩,⟨⟨(R Z1098 u30 30),Z5494,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2209,Z6182,Z2209,Z2209⟩,⟨Z3428,Z6952,Z3428,Z3428⟩,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨Z285,(R (R Z5163 u84 84) u107 107),Z285,Z285⟩,⟨Z1464,Z5670,Z1464,Z1464⟩,⟨(R u116 Z2602 116),Z6418,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3803,(R Z7333 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u76 Z587 76),Z5312,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1694 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),Z6670,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4162 u84 84),(R Z7578 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5398 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6032,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u126 Z3205 126),(R Z6844 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4508,(R Z7763 u28 28),Z4508,Z4508⟩⟩,⟨⟨Z1126,(R Z5524 u109 109),Z1126,Z1126⟩,⟨(R Z2266 u12 12),(R Z6234 u80 80),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3512,Z7018,Z3512,Z3512⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5052 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1228 120),(R Z5565 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6300 u80 80),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3642,Z7084,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5206 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R Z5703 u117 117),Z1553,Z1553⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6472,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3873,(R Z7440 u80 80),Z3873,Z3873⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5335 u26 26) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1760 u102 102),Z5862,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6740,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4262 u26 26) u90 90),Z7622,(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨Z958,(R Z5427 u117 117),Z958,Z958⟩,⟨(R u57 Z2099 57),Z6090,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3263,Z6893,Z3263,Z3263⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1364 u28 28),Z5597,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,Z6352,Z2461,Z2461⟩,⟨Z3712,(R Z7189 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z447,(R Z5243 u117 117),Z447,Z447⟩,⟨Z1592,Z5777,Z1592,Z1592⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6536 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z4056,Z7498,Z4056,Z4056⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5356 u26 26) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1818,(R Z5970 u80 80),Z1818,Z1818⟩,⟨(R u121 Z3045 121),(R Z6785 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4308 u26 26) u90 90),Z7675,(R (R Z4308 u26 26) u90 90),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨Z1054,Z5452,Z1054,Z1054⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨Z3372,Z6925,Z3372,Z3372⟩,Z4706⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z5148 u84 84) u107 107),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1389,Z5633,Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,(R Z7295 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5287 u109 109),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1643,(R Z5805 u107 107),Z1643,Z1643⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6598,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4120,Z7532,Z4120,Z4120⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z5384 u26 26) u90 90) u107 107),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1853,Z6000,Z1853,Z1853⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6818,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4454 u117 117),(R Z7741 u28 28),(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩,⟨⟨Z1104,Z5502,Z1104,Z1104⟩,⟨Z2242,Z6192,Z2242,Z2242⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5170 u84 84) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1484,(R Z5674 u107 107),Z1484,Z1484⟩,⟨Z2632,Z6428,Z2632,Z2632⟩,⟨Z3830,(R Z7359 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5317 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5830 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2950 121),Z6706,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4184 u84 84),(R Z7588 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5403 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1934 38),Z6040,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 Z3209 126),Z6859,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4562,Z7772,Z4562,Z4562⟩⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R Z5528 u117 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u76 Z2281 76),Z6244,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩,Z5001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29764 ok29764)
